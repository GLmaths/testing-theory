(* begin hide *)
(*
   Copyright (c) 2024 Nomadic Labs
   Copyright (c) 2024 Paul Laforgue <paul.laforgue@nomadic-labs.com>
   Copyright (c) 2024 Léo Stefanesco <leo.stefanesco@mpi-sws.org>
   Copyright (c) 2026 Gaëtan Lopez <glopez@irif.fr>

   Permission is hereby granted, free of charge, to any person obtaining a copy
   of this software and associated documentation files (the "Software"), to deal
   in the Software without restriction, including without limitation the rights
   to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
   copies of the Software, and to permit persons to whom the Software is
   furnished to do so, subject to the following conditions:

   The above copyright notice and this permission notice shall be included in all
   copies or substantial portions of the Software.

   THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
   IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
   FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
   AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
   LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
   OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
   SOFTWARE.
*)
(* end hide *)

From Stdlib Require Import ssreflect.
From Stdlib.Program Require Import Equality.

From stdpp Require Import base decidable gmap finite.

From TestingTheory Require Import ActTau 
  gLts Lts_OBA Lts_OBA_FB Lts_FW FiniteImageLTS Lts_CN
  Subset_Act ActTau 
  Convergence Termination Bisimulation WeakTransitions
  InteractionBetweenLts MultisetLTSConstruction 
  ParallelLTSConstruction ForwarderConstruction
  Testing_Predicate Must Lift DefinitionAS DefinitionMS
  InFiniteSetHelper.

Definition oas_all `{CC : Countable PreAct}  `{
  gLtsP : @gLts P A H, FiniteImagegLts P A,
  FiniteAbs : !FinitaryAbsAction (gLtsP := gLtsP) (gLtsT := gLtsT) P T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct)}
  (p : P) (s : list A) (hcnv : p ⇓ s) : gset PreAct :=
  let ps : list P := elements (reachable_states p s hcnv) in
  ⋃ map coR_abs ps.

Definition oas `{CC : Countable PreAct}  `{
  gLtsP : @gLts P A H, FiniteImagegLts P A,
  FiniteAbs : !FinitaryAbsAction (gLtsP := gLtsP) (gLtsT := gLtsT) P T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct)}
  (p : P) (s : list A) (hcnv : p ⇓ s) : gset PreAct :=
  let ps : list P := elements (waiting_states p s hcnv) in
  ⋃ map coR_abs ps.

  (* ************************************************** *)

Lemma either_wperform_mu `{gLts P A, !FiniteImagegLts P A}
(p : P) μ :
  p ⤓ -> (exists q, p ⟹{μ} q) \/ ~ (exists q, p ⟹{μ} q).
Proof.
  intro ht. induction ht.
  destruct (decide (p ⟶[μ])) as [Hnst | Hst].
  - left. eapply lts_performs_spec1 in Hnst as (q & l). eauto with mdb.
  - assert (∀ x, x ∈ enum (dsig (lts_step p τ)) -> (∃ q0, `x ⟹{μ} q0) \/ ~ (∃ q0, `x ⟹{μ} q0))
       as Hyp
      by (intros (x & mem) _; set_solver).
    edestruct (exists_forall_in _ _ _ Hyp) as [Hyp' | Hyp'].
    + eapply Exists_exists in Hyp' as ((q' & pr) & mem & (q0 & hw)).
      left. exists q0. eapply wt_tau; eauto. now eapply bool_decide_unpack.
    + right. intros (q' & hw). inversion hw; subst.
      ++ contradict Hyp'. intros n. rewrite Forall_forall in n.
         eapply (n (dexist q l)). eapply elem_of_enum. eauto.
      ++ apply Hst, (@lts_performs_spec2 P); eauto.
Qed.

Lemma either_wperform_co_mu `{CC : Countable PreAct} `{@gLts P A H, !FiniteImagegLts P A}
  `{!FinitaryAbsAction (gLtsT := gLtsT) P T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct) }
(p : P) i :
  p ⤓ -> (exists β μ q, ( αᴘʀᴏ ∘ αᴛᴇꜱᴛ ) β = i /\ p ⟹{μ} q /\ dual μ β /\ blocking β) 
            \/ ~ (exists β μ q, ( αᴘʀᴏ ∘ αᴛᴇꜱᴛ ) β = i /\ p ⟹{μ} q /\ dual μ β /\ blocking β).
Proof.
  intro ht. induction ht.
  destruct (decide (i ∈ (coR_abs p))) as [in_co | not_in_co].
  - left. eapply coR_abs_spec1 in in_co.
    destruct in_co as (β & mem & eq). subst. destruct mem as (μ & tr & duo & nb).
    eapply lts_performs_spec1 in tr as (q & l). exists β, μ , q.
    repeat split ;eauto. eapply lts_to_wt;eauto.
  - assert (∀ x, x ∈ enum (dsig (lts_step p τ)) 
  -> (∃ β μ q0, ( αᴘʀᴏ ∘ αᴛᴇꜱᴛ ) β = i /\ `x ⟹{μ} q0 /\ dual μ β /\ blocking β) \/ ~ (∃ β μ q0, ( αᴘʀᴏ ∘ αᴛᴇꜱᴛ ) β = i /\ `x ⟹{μ} q0 /\ dual μ β /\ blocking β))
       as Hyp
      by (intros (x & mem) _; set_solver).
    edestruct (exists_forall_in _ _ _ Hyp) as [Hyp' | Hyp'].
    + eapply Exists_exists in Hyp' as ((q' & pr) & mem & (β & μ & q0 & eq & hw & duo & b)).
      left. exists β , μ, q0. repeat split ;eauto. eapply wt_tau; eauto. now eapply bool_decide_unpack.
    + right. intros (β & μ & q' & eq' & hw & duo & b). inversion hw; subst.
      ++ contradict Hyp'. intros n. rewrite Forall_forall in n.
         eapply (n (dexist q l)). eapply elem_of_enum.
         exists β , μ , q'. eauto.
      ++ assert ((αᴘʀᴏ ∘ αᴛᴇꜱᴛ) β ∈ coR_abs p).
         { eapply coR_abs_spec2. eapply map_gamma_of_action.
           exists μ. repeat split ;eauto. eapply (@lts_performs_spec2 P); eauto. }
         contradiction.
Qed.

Lemma either_wperform_mem `{CC : Countable PreAct} `{@gLts P A H, !FiniteImagegLts P A}
  `{!FinitaryAbsAction (gLtsT := gLtsT) P T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct) }
  (p : P) (G : gset PreAct) (ht : p ⤓) :
  (exists β μ p', ( αᴘʀᴏ ∘ αᴛᴇꜱᴛ ) β ∈ G /\ p ⟹{μ} p' /\ dual μ β /\ blocking β)
    \/ (forall β μ p', ( αᴘʀᴏ ∘ αᴛᴇꜱᴛ ) β ∈ G -> dual μ β -> blocking β -> ~ p ⟹{μ} p').
Proof.
  induction G using set_ind_L. 
  + set_solver. 
  + destruct IHG. 
    * set_solver. 
    * destruct (either_wperform_co_mu p x) as [(β & μ & p' & eq & wt_tr & duo & b) | Hnot].
      - exact ht.
      - left. exists β , μ , p'. subst. set_solver.
      - right. intros. intro. eapply Hnot.
        assert ((αᴘʀᴏ ∘ αᴛᴇꜱᴛ) β = x) by set_solver.
        exists β , μ , p'. eauto.
Qed.

Lemma either_wperform_mem_set `{CC : Countable PreAct} `{@gLts P A H, !FiniteImagegLts P A}
  `{!FinitaryAbsAction (gLtsT := gLtsT) P T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct) }
  (ps : gset P) (G : gset PreAct) (ht : forall p, p ∈ ps -> p ⤓) :
  (exists p', p' ∈ ps /\ forall β μ p0, ( αᴘʀᴏ ∘ αᴛᴇꜱᴛ ) β ∈ G -> dual μ β -> blocking β
    -> ~ p' ⟹{μ} p0) 
    \/ (forall p', p' ∈ ps -> exists β μ p0, ( αᴘʀᴏ ∘ αᴛᴇꜱᴛ ) β ∈ G /\ p' ⟹{μ} p0 /\ dual μ β /\ blocking β).
Proof.
  induction ps using set_ind_L. 
  + set_solver. 
  + destruct IHps.
    * intros. set_solver.
    * left; set_solver.
    * destruct (either_wperform_mem x G); set_solver.
Qed.

Lemma either_MUST `{CC : Countable PreAct} `{@gLts P A H, !FiniteImagegLts P A}
    `{!FinitaryAbsAction (gLtsT := gLtsT) P T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct) }
    (p : P) (G : gset PreAct) (hcnv : p ⇓ []) :
    p MUST G \/ ~ p MUST G.
Proof.
  assert (∀ p0 : P, p0 ∈ reachable_states p [] hcnv → p0 ⤓) as pre_Hyp.
  intros p0 mem0%reachable_states_spec1. eapply cnv_terminate, cnv_preserved_by_wt_nil; eauto.
  destruct (either_wperform_mem_set (reachable_states p [] hcnv) G) 
    as [Hyp|]; eauto.
  - right. intro hm. destruct Hyp as (p' & mem%reachable_states_spec1%hm & nhw). set_solver.
  - left. intros p1 hw%(reachable_states_spec2 _ p1 [] hcnv). set_solver.
Qed.

Lemma either_ex_nMUST_or_MUST `{CC : Countable PreAct} `{@gLts P A H, !FiniteImagegLts P A}
  `{!FinitaryAbsAction (gLtsT := gLtsT) P T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct) }
  (ps : gset P) (G : gset PreAct)
    (ht : forall p, p ∈ ps -> p ⇓ []) :
  (exists p, p ∈ ps /\ ~ p MUST G) 
    \/ (forall p, p ∈ ps -> p MUST G).
Proof.
  induction ps using set_ind_L; [|edestruct IHps, (either_MUST x G)]; set_solver.
Qed.

Lemma either_MUST__s `{CC : Countable PreAct} `{@gLts P A H, !FiniteImagegLts P A}
  `{!FinitaryAbsAction (gLtsT := gLtsT) P T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct) }
  (ps : gset P) (G : gset PreAct)  :
  (forall p, p ∈ ps -> p ⇓ []) -> MUST__s ps G \/ ~ MUST__s ps G.
Proof.
  intros. edestruct (either_ex_nMUST_or_MUST ps G) as [Hyp |]; eauto.
  right. intros hm. destruct Hyp as (p0 & mem0%hm & hnm). contradiction.
Qed.

Lemma nMusts_ex `{CC : Countable PreAct} `{@gLts P A H, !FiniteImagegLts P A}
  `{!FinitaryAbsAction (gLtsT := gLtsT) P T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct) }
  (ps : gset P) (G : gset PreAct) :
  (forall p, p ∈ ps -> p ⇓ []) -> ~ MUST__s ps G
  -> exists p, p ∈ ps /\ ~ p MUST G.
Proof. intros. edestruct (either_ex_nMUST_or_MUST ps G); set_solver. Qed.

Lemma nMust_ex `{CC : Countable PreAct} `{@gLts P A H, !FiniteImagegLts P A}
  `{!FinitaryAbsAction (gLtsT := gLtsT) P T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct) }
  (p : P) (G : gset PreAct) (hcnv : p ⇓ []) 
  (hnm : ~ p MUST G) :
  exists p', p ⟹ p' /\ forall β μ p0, (αᴘʀᴏ ∘ αᴛᴇꜱᴛ) β ∈ G -> dual μ β -> blocking β -> ~ p' ⟹{μ} p0.
Proof.
  assert (∀ p0 : P, p0 ∈ reachable_states p [] hcnv → p0 ⤓).
  intros p0 mem0%reachable_states_spec1. eapply cnv_terminate, cnv_preserved_by_wt_nil; eauto.
  destruct (either_wperform_mem_set (reachable_states p [] hcnv) G) as [Hyp|Hyp]; eauto.
  - destruct Hyp as (p' & mem'%reachable_states_spec1 & nhw). set_solver.
  - edestruct hnm. intros p' mem. eapply Hyp. eapply reachable_states_spec2; eauto.
Qed.

Lemma nMusts_nMust
`{CC : Countable PreAct} `{@gLts P A H, !FiniteImagegLts P A}
`{!FinitaryAbsAction (gLtsT := gLtsT) P T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct) }
(p : P) (G : gset PreAct) (hcnv : p ⇓ []) 
(hnm : ~ MUST__s (reachable_states p [] hcnv) G) : 
¬ p MUST G.
Proof.
  intro hm. eapply hnm. intros p' mem0%reachable_states_spec1.
  intros r hw. eapply hm. eapply wt_push_nil_left; eassumption.
Qed.

Lemma nMust_out_acc_ex
  `{CC : Countable PreAct} `{@gLts P A H, !FiniteImagegLts P A}
  `{!FinitaryAbsAction (gLtsT := gLtsT) P T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct) }
  (p : P) pt G s hcnv :

  pt ∈ AFTER p s hcnv 
  -> ~ pt MUST ((oas p s hcnv) ∖ G) ->
  exists p', pt ⟹ p' /\ p' ↛ /\ (coR_abs p') ⊆ G.
Proof.
  intros mem%reachable_states_spec1 hnm.
  eapply nMust_ex in hnm as (p' & hw' & nhw).
  + assert (ht': p' ⤓)
    by (eapply (cnv_wt_s_terminate p p' s hcnv), wt_push_nil_right; eauto).
    eapply terminate_then_wt_refuses in ht' as (p0 & hw0 & hst).
    exists p0. split. eapply wt_push_nil_left; eauto.
    split; eauto.
    intros pre_μ mem_mu.
    assert (mem0 : pre_μ ∈ oas p s hcnv).
    { eapply elem_of_union_list. eexists. split; eauto.
      eapply list_elem_of_fmap.
      exists p0. repeat split; eauto.
      eapply elem_of_elements, waiting_states_spec2; split; eauto.
      eapply wt_push_nil_right, wt_push_nil_right; eauto. }
    (* eapply lts_performs_spec1 in mem_mu as (p'0 & HypTr). *)
    { destruct (decide (pre_μ ∈ G)).
      + eauto.
      + exfalso. 
        eapply coR_abs_spec1 in mem_mu as Hyp.
        destruct Hyp as (μ & Hyp_co & eq). subst.
        destruct Hyp_co as (μ' & tr & duo & b).
        eapply lts_performs_spec1 in tr as (p'' & tr'').
        eapply (nhw $ μ); eauto.
        unfold oas in mem0. set_solver.
        eapply wt_push_nil_left; eauto with mdb. }
   + constructor; eapply (cnv_wt_s_terminate p pt s hcnv); eauto.
Qed.

Lemma either_MUST_or_ex
  `{CC : Countable PreAct} `{@gLts P A H, !FiniteImagegLts P A}
  `{!FinitaryAbsAction (gLtsT := gLtsT) P T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct) }
  (p : P) G s hcnv :
  MUST__s (AFTER p s hcnv) ((oas p s hcnv) ∖ G)
  \/ (exists p', p ⟹[s] p' /\ p' ↛ /\ (coR_abs p') ⊆ G).
Proof.
  assert (h1 : forall p0, p0 ∈ AFTER p s hcnv → p0 ⇓ []).
  intros p0 mem0. eapply cnv_nil, cnv_wt_s_terminate; eauto.
  eapply (reachable_states_spec1 _ _ _ _ mem0).
  destruct (either_MUST__s (AFTER p s hcnv) ((oas p s hcnv) ∖ G))
      as [ |Hyp].
  + eauto.
  + left. eauto.
  + right.
    eapply nMusts_ex in Hyp as (pt & mem & hnm); eauto.
    eapply nMust_out_acc_ex in hnm as (pt' & hw & hst & hsub); eauto.
    exists pt'. split; eauto. eapply wt_push_nil_right; eauto. now eapply reachable_states_spec1 in mem.
Qed.

Lemma Must_out_acc_npre `{CC : Countable PreAct} `{@gLts P A H, !FiniteImagegLts P A}
  `{!FinitaryAbsAction (gLtsT := gLtsT) P T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct) }
  `{@gLts Q A H, !FiniteImagegLts Q A}
  `{!FinitaryAbsAction (gLtsT := gLtsT) Q T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct) }
  (p : P) (q q' : Q) s hcnv :
  q ⇓ s -> q ⟹[s] q' -> q' ↛ ->
  MUST__s (AFTER p s hcnv) (oas p s hcnv ∖ coR_abs q') ->
  ~ p ₂≾ₘₛ q.
Proof.
  intros hcnv' hw hst hm pre2.
  set (G := (oas p s hcnv ∖ coR_abs q')).
  assert (exists β μ t, (αᴘʀᴏ ∘ αᴛᴇꜱᴛ) β ∈ G /\ q' ⟹{μ} t /\ dual μ β /\ blocking β) as (β & μ & t & mem & hw' & duo & b).
  { eapply (pre2 s hcnv hcnv'); eauto. eapply reachable_states_spec2; eauto. eapply wt_nil. }
  eapply elem_of_difference in mem as (mem & nmem).
  
  eapply elem_of_union_list in mem as (X & mem1 & mem2).
  eapply list_elem_of_fmap in mem1 as (r & heq & mem1). subst.
  
  eapply coR_abs_spec1 in mem2 as Hyp.
  destruct Hyp as (μ2 & Hyp_co & eq).
  destruct Hyp_co as (μ'2 & tr & duo' & b').

  assert { r' | r ⟶[ μ'2 ] r'} as (r' & HypTr).
  { eapply lts_performs_spec1. eauto. }
  inversion hw'; subst.
  * exfalso; apply hst, lts_performs_spec2; eauto.
  * eapply nmem.
    eapply coR_abs_spec2.
    eapply map_gamma_of_action.
    exists μ. repeat split.
    - eapply lts_performs_spec2. eauto.
    - exact duo.
    - exact b.
Qed.

(* ************************************************** *)

Lemma equivalence_bhv_acc_mst2 `{CC : Countable PreAct} `{@gLts P A H, !FiniteImagegLts P A}
  `{!FinitaryAbsAction (gLtsT := gLtsT) P T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct) }
  `{@gLts Q A H, !FiniteImagegLts Q A}
  `{!FinitaryAbsAction (gLtsT := gLtsT) Q T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct) }
  (p : P) (q : Q) :
  p ꜀ₙᵥ≼ₐₛ q -> p ₂≾ₘₛ q <-> p ₐ꜀꜀≼ₐₛ q.
Proof.
  intro hpre1.
  split.
  - intro hpre2. intros s q' hcnv hw hst.
    edestruct (either_MUST_or_ex p (coR_abs q') s hcnv) as [Hmust | Hex].
    + exfalso. eapply (Must_out_acc_npre p q) in Hmust;eauto.
    + destruct Hex as (p' & wt_tr & stable & sub). 
      exists p'. repeat split; eauto. intros pre_μ mem.
      eapply coR_abs_spec2 in mem. eapply sub in mem.
      eapply coR_abs_spec1; eauto.
  - intro hpre2.
    intros s hcnv hcnv' G hm q' mem%reachable_states_spec1 q0 hw.
    assert (exists r, q0 ⟹ r /\ r ↛) as (qt & hw' & hstq').
    { eapply terminate_then_wt_refuses, terminate_preserved_by_wt_nil; eauto.
      eapply cnv_wt_s_terminate; eauto. }
    edestruct (hpre2 s qt hcnv) as (pt & hwpt & hstpt & hsubpt); eauto.
    eapply wt_push_nil_right; eauto. eapply wt_push_nil_right; eauto.
    assert (exists β μ r, ( αᴘʀᴏ ∘ αᴛᴇꜱᴛ ) β ∈ G /\ pt ⟹{μ} r /\ dual μ β /\ blocking β) as (β & μ & p0 & mem0 & hw0 & duo & b).
    { eapply hm. eapply reachable_states_spec2; eauto. eapply wt_nil. }
    inversion hw0; subst.
    + exfalso. apply hstpt, lts_performs_spec2; eauto.
    + assert (( αᴘʀᴏ ∘ αᴛᴇꜱᴛ) β ∈ coR_abs qt) as mem'.
      { eapply coR_abs_spec2. eapply hsubpt.
      eapply map_gamma_of_action. exists μ.
      repeat split.
      -- eapply lts_performs_spec2 ;eauto.
      -- exact duo. 
      -- exact b. }
      eapply coR_abs_spec1 in mem'. destruct mem' as (μ' & mem' & eq).
      destruct mem' as (μ'' & tr & duo' & b').
      exists μ'.  exists μ''. eapply lts_performs_spec1 in tr as (qr & tr_qr).
      exists qr. repeat split.
      ++ rewrite<- eq; eauto.
      ++ eapply wt_push_nil_left; eauto with mdb.
      ++ exact duo'.
      ++ exact b'.
Qed.

Theorem equivalence_bhv_acc_mst `{CC : Countable PreAct} `{
  gLtsEqP : @gLtsEq P A H, !FiniteImagegLts P A,
  gLtsEqQ : @gLtsEq Q A H, !FiniteImagegLts Q A,
  FinAbsPT : !FinitaryAbsAction (gLtsT := gLtsT) P T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct),
  FinAbsQT : !FinitaryAbsAction (gLtsT := gLtsT) Q T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct)}
  (p : P) (q : Q) :
  p ≾ₘₛ q <-> p ≼ₐₛ q.
  Proof.
    split; intros (pre1 & pre2) ; split; eauto; eapply equivalence_bhv_acc_mst2;eauto.
  Qed.

From stdpp Require Import base decidable gmap finite.
From Stdlib Require Import ssreflect.
From Stdlib.Program Require Import Equality.
From TestingTheory Require Import gLts Bisimulation Lts_OBA Lts_FW Lts_OBA_FB StateTransitionSystems Termination
    Must Bar Completeness Soundness Lift Subset_Act FiniteImageLTS WeakTransitions Convergence
    InteractionBetweenLts MultisetLTSConstruction ParallelLTSConstruction ActTau
    Testing_Predicate DefinitionAS MustE Lts_Finite_Non_Blocking_Chain Equivalence Soundness Completeness.

Section must_set_preorder.
  Context `{outcome : T -> Prop} `{outcome_dec : forall t, Decision (outcome t)} `{P : Type} `{Q : Type}
          `{H : !ExtAction A} {unique_nb : UniqueDual A}.

  Context `{!gLtsOba P gLtsEqP, !FiniteImagegLts P A} `{!gLtsOba Q gLtsEqQ, !FiniteImagegLts Q A}
          `{!gLtsOba T gLtsEqT, !CountablegLts T A, !Testing_Predicate outcome _}.

  Context `{!Prop_of_Inter P T A A dual} `{!Prop_of_Inter Q T A A dual}.

  Context `{!Prop_of_Inter P (MO A) A A fw_inter} `{!Prop_of_Inter (P * MO A) T A A dual}
          `{!Prop_of_Inter Q (MO A) A A fw_inter} `{!Prop_of_Inter (Q * MO A) T A A dual}.


  Context `{CC : Countable PreAct} `{!FinitaryAbsAction P T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct) }
          `{!FinitaryAbsAction Q T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct) }.

  Context `{tc_spec : !test_convergence_spec (t_conv : list A → T)}
          `{ta_spec : !test_co_acceptance_set_spec (ta : gset PreAct → list A → T) (fun x => αᴘʀᴏ (αᴛᴇꜱᴛ x))}.

  (** ** Corollary of the main theorem for the must-set refinement *)

  Section FWⁿ.

  Context `{!gLtsObaFW P A} `{!gLtsObaFW Q A} `{!gLtsObaFB T A}.

  (** *** The must-set refinement on FWⁿ is equivalent to the extensional must preorder *)
  Corollary equivalence_fw_must_set_and_must_e {bi : BarInduction} (p : P) (q : Q) :
    p ≾ₘₛ q <-> pre_extensional outcome p q.
  Proof.
    erewrite equivalence_fw_bhv_acc_ctx.
    rewrite equivalence_bhv_acc_mst;eauto.
  Qed.

  (** *** The must-set refinement on FWⁿ is equivalent to the inductive must preorder *)
  Corollary equivalence_fw_must_set_and_must_i (p : P) (q : Q) :
    p ≾ₘₛ q <-> p ⊑ₘᵤₛₜᵢ q.
  Proof.
    split.
    - intros hpre. eapply soundness_fw.
      now eapply equivalence_bhv_acc_mst.
    - intros hpre. eapply completeness_fw in hpre.
      now eapply equivalence_bhv_acc_mst.
  Qed.

  End FWⁿ.
  (** ---- *)
  Section Lⁿ.

  Context `{!gLtsObaFB P A, !FiniteNonBlockingChain_LtsOba P}
          `{!gLtsObaFB Q A, !FiniteNonBlockingChain_LtsOba Q}
          `{!gLtsObaFB T A, !FiniteNonBlockingChain_LtsOba T}.

  (* The label abstraction is assumed on [toFW(L)] itself. It can be obtained
     from the one on [L] through [FinitaryPreActActionForFW]. *)
  Context `{!FinitaryAbsAction (P * MO A) T αᴛᴇꜱᴛ αᴘʀᴏ}
          `{!FinitaryAbsAction (Q * MO A) T αᴛᴇꜱᴛ αᴘʀᴏ}.

  (** *** The must-set refinement on toFW(Lⁿ) is equivalent to the inductive must preorder *)
  Corollary equivalence_must_set_and_must_i (p : P) (q : Q) :
    p ⊑ₘᵤₛₜᵢ q <-> (p, ∅) ≾ₘₛ (q, ∅).
  Proof.
    split.
    - intros hpre. eapply equivalence_bhv_acc_mst.
      eapply lift_fw_ctx_pre , completeness_fw in hpre. eauto.
    - intros hpre%equivalence_bhv_acc_mst.
      eapply lift_fw_ctx_pre.
      eapply soundness_fw; eauto.
  Qed.

  (** ---- *)

  (** ** The must-set refinement on toFW(Lⁿ) is equivalent to the extensional must preorder *)
  Corollary equivalence_must_set_and_must_e {bi : BarInduction} (p : P) (q : Q) :
    pre_extensional outcome p q <-> (p, ∅) ≾ₘₛ (q, ∅).
  Proof.
    rewrite pre_extensional_eq. apply equivalence_must_set_and_must_i.
  Qed.

  End Lⁿ.

End must_set_preorder.
