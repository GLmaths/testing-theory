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

(** On a stable state, weakly performing an action of [G] amounts to
    having an element of [G] in the (finite) co-ready set. *)
Lemma stable_wt_coR_abs `{CC : Countable PreAct} `{@gLts P A H, !FiniteImagegLts P A}
  `{!FinitaryAbsAction (gLtsT := gLtsT) P T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct) }
  (p : P) (G : gset PreAct) :
  p ↛ ->
  (exists β μ p0, ( αᴘʀᴏ ∘ αᴛᴇꜱᴛ ) β ∈ G /\ p ⟹{μ} p0 /\ dual μ β /\ blocking β)
    <-> (exists x, x ∈ coR_abs p /\ x ∈ G).
Proof.
  intros hst. split.
  - intros (β & μ & p0 & mem & hw & duo & b). inversion hw; subst.
    + exfalso. apply hst, lts_performs_spec2; eauto.
    + exists ((αᴘʀᴏ ∘ αᴛᴇꜱᴛ) β). split; eauto.
      eapply coR_abs_spec2, map_gamma_of_action.
      exists μ. repeat split; eauto. eapply lts_performs_spec2; eauto.
  - intros (x & mem & memG).
    eapply coR_abs_spec1 in mem as (β & (μ & tr & duo & b) & eq). subst.
    eapply lts_performs_spec1 in tr as (q & l).
    exists β, μ, q. repeat split; eauto. eapply lts_to_wt; eauto.
Qed.

(** Either every residual of [p] after [s] MUST [G], or some stable residual
    offers nothing in [G]. No induction is needed: it suffices to inspect the
    finite set of waiting states. *)
Lemma either_MUST__s_or_ex `{CC : Countable PreAct} `{@gLts P A H, !FiniteImagegLts P A}
  `{!FinitaryAbsAction (gLtsT := gLtsT) P T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct) }
  (p : P) (G : gset PreAct) s hcnv :
  MUST__s (AFTER p s hcnv) G
  \/ (exists p', p ⟹[s] p' /\ p' ↛ /\ coR_abs p' ∩ G = ∅).
Proof.
  destruct (decide (set_Exists (fun p' => coR_abs p' ∩ G = ∅) (waiting_states p s hcnv)))
    as [(p' & (hw & hst)%waiting_states_spec1 & hdisj) | hn].
  - right. eauto.
  - left. intros pt mem%reachable_states_spec1 p' hw hst.
    eapply stable_wt_coR_abs; eauto.
    destruct (set_choose_or_empty (coR_abs p' ∩ G)) as [(x & mem') | hemp].
    + exists x. set_solver.
    + exfalso. eapply hn. exists p'. split; [|set_solver].
      eapply waiting_states_spec2. split; eauto. eapply wt_push_nil_right; eauto.
Qed.

Lemma either_MUST__s `{CC : Countable PreAct} `{@gLts P A H, !FiniteImagegLts P A}
  `{!FinitaryAbsAction (gLtsT := gLtsT) P T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct) }
  (p : P) (G : gset PreAct) s hcnv :
  MUST__s (AFTER p s hcnv) G \/ ~ MUST__s (AFTER p s hcnv) G.
Proof.
  destruct (either_MUST__s_or_ex p G s hcnv) as [|(p' & hw & hst & hdisj)]; eauto.
  right. intros hm.
  edestruct (hm p') as (β & μ & p0 & Hyp); eauto.
  - eapply reachable_states_spec2; eauto.
  - eapply wt_nil.
  - assert (exists x, x ∈ coR_abs p' /\ x ∈ G) as (x & mem & memG)
        by (eapply stable_wt_coR_abs; eauto).
    set_solver.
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
    destruct (either_MUST__s_or_ex p (oas p s hcnv ∖ coR_abs q') s hcnv)
      as [hm | (p' & hwp & hstp & hdisj)].
    + exfalso.
      assert (exists x, x ∈ coR_abs q' /\ x ∈ oas p s hcnv ∖ coR_abs q') as (x & mem & memG).
      { eapply stable_wt_coR_abs; eauto.
        eapply (hpre2 s hcnv (hpre1 s hcnv)); eauto.
        eapply reachable_states_spec2; eauto. eapply wt_nil. }
      set_solver.
    + exists p'. repeat split; eauto. intros pre_μ mem%coR_abs_spec2.
      eapply coR_abs_spec1.
      assert (pre_μ ∈ oas p s hcnv).
      { eapply elem_of_union_list. eexists. split; eauto.
        eapply list_elem_of_fmap. exists p'. split; eauto.
        eapply elem_of_elements, waiting_states_spec2; eauto. }
      destruct (decide (pre_μ ∈ coR_abs q')); set_solver.
  - intro hpre2.
    intros s hcnv hcnv' G hm q' mem%reachable_states_spec1 q0 hw hstq.
    edestruct (hpre2 s q0 hcnv) as (pt & hwpt & hstpt & hsubpt); eauto.
    eapply wt_push_nil_right; eauto.
    assert (exists x, x ∈ coR_abs pt /\ x ∈ G) as (x & memx & memG).
    { eapply stable_wt_coR_abs; eauto.
      eapply hm; eauto. eapply reachable_states_spec2; eauto. eapply wt_nil. }
    eapply stable_wt_coR_abs; eauto.
    exists x. split; eauto. eapply coR_abs_spec2, hsubpt, coR_abs_spec1, memx.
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
