(* begin hide *)
   (*
   Copyright (c) 2026 Gaëtan Lopez <gaetanlopez.maths@gmail.com>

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

From Stdlib.Program Require Import Equality.
From Stdlib.Strings Require Import String.
From Stdlib Require Import Relations.
From Stdlib.Wellfounded Require Import Inverse_Image.

From stdpp Require Import base countable finite gmap list gmultiset strings.
From TestingTheory Require Import InputOutputActions ActTau Must VCCS.Characterisations.Must_Characterisation
gLts Bisimulation Lts_OBA Lts_FW Lts_OBA_FB ParallelLTSConstruction
InteractionBetweenLts Testing_Predicate DefinitionAS Convergence Termination
MultisetLTSConstruction ForwarderConstruction InputOutputActions WeakTransitions Subset_Act VCCS.Language.gLts_Instance
VCCS_Good.



(** ** VCCS **)
(** *** Applications *)
Section VCCS_examples.

Context `{VP : VCCS_Parameters}.

Ltac compute_coR_g mem :=
  eapply coR_abs_spec2 in mem;
  eapply coR_abs_spec1; simpl;
  simpl in mem;
  unfold PreCoAct_of in *;
  eapply gmultiset_elem_of_dom;
  eapply gmultiset_elem_of_dom in mem;
  simpl; simpl in mem.

Section copy_cats.

Context {a : Channel} {I : Value} {neq : O ≠ I}.

Definition all_out := g ((a ! O • 𝟘) + (a ! I • 𝟘)).

Definition one_out := g (a ! O • 𝟘).

Lemma NIL_converges : (g 𝟘) ⤓.
Proof.
  constructor.
  intros p Imp. inversion Imp.
Qed.

Lemma NIL_wt_to_NIL s p : g 𝟘 ⟹[s] p -> p = g 𝟘.
Proof.
  intros Hyp. inversion Hyp;subst.
  + reflexivity.
  + inversion l.
  + inversion l.
Qed.

Lemma NIL_converges_forall s : (g 𝟘) ⇓ s.
Proof.
  induction s.
  + constructor. eapply NIL_converges.
  + constructor.
    * eapply NIL_converges.
    * intros. eapply NIL_wt_to_NIL in H; subst; eauto.
Qed.

Lemma one_out_converges : one_out ⤓.
Proof.
  constructor. intros p Imp. inversion Imp.
Qed.

Lemma all_out_converges : all_out ⤓.
Proof.
  constructor. intros p Imp. repeat lts_inversion lts.
Qed.

Lemma one_out_wt_inv p : one_out ⟹ p -> p = one_out.
Proof. intros Hyp. inversion Hyp; subst; eauto. lts_inversion lts. Qed.

Lemma all_out_wt_inv p : all_out ⟹ p -> p = all_out.
Proof. intros Hyp. dependent induction Hyp;subst; eauto. repeat lts_inversion lts. Qed.

Lemma one_out_wt_inv_s b p : one_out ⟹{b} p -> p = g 𝟘.
Proof.
  intros Hyp.
  inversion Hyp;subst; repeat lts_inversion lts.
  + eapply NIL_wt_to_NIL in w ; subst ; eauto.
Qed.

Lemma all_out_wt_inv_s b p : all_out ⟹{b} p -> p = g 𝟘.
Proof.
  intros Hyp.
  inversion Hyp; subst; repeat lts_inversion lts;
  eapply NIL_wt_to_NIL in w ;subst; eauto.
Qed.

Lemma all_out_converges_for_all s : all_out ⇓ s.
Proof.
  induction s.
  + constructor. eapply all_out_converges.
  + constructor.
    * eapply all_out_converges.
    * intros p wk_tr.
      eapply all_out_wt_inv_s in wk_tr;subst.
      eapply NIL_converges_forall; eauto.
Qed.

Lemma one_out_converges_for_all s : one_out ⇓ s.
Proof.
  induction s.
  + constructor. eapply one_out_converges.
  + constructor.
    * eapply one_out_converges.
    * intros p wk_tr.
      eapply one_out_wt_inv_s in wk_tr;subst.
      eapply NIL_converges_forall; eauto.
Qed.

Lemma one_out_inv_wt s q : one_out ⟹[s] q -> s = [] \/ s = [ActOut (cst a , cst O)] \/ False.
Proof.
  intros H.
  inversion H; subst.
  + left; eauto.
  + lts_inversion lts.
  + lts_inversion lts.
    inversion w; subst.
    * right. left; eauto.
    * lts_inversion lts.
    * lts_inversion lts.
Qed.

Ltac compute_coR mem :=
  eapply coR_abs_spec2 in mem;
  eapply coR_abs_spec1;
  unfold all_out in mem;
  simpl in *;
  unfold PreCoAct_of in *;
  eapply gmultiset_elem_of_dom;
  eapply gmultiset_elem_of_dom in mem;
  simpl in *.

Ltac only_two_cases s q wt_tr H :=
  edestruct (one_out_inv_wt s q wt_tr);
  [| destruct H; [| inversion H]];
  subst;
  [ eapply one_out_wt_inv in wt_tr as eq; subst
  | eapply one_out_wt_inv_s in wt_tr as eq; subst ].

Example one_output_is_above_all_output_conv : all_out ᴠᴄᴄꜱ⊑ₘᵤₛₜᵢ one_out.
Proof.
  apply must_iff_acceptance_set_VCCS_without_toFW.
  split.
  + intros s Hyp_conv.
    eapply one_out_converges_for_all.
  + intros s q Hyp_conv wt_tr ostable.
    only_two_cases s q wt_tr H.
    - exists all_out.
      repeat split.
      ++ constructor.
      ++ intros Hp. apply Hp. reflexivity.
      ++ intros i mem.
         compute_coR mem.
         multiset_solver.
   - exists (g 𝟘).
      repeat split.
      ++ eapply lts_to_wt. constructor. constructor.
      ++ intros Hp. apply Hp. reflexivity.
      ++ intros i mem.
         compute_coR mem.
         multiset_solver.
Qed.

Definition const : proc := g (a ? • (a ! O • 𝟘)).

Definition ccat : proc := g (a ? • (a ! (0) • 𝟘)).

Definition MyTest := g (a ! I • ①).

Lemma MyTest_is_not_good : ¬ good_VCCS MyTest.
Proof. intro imp. inversion imp; subst. Qed.

Lemma constant_must_MyTest : const must_pass MyTest.
Proof.
  eapply m_step.
  - eapply MyTest_is_not_good.
  - exists ((a ! O • 𝟘)^(I) ∣ (g ①)).
    eapply ParSync.
    3 : { eapply lts_output. }
    2 : { eapply lts_input. }
    simpl; eauto.
  - intros ? Imp. inversion Imp.
  - intros ? Imp. inversion Imp.
  - intros ? ? ? ? ? tr_proc tr_test.
    inversion tr_proc; inversion tr_test; subst.
    eapply m_now. constructor.
Qed.

Lemma copycat_must_MyTest : ccat must_pass MyTest.
Proof.
  eapply m_step.
  - eapply MyTest_is_not_good.
  - exists ((a ! 0 • 𝟘)^(I) ∣ (g ①)).
    eapply ParSync.
    3 : { eapply lts_output. }
    2 : { eapply lts_input. }
    simpl; eauto.
  - intros ? Imp. inversion Imp.
  - intros ? Imp. inversion Imp.
  - intros ? ? ? ? ? tr_proc tr_test.
    inversion tr_proc; inversion tr_test; subst.
    eapply m_now. constructor.
Qed.

Lemma NIL_must_not_pass_MyTest : ¬ ((g 𝟘) must_pass MyTest).
Proof.
  intro. inversion H.
  - eapply MyTest_is_not_good; eauto.
  - destruct ex as ((p',t') & tr_par).
    inversion tr_par;subst; lts_inversion lts.
Qed.

Example NIL_is_not_above_copycat : ccat ⋢ₘᵤₛₜᵢ g 𝟘.
Proof. intros Hyp. eapply NIL_must_not_pass_MyTest, Hyp, copycat_must_MyTest. Qed.

Example NIL_is_not_above_constant : const ⋢ₘᵤₛₜᵢ g 𝟘.
Proof. intros Hyp. eapply NIL_must_not_pass_MyTest, Hyp, constant_must_MyTest. Qed.

Definition MySynchTest := g (a ! I • g (a ? • (If (bvar 0 == cst O) Then (g ①) Else (g 𝟘)))).

Lemma MySynchTest_is_not_good : ¬ good_VCCS MySynchTest.
Proof. intro imp. inversion imp; subst. Qed.

Lemma MySubTest_is_not_good : ¬ good_VCCS (a ? • (If bvar 0 == cst O
                                                    Then ① 
                                                    Else 𝟘)).
Proof. intro imp. inversion imp; subst. Qed.

Lemma copycat_must_not_pass_MySynchTest : ¬ ccat must_pass MySynchTest.
Proof.
  intro Hyp. inversion Hyp; subst.
  + now eapply MySynchTest_is_not_good.
  + assert (g (a ! (0) • 𝟘)^(I) must_pass g (a ? • (If (bvar 0 == cst O) Then (g ①) Else (g 𝟘)))) as Imp.
    { eapply com. 3 : { constructor. } 2 : { constructor. } simpl; eauto. }
    simpl in Imp. inversion Imp;subst.
    * now eapply MySubTest_is_not_good.
    * assert (g 𝟘 must_pass (If bvar 0 == cst O
                                  Then ① 
                                  Else 𝟘)^(I)) as Imp'.
      { eapply com0; try constructor. simpl; eauto. }
      assert (¬ g 𝟘 must_pass (If bvar 0 == cst O
                                  Then ① 
                                  Else 𝟘)^(I)) as Hyp'.
      { simpl. intro. eapply must_eq_client in H.
        2 : { eapply cgr_if_false. simpl. rewrite decide_False; eauto. }
      inversion H.
      - inversion H0.
      - inversion ex1. inversion H0;subst.
        ++ inversion l.
        ++ inversion l.
        ++ inversion l1. }
      contradiction.
Qed.

Lemma constant_must_MySynchTest : const must_pass MySynchTest.
Proof.
  eapply m_step.
  + now eapply MySynchTest_is_not_good.
  + eexists. eapply ParSync; try constructor. simpl; eauto.
  + intros ? Imp. inversion Imp.
  + intros ? Imp. inversion Imp.
  + intros ? ? ? ? ? tr_proc tr_test.
    inversion tr_proc. inversion tr_test. subst.
    simpl. eapply m_step.
    * eapply MySubTest_is_not_good.
    * eexists. eapply ParSync; try constructor. simpl; eauto.
    * intros ? Imp. inversion Imp.
    * intros ? Imp. inversion Imp.
    * intros ? ? ? ? duo tr_proc' tr_test'.
      inversion tr_proc'; subst.
      eapply simplify_match_output in duo; subst.
      inversion tr_test'; subst. simpl in *.
      eapply must_eq_client. eapply cgr_if_true_rev.
      - simpl. rewrite decide_True; eauto.
      - eapply m_now. constructor.
Qed.

Example copycat_is_not_above_const : const ⋢ₘᵤₛₜᵢ ccat.
Proof.
  intros Hyp.
  eapply copycat_must_not_pass_MySynchTest.
  eapply Hyp.
  eapply constant_must_MySynchTest.
Qed.

Definition MySynchTest2 := g (a ! I • g (a ? • (If (bvar 0 == cst I) Then ① Else (g 𝟘)))).

Lemma MySynchTest2_is_not_good : ¬ good_VCCS MySynchTest2.
Proof.
  intro imp. inversion imp; subst.
Qed.

Lemma MySubTest2_is_not_good : ¬ good_VCCS (a ? • (If bvar 0 == cst I
                                                    Then ① 
                                                    Else 𝟘)).
Proof.
  intro imp. inversion imp; subst.
Qed.

Lemma copycat_must_MySynchTest2 : ccat must_pass MySynchTest2.
Proof.
  eapply m_step.
  + now eapply MySynchTest2_is_not_good.
  + eexists. eapply ParSync; try constructor. simpl; eauto.
  + intros ? Imp. inversion Imp.
  + intros ? Imp. inversion Imp.
  + intros ? ? ? ? ? tr_proc tr_test.
    inversion tr_proc. inversion tr_test. subst.
    simpl. eapply m_step.
    * eapply MySubTest2_is_not_good.
    * eexists. eapply ParSync; try constructor. simpl; eauto.
    * intros ? Imp. inversion Imp.
    * intros ? Imp. inversion Imp.
    * intros ? ? ? ? duo tr_proc' tr_test'.
      inversion tr_proc'; subst.
      eapply simplify_match_output in duo; subst.
      inversion tr_test'; subst. simpl in *. inversion H;subst.
      eapply must_eq_client. eapply cgr_if_true_rev.
      - simpl. rewrite decide_True; eauto.
      - eapply m_now. constructor.
Qed.

Lemma constant_must_not_pass_MySynchTest2 : ¬ const must_pass MySynchTest2.
Proof.
  intro Hyp. inversion Hyp; subst.
  + now eapply MySynchTest_is_not_good.
  + assert (g (a ! O • 𝟘)^(I) must_pass g (a ? • (If (bvar 0 == cst I) Then (g ①) Else (g 𝟘)))) as Imp.
    { eapply com. 3 : { constructor. } 2 : { constructor. } simpl; eauto. }
    simpl in Imp. inversion Imp;subst.
    * now eapply MySubTest_is_not_good.
    * assert (g 𝟘 must_pass (If bvar 0 == cst I
                                  Then ① 
                                  Else 𝟘)^(O)) as Imp'.
      { eapply com0; try constructor. simpl; eauto. }
      assert (¬ g 𝟘 must_pass (If bvar 0 == cst I
                                  Then ① 
                                  Else 𝟘)^(O)) as Hyp'.
      { simpl. intro. eapply must_eq_client in H. 
        2 : { eapply cgr_if_false. simpl. rewrite decide_False; eauto. }
      inversion H.
      - inversion H0.
      - inversion ex1. inversion H0;subst.
        ++ inversion l.
        ++ inversion l.
        ++ inversion l1. }
      contradiction.
Qed.

Example const_is_not_above_copycat : ccat ⋢ₘᵤₛₜᵢ const.
Proof.
  intros Hyp.
  eapply constant_must_not_pass_MySynchTest2.
  eapply Hyp.
  eapply copycat_must_MySynchTest2.
Qed.

Definition MySynchTest3 := g ((a ! O • 𝟘) + (𝛕 • ①)).

Lemma MySynchTest3_is_not_good : ¬ good_VCCS MySynchTest3.
Proof.
  intro imp. inversion imp; subst.
  destruct H0; inversion H.
Qed.

Lemma NIL_must_MySynchTest3 : g 𝟘 must_pass MySynchTest3.
Proof.
  eapply m_step.
  + now eapply MySynchTest3_is_not_good.
  + eexists. eapply ParRight.
    eapply lts_choiceR. constructor.
  + intros ? Imp. inversion Imp.
  + intros ? tr_test. inversion tr_test;subst.
    * inversion H3.
    * inversion H3;subst. eapply m_now. constructor.
  + intros ? ? ? ? ? tr_proc tr_test.
    inversion tr_proc.
Qed.

Lemma copycat_must_not_pass_MySynchTest3 : ¬ ccat must_pass MySynchTest3.
Proof.
  intro Imp. inversion Imp; subst.
  + now eapply MySynchTest3_is_not_good.
  + assert (g (a ! (0) • 𝟘)^(O) must_pass (g 𝟘)).
    { eapply com; try constructor. 2 : { constructor. }
    simpl. eauto. }
    simpl in *.
    assert (¬ g (a ! O • 𝟘) must_pass g 𝟘).
    { intro Imp'; inversion Imp'; subst.
      * inversion H0.
      * inversion ex0. inversion H0;subst. inversion l. inversion l. inversion l2. }
    contradiction.
Qed.

Example copycat_is_not_NIL : g 𝟘 ⋢ₘᵤₛₜᵢ ccat.
Proof.
  intros Hyp.
  eapply copycat_must_not_pass_MySynchTest3.
  eapply Hyp.
  eapply NIL_must_MySynchTest3.
Qed.

Lemma constant_must_not_pass_MySynchTest3 : ¬ const must_pass MySynchTest3.
Proof.
  intro Imp. inversion Imp; subst.
  + now eapply MySynchTest3_is_not_good.
  + assert (g (a ! O • 𝟘)^(O) must_pass (g 𝟘)).
    { eapply com; try constructor. 2 : { constructor. }
    simpl. eauto. }
    simpl in *.
    assert (¬ g (a ! O • 𝟘) must_pass g 𝟘).
    { intro Imp'; inversion Imp'; subst.
      * inversion H0.
      * inversion ex0. inversion H0;subst. inversion l. inversion l. inversion l2. }
    contradiction.
Qed.

Example constant_is_not_NIL : g 𝟘 ⋢ₘᵤₛₜᵢ const.
Proof.
  intros Hyp.
  eapply constant_must_not_pass_MySynchTest3.
  eapply Hyp.
  eapply NIL_must_MySynchTest3.
Qed.

End copy_cats.

Section code_refinement.

Section Duplicate_memory.

Context {be : Equation ValueData} {M : proc} {P : proc} {Q : proc}.

Lemma lts_tau_choice_inv (X Y q : proc) 𝜆 :
  g ((𝛕 • X) + (𝛕 • Y)) ⟶{𝜆} q -> 𝜆 = τ /\ (q = X \/ q = Y).
Proof.
  intros H. inversion H; subst;
    match goal with H' : lts (g (𝛕 • _)) _ _ |- _ => inversion H'; subst end; auto.
Qed.

Lemma wt_proc_par_right (X M0 M' : proc) s : M0 ⟹[s] M' -> (X ‖ M0) ⟹[s] (X ‖ M').
Proof.
  intros w. induction w as [|? ? ? ? l w IH|? ? ? ? ? l w IH].
  - constructor.
  - eapply wt_tau; [|exact IH]. apply lts_parR. exact l.
  - eapply wt_act; [|exact IH]. apply lts_parR. exact l.
Qed.

Lemma wt_proc_par_decomp (q' : proc) s :
  forall M0, (M0 ‖ g ((𝛕 • P) + (𝛕 • Q))) ⟹[s] q' ->
    (exists M', q' = M' ‖ g ((𝛕 • P) + (𝛕 • Q)) /\ M0 ⟹[s] M')
    \/ (exists r, r ⋍ q' /\ ((P ‖ M0) ⟹[s] r \/ (Q ‖ M0) ⟹[s] r)).
Proof.
  intros M0 w. remember (M0 ‖ g ((𝛕 • P) + (𝛕 • Q))) as X eqn:HeqX. revert M0 HeqX.
  induction w as [|? ? ? ? l w IH|? ? ? ? ? l w IH]; intros M0 ->.
  - left. exists M0. split; [reflexivity | constructor].
  - inversion l as [ | | | | | | | | ? ? ? ? ? ? HM Hc | ? ? ? ? ? ? Hc HM
                    | ? ? ? ? HM | ? ? ? ? Hc | | ]; subst.
    + apply lts_tau_choice_inv in Hc as [? _]. discriminate.
    + apply lts_tau_choice_inv in Hc as [? _]. discriminate.
    + destruct (IH _ eq_refl) as [(M' & -> & wM) | (r & Hr & [wr | wr])].
      * left. exists M'. split; [reflexivity | eapply wt_tau; [exact HM | exact wM]].
      * right. exists r. split; [exact Hr | left].
        eapply wt_tau; [ | exact wr]. apply lts_parR. exact HM.
      * right. exists r. split; [exact Hr | right].
        eapply wt_tau; [ | exact wr]. apply lts_parR. exact HM.
    + right. apply lts_tau_choice_inv in Hc as [_ [-> | ->]].
      * assert ((M0 ‖ P) ⋍ (P ‖ M0)) as Hcom by apply cgr_par_com.
        destruct (eq_spec_wt _ _ Hcom _ _ w) as (r & wr & Hr).
        exists r. split; [exact Hr | left; exact wr].
      * assert ((M0 ‖ Q) ⋍ (Q ‖ M0)) as Hcom by apply cgr_par_com.
        destruct (eq_spec_wt _ _ Hcom _ _ w) as (r & wr & Hr).
        exists r. split; [exact Hr | right; exact wr].
  - inversion l as [ | | | | | | | | | | ? ? ? ? HM | ? ? ? ? Hc | | ]; subst.
    + destruct (IH _ eq_refl) as [(M' & -> & wM) | (r & Hr & [wr | wr])].
      * left. exists M'. split; [reflexivity | eapply wt_act; [exact HM | exact wM]].
      * right. exists r. split; [exact Hr | left].
        eapply wt_act; [ | exact wr]. apply lts_parR. exact HM.
      * right. exists r. split; [exact Hr | right].
        eapply wt_act; [ | exact wr]. apply lts_parR. exact HM.
    + apply lts_tau_choice_inv in Hc as [? _]. discriminate.
Qed.

Lemma terminate_proc_par :
  forall M0, (P ‖ M0) ⤓ -> (Q ‖ M0) ⤓ -> (M0 ‖ g ((𝛕 • P) + (𝛕 • Q))) ⤓.
Proof.
  intros M0 HP. remember (P ‖ M0) as X eqn:HeqX. revert M0 HeqX.
  induction HP as [X HX IH]. intros M0 -> HQ.
  constructor. intros q l.
  inversion l as [ | | | | | | | | ? ? ? ? ? ? HM Hc | ? ? ? ? ? ? Hc HM
                | ? ? M0' ? HM | ? ? ? ? Hc | | ]; subst.
  - apply lts_tau_choice_inv in Hc as [? _]. discriminate.
  - apply lts_tau_choice_inv in Hc as [? _]. discriminate.
  - eapply (IH (P ‖ M0')); [apply lts_parR; exact HM | reflexivity | ].
    eapply terminate_preserved_by_lts_tau; [exact HQ | ]. apply lts_parR. exact HM.
  - apply lts_tau_choice_inv in Hc as [_ [-> | ->]].
    + eapply terminate_preserved_by_eq; [constructor; exact HX | apply cgr_par_com].
    + eapply terminate_preserved_by_eq; [exact HQ | apply cgr_par_com].
Qed.

Lemma cnv_proc_par s : forall M0,
  (P ‖ M0) ⇓ s -> (Q ‖ M0) ⇓ s -> (M0 ‖ g ((𝛕 • P) + (𝛕 • Q))) ⇓ s.
Proof.
  induction s as [|μ s IHs]; intros M0 HP HQ.
  - constructor.
    eapply terminate_proc_par; [eapply cnv_terminate; exact HP | eapply cnv_terminate; exact HQ].
  - constructor.
    + eapply terminate_proc_par; [eapply cnv_terminate; exact HP | eapply cnv_terminate; exact HQ].
    + intros q w.
      destruct (wt_proc_par_decomp _ _ _ w) as [(M' & -> & wM) | (r & Hr & [wr | wr])].
      * apply IHs.
        -- eapply cnv_preserved_by_wt_act; [exact HP | apply wt_proc_par_right; exact wM].
        -- eapply cnv_preserved_by_wt_act; [exact HQ | apply wt_proc_par_right; exact wM].
      * rewrite <- Hr. eapply cnv_preserved_by_wt_act; [exact HP | exact wr].
      * rewrite <- Hr. eapply cnv_preserved_by_wt_act; [exact HQ | exact wr].
Qed.

Lemma Proc_par_refinement : g ((𝛕 • (P ‖ M)) + (𝛕 • (Q ‖ M))) ᴠᴄᴄꜱ⊑ₘᵤₛₜᵢ (M ‖ g ((𝛕 • P) + (𝛕 • Q))).
Proof.
  apply must_iff_acceptance_set_VCCS_without_toFW.
  split.
  + intros s h_conv. apply cnv_proc_par.
    - eapply cnv_preserved_by_lts_tau; [exact h_conv | apply lts_choiceL, lts_tau].
    - eapply cnv_preserved_by_lts_tau; [exact h_conv | apply lts_choiceR, lts_tau].
  + intros s q' conv wk_tr stable.
    destruct (wt_proc_par_decomp _ _ _ wk_tr) as [(M' & -> & wM) | (r & Hr & Hw)].
    - exfalso. apply stable, lts_performs_spec2.
      exists (M' ‖ P). apply lts_parR, lts_choiceL, lts_tau.
    - exists r. repeat split.
      * destruct Hw as [wr | wr].
        -- eapply wt_tau; [apply lts_choiceL, lts_tau | exact wr].
        -- eapply wt_tau; [apply lts_choiceR, lts_tau | exact wr].
      * symmetry in Hr. eapply stable_preserved_by_eq in Hr; eauto.
      * assert ((⌈ αᴘᴠᴄᴄꜱ ∘ αᴛᴠᴄᴄꜱ ⌉ coR r) ≡ ⌈ αᴘᴠᴄᴄꜱ ∘ αᴛᴠᴄᴄꜱ ⌉ coR q')%stdpp as Heq.
        { eapply Proper_lts_pre_co_actions in Hr. eauto. }
        rewrite Heq. set_solver.
Qed.

(** A memory is a parallel composition of outputs without continuation:
    [c_1 ! v_1 • 𝟘 ‖ ... ‖ c_n ! v_n • 𝟘]. *)
Inductive Memory : proc -> Prop :=
| Memory_output (c : Channel) (v : Value) : Memory (g (c ! v • 𝟘))
| Memory_par (M1 M2 : proc) : Memory M1 -> Memory M2 -> Memory (M1 ‖ M2).

Notation 𝚷 M := (Memory M).

Corollary Memory_refinement : 𝚷 M -> 
  g ((𝛕 • (P ‖ M)) + (𝛕 • (Q ‖ M))) ᴠᴄᴄꜱ⊑ₘᵤₛₜᵢ (M ‖ g ((𝛕 • P) + (𝛕 • Q))).
Proof.
  intros. eapply Proc_par_refinement; eauto.
Qed.

End Duplicate_memory.

Section Parallel_with_IfThenElse.

Context {be : Equation ValueData} {M : proc} {P : proc} {Q : proc}.

Lemma parallel_and_ifthenelse_refinement :
  ν (M ‖ (If be Then P Else Q)) ⋍ (If be Then ν (M ‖ P) Else ν (M ‖ Q)).
Proof.
  destruct (Eval_Eq 0 be) as [[|]|] eqn:HE.
  - etrans.
    + eapply cgr_res. eapply cgr_fullpar; [reflexivity | eapply cgr_if_true; eauto].
    + eapply cgr_if_true_rev; eauto.
  - etrans.
    + eapply cgr_res. eapply cgr_fullpar; [reflexivity | eapply cgr_if_false; eauto].
    + eapply cgr_if_false_rev; eauto.
  - revert HE. generalize be.
    intros [[?|?] [?|?]]; simpl; repeat case_decide; try done; lia.
Qed.

End Parallel_with_IfThenElse.

Section Private_memory_refinement.

Context {be : Equation ValueData} {c : Channel} {v : Value} {P : proc} {Q : proc}.

Definition mem_inside := g (c ? • (If be Then (ν ((bvar 0 ! v • 𝟘) ‖ P)) 
                                         Else (ν ((bvar 0 ! v • 𝟘) ‖ Q)))).


Definition mem_outside := ν (g (bvar 0 ! v • 𝟘) ‖ g (c ? • (If be Then P Else Q ))).

Example mem_outside_is_above_mem_inside : mem_inside ᴠᴄᴄꜱ⊑ₘᵤₛₜᵢ mem_outside.
Proof.
  apply must_iff_acceptance_set_VCCS_without_toFW.
  split.
  + intros s h_conv. dependent induction h_conv.
    * constructor. constructor. intros. repeat lts_inversion lts.
    * constructor.
      - constructor. intros. repeat lts_inversion lts.
      - intros. inversion H2;subst.
        ++ repeat lts_inversion lts.
        ++ repeat lts_inversion lts.
           ** destruct μ as [[[?|?] ?]|[[?|?] ?]]; discriminate.
           ** destruct μ as [[[?|?] ?]|[[?|?] ?]]; try discriminate.
              injection H6 as <- <-.
              assert (mem_inside ⟹{ActIn (cst c, v0)}
                        ((If be Then ν (g (bvar 0 ! v • 𝟘) ‖ P)
                                Else ν (g (bvar 0 ! v • 𝟘) ‖ Q)) ^ v0)) as h_wk.
              { eapply lts_to_wt. eapply lts_input. }
              eapply H0 in h_wk as Hcv. simpl in Hcv.
              destruct (eq_spec_wt _ _ (@parallel_and_ifthenelse_refinement _ _ _ _) q nil w) as (r & Hr & Heqr).
              eapply cnv_preserved_by_wt_nil in Hcv. 2 : { exact Hr. }
              rewrite Heqr in Hcv. eauto.
  + intros s q' conv wk_tr stable.
    inversion wk_tr;subst.
    * exists mem_inside. repeat split.
      - constructor.
      - intros Hp. apply Hp. reflexivity.
      - intros i mem. (compute_coR_g mem). set_solver.
    * inversion l. subst. repeat lts_inversion lts.
    * repeat lts_inversion lts.
      - destruct μ as [[[?|?] ?]|[[?|?] ?]]; discriminate.
      - destruct μ as [[[?|?] ?]|[[?|?] ?]]; try discriminate.
        injection H as <- <-.
        destruct (eq_spec_wt _ _ (@parallel_and_ifthenelse_refinement _ _ _ _) q' s0 w) as (q'' & wk_tr1 & eq1).
        exists q''. repeat split.
        ++ eapply wt_push_left. eapply lts_to_wt. constructor. simpl. eauto.
        ++ symmetry in eq1. eapply stable_preserved_by_eq in eq1; eauto.
        ++ assert ((⌈ αᴘᴠᴄᴄꜱ ∘ αᴛᴠᴄᴄꜱ ⌉ coR q'') ≡ ⌈ αᴘᴠᴄᴄꜱ ∘ αᴛᴠᴄᴄꜱ ⌉ coR q')%stdpp as Heq.
           { eapply Proper_lts_pre_co_actions in eq1. eauto. }
           rewrite Heq. set_solver.
Qed.

End Private_memory_refinement.

End code_refinement.

End VCCS_examples.
