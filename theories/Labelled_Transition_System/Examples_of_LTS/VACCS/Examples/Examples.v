(* begin hide *)
(*
   Copyright (c) 2024 Gaëtan Lopez <gaetanlopez.maths@gmail.com>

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
From TestingTheory Require Import InputOutputActions ActTau Must VACCS.Characterisations.Must_Characterisation
gLts Bisimulation Lts_OBA Lts_FW Lts_OBA_FB ParallelLTSConstruction
InteractionBetweenLts Testing_Predicate DefinitionAS VACCS.Language.LTS VACCS_Good VACCS.Language.gLts_Instance
Convergence WeakTransitions Subset_Act MultisetLTSConstruction Termination
ForwarderConstruction.



(** ** VACCS **)
(** *** Applications *)

Section VACCS_examples.

Context `{VP : VACCS_Parameters}.

(** **** We assume that there is at least one channel and two values *)
Context {a : Channel} {O : Value} {I : Value} {neq : O ≠ I}.

Definition const : proc := a ? • (a ! O • 𝟘).

Definition ccat : proc := a ? • (a ! (0) • 𝟘).

Example copycat_is_above_NIL : g 𝟘 ᴠᴀᴄᴄꜱ⊑ₘᵤₛₜᵢ ccat.
Proof.
  intros e Hyp.
  dependent induction Hyp.
  (* the induction hypotheses keep the names the proof expects *)
  all: try rename H1 into H2, H0 into H1, H into H0.
  - eapply m_now. eauto.
  - clear H2.
    eapply m_step; eauto.
    + inversion ex; subst. inversion H; subst.
      * lts_inversion lts.
      * exists (ccat ∣ b2). eapply ParRight. eauto.
      * inversion l1.
    + intros. eauto. inversion H.
    + intros. destruct μ1 as [ (*Input*) b | (*Output*) b ].
      * inversion H2. subst. simpl in *.
        eapply simplify_match_input in H. subst.
        destruct (decide (good_VACCS t')).
        -- eapply m_now. eauto.
        -- eapply m_step; eauto.
           ++ inversion ex. inversion H; subst.
              ** inversion l.
              ** unfold lts_step in l; simpl in *.
                 assert (lts e ((cst a , v) !) t') as HypTr; eauto.
                 eapply OBA_with_FB_Fifth_Axiom in HypTr 
                    as [(t'' & HypTr' & t'0 & HypTr'0 & equiv')|(t'' & HypTr' & equiv'')]; eauto.
                 --- exists (a ! v • 𝟘 ∣ t''). eapply ParRight. eauto.
                 --- assert (lts (a ! v • 𝟘) ((cst a , v) !) (g 𝟘)).
                     { eauto with cgr. }
                      exists ((g 𝟘) ∣ t''). eapply ParSync; eauto.
                     simpl; eauto.
              ** inversion l1.
           ++ intros. lts_inversion lts.
           ++ intros. unfold lts_step in H2; simpl in *.
              destruct (decide (good_VACCS t'0)) as [happy | not_happy].
              ** now eapply m_now.
              ** eapply (OBA_with_FB_First_Axiom e t' t'0) in H3
                    as (e1 & HypTr1 & e'1 & HypTr'1 & equiv); eauto.
                 eapply (@must_eq_client proc); eauto. assert (¬ good_VACCS e'1) as not_happy'.
                 { eapply unoutcome_preserved_by_eq; eauto. }
                 assert (¬ good_VACCS e1) as not_happy''.
                 { eapply unoutcome_preserved_by_lts_non_blocking_action_converse; eauto.
                   unfold non_blocking; simpl. exists (cst a , v); eauto. }
                 assert (ccat must_pass e1); eauto.
                 eapply must_preserved_by_synch_if_notoutcome; eauto.
                 simpl; eauto.
           ++ intros. inversion H4; subst. simpl in *.
              eapply simplify_match_output in H. subst. 
              eapply OBA_with_FB_Fourth_Axiom in H3 as (e'1 & HypTr'1 & equiv1); eauto.
              eapply (@must_eq_client proc); eauto.
      * lts_inversion lts.
Qed.

Example NIL_is_above_copycat : ccat ᴠᴀᴄᴄꜱ⊑ₘᵤₛₜᵢ (g 𝟘).
Proof.
  intros t Hyp.
  assert (ccat must_pass t) as Mq; eauto.
  dependent induction Hyp.
  - now eapply m_now.
  - inversion ex. inversion H2; subst.
    + inversion l.
    + eapply m_step.
      * eauto. 
      * exists ((g 𝟘) ∣ b2). eapply ParRight; eauto.
      * intros. lts_inversion lts.
      * intros. eapply H0. eauto. eauto. eapply et. eauto.
      * intros. lts_inversion lts.
    + inversion l1; subst.
      eapply simplify_match_input in eq. subst.
      assert (((cst a ! (bvar 0) • 𝟘) ^ v) must_pass b2) as Mq'.
      { eapply must_preserved_by_synch_if_notoutcome ; eauto. simpl; eauto. }
      inversion Mq'.
      * assert (good_VACCS t).
        { eapply outcome_preserved_by_lts_non_blocking_action_converse; eauto.
          eexists; eauto. } contradiction.
      * inversion ex0; subst. lts_inversion lts.
        -- lts_inversion lts.
        -- eapply (OBA_with_FB_First_Axiom t b2 b0) in l2 
              as (t'' & HypTr'' & p'1 & HypTr'1 & equiv'1); eauto.
           eapply m_step; eauto.
           ++ exists ((g 𝟘) ∣ t''). eapply ParRight. eauto.
           ++ intros. lts_inversion lts.
           ++ intros. lts_inversion lts.
        -- inversion l0; subst.
           eapply simplify_match_output in eq. subst.
           eapply OBA_with_FB_Fourth_Axiom in l2 as (t''1 & HypTr''1 & equiv''1) ; eauto.
           eapply (@must_preserved_by_lts_tau_clt proc) in Mq; eauto.
           eapply m_step; eauto.
           ++ exists ((g 𝟘) ∣ t''1). eapply ParRight. eauto.
           ++ intros. lts_inversion lts.
           ++ intros. lts_inversion lts.
Qed.

Example copycat_is_above_constant : const ᴠᴀᴄᴄꜱ⊑ₘᵤₛₜᵢ ccat.
Proof.
  intros t HypMust.
  dependent induction HypMust.
  - now apply m_now.
  - eapply m_step; eauto.
    + inversion ex; subst. inversion H2; subst.
      * inversion l.
      * exists (ccat ∣ b2). eapply ParRight. eauto.
      * inversion l1; subst.
        eapply simplify_match_input in eq as eq'; subst.
        eexists. eapply ParSync; eauto.
        unfold ccat. eapply lts_input; eauto.
    + intros. eauto. inversion H2.
    + intros. inversion H3; subst.
      eapply simplify_match_input in H2 as eq;subst.
      assert (¬ good_VACCS t') as not_happy'.
      { eapply unoutcome_preserved_by_lts_non_blocking_action; eauto.
        exists (cst a , v); eauto. }
      eapply m_step; eauto.
      * pose proof H4 as Mp'.
        eapply (must_preserved_by_synch_if_notoutcome const ((cst a ! cst O • 𝟘) ^ v) t t' (ActIn (cst a , v))) in Mp'; eauto.
        inversion Mp'. contradiction.
        inversion ex0. inversion H5; subst.
        -- inversion l.
        -- exists ((cst a ! (bvar 0) • 𝟘) ^ v ∣ b2). eapply ParRight; eauto.
        -- inversion l1; subst. eapply simplify_match_output in eq as eq'; subst.
           assert (t' ⟶[ActIn (cst a , cst O)] b2) as l'2; eauto.
           eapply TransitionShapeForInput in l2 as (p1 & g1 & r1 & n & equiv1 & equiv2 & eq1).
           edestruct (Congruence_Respects_Transition t') as (t'1 & Tr'1 & equiv'1). 
           { exists (Ѵ n (((gpr_input (a) p1 + g1) ‖ r1))). split; eauto. eapply lts_res_ext_n. eapply lts_parL.
             eapply lts_choiceL. instantiate (2 := ActIn (cst a , v)). simpl. eapply lts_input. }
           simpl. exists (g 𝟘 , t'1). eapply ParSync.
           ++ symmetry in H2. exact H2.
           ++ eapply lts_output.
           ++ eauto.
        -- eapply m_step; eauto.
        -- eapply lts_input.
      * intros p' tr_tau. inversion tr_tau.
      * intros. destruct (decide (good_VACCS t'0)) as [happy | not_happy].
        -- now eapply m_now.
        -- eapply (OBA_with_FB_First_Axiom t t' t'0) in H4 
                    as (t1 & HypTr1 & t'1 & HypTr'1 & equiv); eauto.
           eapply (@must_eq_client proc); eauto. assert (¬ good_VACCS t'1) as not_happy''.
           { eapply unoutcome_preserved_by_eq; eauto. }
           assert (¬ good_VACCS t1) as not_happy'''.
           { eapply unoutcome_preserved_by_lts_non_blocking_action_converse; eauto.
             unfold non_blocking; simpl. exists (cst a , v); eauto. }
           assert (ccat must_pass t1); eauto.
           eapply must_preserved_by_synch_if_notoutcome; eauto.
      * intros. inversion H6; subst.
        eapply simplify_match_output in H5 as eq; subst.
        assert (lts t ((cst a , v) !) t') as l2; eauto.
        eapply OBA_with_FB_Fourth_Axiom in l2 as (t'1 & HypTr'1 & equiv1); eauto.
        eapply (@must_eq_client proc); eauto. assert (const must_pass t) as Mp. eapply m_step; eauto.
        assert (const must_pass t'1) as Mp';eauto.
        assert (ccat must_pass t'1); eauto. eapply NIL_is_above_copycat. eauto.
Qed.

Example NIL_is_above_constant : const ᴠᴀᴄᴄꜱ⊑ₘᵤₛₜᵢ (g 𝟘).
Proof.
  intros e Hyp. eapply NIL_is_above_copycat. eapply copycat_is_above_constant. exact Hyp.
Qed.

Definition Test := (cst a ! cst I • 𝟘) ‖ (cst a ? • (If (bvar 0 == cst I) Then ① Else (g 𝟘))).

Lemma this_Test_is_not_good : ¬ good_VACCS Test.
Proof. intro imp. inversion imp; subst. inversion H0; subst; inversion H. Qed.

Lemma NIL_must_this_TEST :  (g 𝟘) must_pass Test.
Proof.
  eapply m_step.
  - eapply this_Test_is_not_good.
  - exists (g 𝟘 ∣ (g 𝟘 ‖ ((If (bvar 0 == cst I) Then ① Else (g 𝟘))^(cst I)))).
    eapply ParRight. eapply lts_comL; eauto with cgr.
  - intros ? imp. inversion imp.
  - intros. inversion H; subst; repeat lts_inversion lts.
    constructor. constructor. right. constructor. constructor. simpl.
    eapply decide_True; eauto.
  - intros. lts_inversion lts.
Qed.

Example constant_is_not_above_NIL : (g 𝟘) ⋢ₘᵤₛₜᵢ const.
Proof.
  intro imp.
  assert (const must_pass Test).
  { eapply imp. eapply NIL_must_this_TEST. }
  inversion H.
  + eapply this_Test_is_not_good; eauto.
  + assert (((cst a ! cst O • 𝟘)^(cst I)) must_pass ((g 𝟘) ‖ (cst a ? • (If (bvar 0 == cst I) Then ① Else (g 𝟘))))) as Mp.
    { eapply com; eauto. 2: { eapply lts_input. } 2: { eapply lts_parL. eapply lts_output. }
    simpl; eauto. }
    simpl in Mp.
    assert ((g 𝟘) must_pass ((g 𝟘) ‖ ((If ((bvar 0) == cst I)
                                           Then ① 
                                           Else 𝟘)^(cst O)))) as Mp'.
    { eapply (@must_preserved_by_synch_if_notoutcome proc); eauto. intro imp'.
      inversion imp'; subst. inversion H1. inversion H0. inversion H0.
      2 : { eapply lts_output. } 2 : { eapply lts_parR. eapply lts_input. }
      simpl; eauto. } simpl in Mp'. inversion Mp'.
    ++ inversion H0; subst. inversion H2.
       * inversion H1.
       * inversion H1; subst.
         - simpl in H7. rewrite decide_False in H7. inversion H7.
           eapply neq.
         - inversion H5.
    ++ inversion ex0. repeat lts_inversion lts.
Qed.

Example NIL_is_equivalent_to_ccat : ccat ≂ₘᵤₛₜᵢ (g 𝟘).
Proof.
  split.
  + eapply copycat_is_above_NIL.
  + eapply NIL_is_above_copycat.
Qed.

Section code_refinement.

Section Duplicate_memory.

Context {be : Equation ValueData} {M : proc} {P : proc} {Q : proc}.

Lemma lts_tau_choice_inv (X Y q : proc) 𝜆 :
  g ((𝛕 • X) + (𝛕 • Y)) ⟶{𝜆} q -> 𝜆 = τ /\ (q = X \/ q = Y).
Proof.
  intros H. inversion H; subst;
    match goal with H' : lts (g (𝛕 • _)) _ _ |- _ => inversion H'; subst end; auto.
Qed.

Lemma lts_proc_par_inv (M0 p' : proc) 𝜆 :
  (M0 ‖ g ((𝛕 • P) + (𝛕 • Q))) ⟶{𝜆} p' ->
    (exists M0', p' = M0' ‖ g ((𝛕 • P) + (𝛕 • Q)) /\ M0 ⟶{𝜆} M0')
    \/ (𝜆 = τ /\ (p' = M0 ‖ P \/ p' = M0 ‖ Q)).
Proof.
  intros l.
  inversion l as [ | | | | | | | | ? ? ? ? ? ? HM Hc | ? ? ? ? ? ? Hc HM
                | ? ? M0' ? HM | ? ? ? ? Hc | | ]; subst.
  - apply lts_tau_choice_inv in Hc as [? _]. discriminate.
  - apply lts_tau_choice_inv in Hc as [? _]. discriminate.
  - left. exists M0'. split; [reflexivity | exact HM].
  - right. apply lts_tau_choice_inv in Hc as [-> [-> | ->]]; auto.
Qed.

Lemma proc_par_fw_eq (X M0 : proc) (m : MO (ExtAct TypeOfActions)) :
  ((M0 ‖ X) ▷ m) ⋍ ((X ‖ M0) ▷ m).
Proof. apply fw_eq_id_MO; [apply cgr_par_com | reflexivity]. Qed.

Lemma fw_proc_par_decomp s q' : forall M0 m,
  ((M0 ‖ g ((𝛕 • P) + (𝛕 • Q))) ▷ m) ⟹[s] q' ->
    (exists M' m', q' = (M' ‖ g ((𝛕 • P) + (𝛕 • Q))) ▷ m'
                   /\ ((P ‖ M0) ▷ m) ⟹[s] ((P ‖ M') ▷ m')
                   /\ ((Q ‖ M0) ▷ m) ⟹[s] ((Q ‖ M') ▷ m'))
    \/ (exists r, r ⋍ q' /\ (((P ‖ M0) ▷ m) ⟹[s] r \/ ((Q ‖ M0) ▷ m) ⟹[s] r)).
Proof.
  intros M0 m w.
  remember ((M0 ‖ g ((𝛕 • P) + (𝛕 • Q))) ▷ m) as X eqn:HeqX. revert M0 m HeqX.
  induction w as [|? ? ? ? l w IH|? ? ? ? ? l w IH]; intros M0 m ->.
  - left. exists M0, m. repeat split; constructor.
  - inversion l as [? ? ? ? lp | ? ? ? m2 lm | ? ? ? ? ? m2 eq lp lm]; subst.
    + apply lts_proc_par_inv in lp as [(M0' & -> & HM) | (_ & [-> | ->])].
      * destruct (IH _ _ eq_refl) as [(M' & m' & -> & wP & wQ) | (r & Hr & [wr | wr])].
        -- left. exists M', m'. repeat split.
           ++ eapply wt_tau; [ | exact wP]. apply ParLeft. apply lts_parR. exact HM.
           ++ eapply wt_tau; [ | exact wQ]. apply ParLeft. apply lts_parR. exact HM.
        -- right. exists r. split; [exact Hr | left].
           eapply wt_tau; [ | exact wr]. apply ParLeft. apply lts_parR. exact HM.
        -- right. exists r. split; [exact Hr | right].
           eapply wt_tau; [ | exact wr]. apply ParLeft. apply lts_parR. exact HM.
      * right. destruct (eq_spec_wt _ _ (proc_par_fw_eq P M0 m) _ _ w) as (r & wr & Hr).
        exists r. split; [exact Hr | left; exact wr].
      * right. destruct (eq_spec_wt _ _ (proc_par_fw_eq Q M0 m) _ _ w) as (r & wr & Hr).
        exists r. split; [exact Hr | right; exact wr].
    + destruct (IH _ _ eq_refl) as [(M' & m' & -> & wP & wQ) | (r & Hr & [wr | wr])].
      * left. exists M', m'. repeat split.
        -- eapply wt_tau; [ | exact wP]. apply ParRight. exact lm.
        -- eapply wt_tau; [ | exact wQ]. apply ParRight. exact lm.
      * right. exists r. split; [exact Hr | left].
        eapply wt_tau; [ | exact wr]. apply ParRight. exact lm.
      * right. exists r. split; [exact Hr | right].
        eapply wt_tau; [ | exact wr]. apply ParRight. exact lm.
    + apply lts_proc_par_inv in lp as [(M0' & -> & HM) | (Heq & _)]; [ | discriminate].
      destruct (IH _ _ eq_refl) as [(M' & m' & -> & wP & wQ) | (r & Hr & [wr | wr])].
      * left. exists M', m'. repeat split.
        -- eapply wt_tau; [ | exact wP].
           eapply ParSync; [exact eq | apply lts_parR; exact HM | exact lm].
        -- eapply wt_tau; [ | exact wQ].
           eapply ParSync; [exact eq | apply lts_parR; exact HM | exact lm].
      * right. exists r. split; [exact Hr | left].
        eapply wt_tau; [ | exact wr].
        eapply ParSync; [exact eq | apply lts_parR; exact HM | exact lm].
      * right. exists r. split; [exact Hr | right].
        eapply wt_tau; [ | exact wr].
        eapply ParSync; [exact eq | apply lts_parR; exact HM | exact lm].
  - inversion l as [? ? ? ? lp | ? ? ? m2 lm | ]; subst.
    + apply lts_proc_par_inv in lp as [(M0' & -> & HM) | (Heq & _)]; [ | discriminate].
      destruct (IH _ _ eq_refl) as [(M' & m' & -> & wP & wQ) | (r & Hr & [wr | wr])].
      * left. exists M', m'. repeat split.
        -- eapply wt_act; [ | exact wP]. apply ParLeft. apply lts_parR. exact HM.
        -- eapply wt_act; [ | exact wQ]. apply ParLeft. apply lts_parR. exact HM.
      * right. exists r. split; [exact Hr | left].
        eapply wt_act; [ | exact wr]. apply ParLeft. apply lts_parR. exact HM.
      * right. exists r. split; [exact Hr | right].
        eapply wt_act; [ | exact wr]. apply ParLeft. apply lts_parR. exact HM.
    + destruct (IH _ _ eq_refl) as [(M' & m' & -> & wP & wQ) | (r & Hr & [wr | wr])].
      * left. exists M', m'. repeat split.
        -- eapply wt_act; [ | exact wP]. apply ParRight. exact lm.
        -- eapply wt_act; [ | exact wQ]. apply ParRight. exact lm.
      * right. exists r. split; [exact Hr | left].
        eapply wt_act; [ | exact wr]. apply ParRight. exact lm.
      * right. exists r. split; [exact Hr | right].
        eapply wt_act; [ | exact wr]. apply ParRight. exact lm.
Qed.

Lemma fw_terminate_proc_par : forall M0 m,
  ((P ‖ M0) ▷ m) ⤓ -> ((Q ‖ M0) ▷ m) ⤓ -> ((M0 ‖ g ((𝛕 • P) + (𝛕 • Q))) ▷ m) ⤓.
Proof.
  intros M0 m HP. remember ((P ‖ M0) ▷ m) as X eqn:HeqX. revert M0 m HeqX.
  induction HP as [X HX IH]. intros M0 m -> HQ.
  constructor. intros q l.
  inversion l as [? ? ? ? lp | ? ? ? m2 lm | ? ? ? ? ? m2 eq lp lm]; subst.
  - apply lts_proc_par_inv in lp as [(M0' & -> & HM) | (_ & [-> | ->])].
    + eapply (IH ((P ‖ M0') ▷ m)); [ | reflexivity | ].
      * apply ParLeft. apply lts_parR. exact HM.
      * eapply terminate_preserved_by_lts_tau; [exact HQ | ].
        apply ParLeft. apply lts_parR. exact HM.
    + eapply terminate_preserved_by_eq; [constructor; exact HX | symmetry; apply proc_par_fw_eq].
    + eapply terminate_preserved_by_eq; [exact HQ | symmetry; apply proc_par_fw_eq].
  - eapply (IH ((P ‖ M0) ▷ m2)); [ | reflexivity | ].
    + apply ParRight. exact lm.
    + eapply terminate_preserved_by_lts_tau; [exact HQ | ]. apply ParRight. exact lm.
  - apply lts_proc_par_inv in lp as [(M0' & -> & HM) | (Heq & _)]; [ | discriminate].
    eapply (IH ((P ‖ M0') ▷ m2)); [ | reflexivity | ].
    + eapply ParSync; [exact eq | apply lts_parR; exact HM | exact lm].
    + eapply terminate_preserved_by_lts_tau; [exact HQ | ].
      eapply ParSync; [exact eq | apply lts_parR; exact HM | exact lm].
Qed.

Lemma fw_cnv_proc_par s : forall M0 m,
  ((P ‖ M0) ▷ m) ⇓ s -> ((Q ‖ M0) ▷ m) ⇓ s -> ((M0 ‖ g ((𝛕 • P) + (𝛕 • Q))) ▷ m) ⇓ s.
Proof.
  induction s as [|μ s IHs]; intros M0 m HP HQ.
  - constructor.
    apply fw_terminate_proc_par; [eapply cnv_terminate; exact HP | eapply cnv_terminate; exact HQ].
  - constructor.
    + apply fw_terminate_proc_par; [eapply cnv_terminate; exact HP | eapply cnv_terminate; exact HQ].
    + intros q w.
      destruct (fw_proc_par_decomp _ _ _ _ w) as [(M' & m' & -> & wP & wQ) | (r & Hr & [wr | wr])].
      * apply IHs.
        -- eapply cnv_preserved_by_wt_act; [exact HP | exact wP].
        -- eapply cnv_preserved_by_wt_act; [exact HQ | exact wQ].
      * rewrite <- Hr. eapply cnv_preserved_by_wt_act; [exact HP | exact wr].
      * rewrite <- Hr. eapply cnv_preserved_by_wt_act; [exact HQ | exact wr].
Qed.

Lemma Proc_par_refinement :
  g ((𝛕 • (P ‖ M)) + (𝛕 • (Q ‖ M))) ᴠᴀᴄᴄꜱ⊑ₘᵤₛₜᵢ (M ‖ g ((𝛕 • P) + (𝛕 • Q))).
Proof.
  apply must_iff_acceptance_set_VACCS. split.
  - intros s h_conv. apply fw_cnv_proc_par.
    + eapply cnv_preserved_by_lts_tau; [exact h_conv | ].
      apply ParLeft. apply lts_choiceL, lts_tau.
    + eapply cnv_preserved_by_lts_tau; [exact h_conv | ].
      apply ParLeft. apply lts_choiceR, lts_tau.
  - intros s q' h_conv w stable.
    destruct (fw_proc_par_decomp _ _ _ _ w) as [(M' & m' & -> & _ & _) | (r & Hr & Hw)].
    + exfalso. apply stable, lts_performs_spec2.
      exists ((M' ‖ P) ▷ m'). apply ParLeft. apply lts_parR, lts_choiceL, lts_tau.
    + exists r. repeat split.
      * destruct Hw as [wr | wr].
        -- eapply wt_tau; [ | exact wr]. apply ParLeft. apply lts_choiceL, lts_tau.
        -- eapply wt_tau; [ | exact wr]. apply ParLeft. apply lts_choiceR, lts_tau.
      * symmetry in Hr. eapply stable_preserved_by_eq in Hr; eauto.
      * assert ((⌈ αᴘᴠᴀᴄᴄꜱ ∘ αᴛᴠᴀᴄᴄꜱ ⌉ coR r) ≡ ⌈ αᴘᴠᴀᴄᴄꜱ ∘ αᴛᴠᴀᴄᴄꜱ ⌉ coR q')%stdpp as Heq.
        { eapply Proper_lts_pre_co_actions in Hr. eauto. }
        rewrite Heq. set_solver.
Qed.

(** A memory is a parallel composition of outputs:
    [c_1 ! v_1 • 𝟘 ‖ ... ‖ c_n ! v_n • 𝟘]. *)
Inductive Memory : proc -> Prop :=
| Memory_output (c : Channel) (v : Value) : Memory (c ! v • 𝟘)
| Memory_par (M1 M2 : proc) : Memory M1 -> Memory M2 -> Memory (M1 ‖ M2).

Notation 𝚷 M := (Memory M).

Corollary Memory_refinement : 𝚷 M ->
  g ((𝛕 • (P ‖ M)) + (𝛕 • (Q ‖ M))) ᴠᴀᴄᴄꜱ⊑ₘᵤₛₜᵢ (M ‖ g ((𝛕 • P) + (𝛕 • Q))).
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

Definition mem_outside := ν ((bvar 0 ! v • 𝟘) ‖ g (c ? • (If be Then P Else Q))).

Definition mem_inside_cont (v0 : ValueData) : proc :=
  (If be Then (ν ((bvar 0 ! v • 𝟘) ‖ P)) Else (ν ((bvar 0 ! v • 𝟘) ‖ Q))) ^ v0.

Definition mem_outside_cont (v0 : ValueData) : proc :=
  ν ((bvar 0 ! v • 𝟘) ‖ (If be Then P Else Q) ^ v0).

Lemma mem_inside_step v0 : mem_inside ⟶[ActIn (cst c, v0)] mem_inside_cont v0.
Proof. apply lts_input. Qed.

Lemma mem_outside_step v0 : mem_outside ⟶[ActIn (cst c, v0)] mem_outside_cont v0.
Proof. eapply lts_res_ext. eapply lts_parR. apply lts_input. Qed.

Lemma mem_inside_inv 𝜆 p' : mem_inside ⟶{𝜆} p' ->
  exists v0, 𝜆 = ActExt (ActIn (cst c, v0)) /\ p' = mem_inside_cont v0.
Proof. intros H. inversion H; subst. eexists. split; reflexivity. Qed.

Lemma mem_outside_inv 𝜆 p' : mem_outside ⟶{𝜆} p' ->
  exists v0, 𝜆 = ActExt (ActIn (cst c, v0)) /\ p' = mem_outside_cont v0.
Proof.
  intros H. inversion H as [ | | | | | | ? ? μ H' | ? ? H' | | | | | | ]; subst.
  - inversion H' as [ | | | | | | | | | | ? ? ? ? lo | ? ? ? ? li | | ]; subst.
    + destruct μ as [[[?|?] ?]|[[?|?] ?]]; inversion lo.
    + destruct μ as [[[?|?] ?]|[[?|?] ?]]; inversion li; subst.
      eexists. split; reflexivity.
  - inversion H' as [ | | | | | | | | ? ? ? ? ? ? lo li | ? ? ? ? ? ? lo li
                    | ? ? ? ? lo | ? ? ? ? li | | ]; subst.
    + inversion lo; subst. inversion li.
    + inversion lo.
    + inversion lo.
    + inversion li.
Qed.

Lemma mem_cont_eq v0 : mem_outside_cont v0 ⋍ mem_inside_cont v0.
Proof. unfold mem_outside_cont, mem_inside_cont. simpl. apply parallel_and_ifthenelse_refinement. Qed.

Lemma mem_cont_fw_eq v0 (m : MO (ExtAct TypeOfActions)) :
  (mem_outside_cont v0 ▷ m) ⋍ (mem_inside_cont v0 ▷ m).
Proof. apply fw_eq_id_MO; [apply mem_cont_eq | reflexivity]. Qed.

Lemma mem_fw_step_transfer (m : MO (ExtAct TypeOfActions)) 𝜆 q :
  (mem_inside ▷ m) ⟶{𝜆} q -> exists q', (mem_outside ▷ m) ⟶{𝜆} q'.
Proof.
  intros l. inversion l as [? ? ? ? lp | ? ? ? ? lm | ? ? ? ? ? ? eq lp lm]; subst.
  - apply mem_inside_inv in lp as (v0 & -> & ->).
    exists (mem_outside_cont v0 ▷ m). apply ParLeft. apply mem_outside_step.
  - eexists. apply ParRight. exact lm.
  - apply mem_inside_inv in lp as (v0 & [= ->] & ->).
    eexists. eapply ParSync; [exact eq | apply mem_outside_step | exact lm].
Qed.

Lemma mem_fw_wt_decomp s q' : forall m, (mem_outside ▷ m) ⟹[s] q' ->
    (exists m', q' = mem_outside ▷ m' /\ (mem_inside ▷ m) ⟹[s] (mem_inside ▷ m'))
    \/ (exists r, r ⋍ q' /\ (mem_inside ▷ m) ⟹[s] r).
Proof.
  intros m w. remember (mem_outside ▷ m) as X eqn:HeqX. revert m HeqX.
  induction w as [|? ? ? ? l w IH|? ? ? ? ? l w IH]; intros m ->.
  - left. exists m. split; [reflexivity | constructor].
  - inversion l as [? ? ? ? lp | ? ? ? m2 lm | ? ? ? ? ? m2 eq lp lm]; subst.
    + apply mem_outside_inv in lp as (v0 & Heq & _). discriminate.
    + destruct (IH _ eq_refl) as [(m' & -> & wI) | (r & Hr & wr)].
      * left. exists m'. split; [reflexivity | ].
        eapply wt_tau; [ | exact wI]. apply ParRight. exact lm.
      * right. exists r. split; [exact Hr | ].
        eapply wt_tau; [ | exact wr]. apply ParRight. exact lm.
    + apply mem_outside_inv in lp as (v0 & [= ->] & ->). right.
      destruct (eq_spec_wt _ _ (mem_cont_fw_eq v0 m2) _ _ w) as (r & wr & Hr).
      exists r. split; [exact Hr | ].
      eapply wt_tau; [ | exact wr].
      eapply ParSync; [exact eq | apply mem_inside_step | exact lm].
  - inversion l as [? ? ? ? lp | ? ? ? m2 lm | ]; subst.
    + apply mem_outside_inv in lp as (v0 & [= ->] & ->). right.
      destruct (eq_spec_wt _ _ (mem_cont_fw_eq v0 m) _ _ w) as (r & wr & Hr).
      exists r. split; [exact Hr | ].
      eapply wt_act; [ | exact wr]. apply ParLeft. apply mem_inside_step.
    + destruct (IH _ eq_refl) as [(m' & -> & wI) | (r & Hr & wr)].
      * left. exists m'. split; [reflexivity | ].
        eapply wt_act; [ | exact wI]. apply ParRight. exact lm.
      * right. exists r. split; [exact Hr | ].
        eapply wt_act; [ | exact wr]. apply ParRight. exact lm.
Qed.

Lemma mem_fw_terminate : forall m, (mem_inside ▷ m) ⤓ -> (mem_outside ▷ m) ⤓.
Proof.
  intros m HI. remember (mem_inside ▷ m) as X eqn:HeqX. revert m HeqX.
  induction HI as [X HX IH]. intros m ->.
  constructor. intros q l.
  inversion l as [? ? ? ? lp | ? ? ? m2 lm | ? ? ? ? ? m2 eq lp lm]; subst.
  - apply mem_outside_inv in lp as (v0 & Heq & _). discriminate.
  - eapply IH; [ | reflexivity]. apply ParRight. exact lm.
  - apply mem_outside_inv in lp as (v0 & [= ->] & ->).
    eapply terminate_preserved_by_eq; [ | symmetry; apply mem_cont_fw_eq].
    apply HX. eapply ParSync; [exact eq | apply mem_inside_step | exact lm].
Qed.

Lemma mem_fw_cnv s : forall m, (mem_inside ▷ m) ⇓ s -> (mem_outside ▷ m) ⇓ s.
Proof.
  induction s as [|μ s IHs]; intros m HI.
  - constructor. apply mem_fw_terminate. eapply cnv_terminate. exact HI.
  - constructor.
    + apply mem_fw_terminate. eapply cnv_terminate. exact HI.
    + intros q w.
      destruct (mem_fw_wt_decomp _ _ _ w) as [(m' & -> & wI) | (r & Hr & wr)].
      * apply IHs. eapply cnv_preserved_by_wt_act; [exact HI | exact wI].
      * rewrite <- Hr. eapply cnv_preserved_by_wt_act; [exact HI | exact wr].
Qed.

Example mem_outside_is_above_mem_inside : mem_inside ᴠᴀᴄᴄꜱ⊑ₘᵤₛₜᵢ mem_outside.
Proof.
  apply must_iff_acceptance_set_VACCS. split.
  - intros s h_conv. apply mem_fw_cnv. exact h_conv.
  - intros s q' h_conv w stable.
    destruct (mem_fw_wt_decomp _ _ _ w) as [(m' & -> & wI) | (r & Hr & wr)].
    + exists (mem_inside ▷ m'). repeat split.
      * exact wI.
      * intro Hp. apply stable.
        apply lts_performs_spec1 in Hp as [q l].
        apply mem_fw_step_transfer in l as [q0 l0].
        apply lts_performs_spec2. exists q0. exact l0.
      * intros x (μ & (μ' & tr & duo & b) & Heq).
        exists μ. split; [ | exact Heq]. exists μ'. repeat split; [ | exact duo | exact b].
        apply lts_performs_spec1 in tr as [q l].
        apply mem_fw_step_transfer in l as [q0 l0].
        apply lts_performs_spec2. exists q0. exact l0.
    + exists r. repeat split.
      * exact wr.
      * symmetry in Hr. eapply stable_preserved_by_eq in Hr; eauto.
      * assert ((⌈ αᴘᴠᴀᴄᴄꜱ ∘ αᴛᴠᴀᴄᴄꜱ ⌉ coR r) ≡ ⌈ αᴘᴠᴀᴄᴄꜱ ∘ αᴛᴠᴀᴄᴄꜱ ⌉ coR q')%stdpp as Heq.
        { eapply Proper_lts_pre_co_actions in Hr. eauto. }
        rewrite Heq. set_solver.
Qed.

End Private_memory_refinement.

End code_refinement.

End VACCS_examples.
