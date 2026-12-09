(* begin hide *)
(*
   Copyright (c) 2024 Nomadic Labs
   Copyright (c) 2024 Paul Laforgue <paul.laforgue@nomadic-labs.com>
   Copyright (c) 2024 Léo Stefanesco <leo.stefanesco@mpi-sws.org>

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

From Stdlib Require ssreflect.
From Stdlib.Unicode Require Import Utf8.
From Stdlib.Lists Require Import List.
Import ListNotations.
From Stdlib.Program Require Import Equality Wf.
From Stdlib.Wellfounded Require Import Inverse_Image.
From Stdlib Require Import Setoid.
From Stdlib .Logic Require Import ProofIrrelevance.

From stdpp Require Import base countable finite gmap list finite base decidable finite gmap.

From TestingTheory Require Import
  ActTau Subset_Act gLts Bisimulation Lts_OBA Lts_Finite_Non_Blocking_Chain Lts_OBA_FB Lts_FW FiniteImageLTS
  Termination WeakTransitions Convergence
  InteractionBetweenLts MultisetLTSConstruction ForwarderConstruction ParallelLTSConstruction SetLTSConstruction
  Must MustE Lift Testing_Predicate StateTransitionSystems
  DefinitionAS Soundness Completeness Equivalence
  DefinitionCI SoundnessCI CompletenessCI.

Theorem equivalence_co_inductive_acc_set_and_acc_set `{
  gLtsP : @gLts P A H, !FiniteImagegLts P A, AbsPT : !AbsAction (gLtsP := gLtsP) (gLtsT := gLtsT) P T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct),
  gLtsQ : @gLts Q A H, !FiniteImagegLts Q A, AbsQT : !AbsAction (gLtsP := gLtsQ) (gLtsT := gLtsT) Q T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct)}
  (X : gset P) (Y : gset Q) :
  X ≼ₛₑₜ_ₐₛ Y <-> X ᶜᵒ≼ₐₛ Y.
Proof.
  split.
  - eapply copre_if_prex.
  - intros hco. split. now eapply prex1_if_copre. now eapply prex2_if_copre.
Qed.

Section eq_contextual.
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

  (* * Main equivalence theorems *)
  Section FWⁿ.

  Context `{!gLtsObaFW P A} `{!gLtsObaFW Q A} `{!gLtsObaFB T A}.

  (* ** The co-inductive acceptance set characterisation on FW is equivalent to the inductive must preorder *)
  Theorem equivalence_fw_co_inductive_acc_set_and_must_i (p : P) (q : Q) :
    p ⊑ₘᵤₛₜᵢ q <-> ({[ p ]} : gset P) ᶜᵒ≼ₐₛ ({[ q ]} : gset Q).
  Proof.
    split.
    - intros hpre. eapply equivalence_co_inductive_acc_set_and_acc_set.
      eapply alt_set_singleton_iff.
      eapply equivalence_fw_acc_set_and_must_i. exact hpre.
    - intros hpre. eapply equivalence_fw_acc_set_and_must_i.
      eapply alt_set_singleton_iff. eapply equivalence_co_inductive_acc_set_and_acc_set. exact hpre.
  Qed.

  (* ---- *)

  (* ** The co-inductive acceptance set characterisation on FW is equivalent to the extensional must preorder *)
  Theorem equivalence_fw_co_inductive_acc_set_and_must {bi : Bar.BarInduction} (p : P) (q : Q) :
    pre_extensional outcome p q <-> ({[ p ]} : gset P) ᶜᵒ≼ₐₛ ({[ q ]} : gset Q).
  Proof.
    rewrite pre_extensional_eq. eapply equivalence_fw_co_inductive_acc_set_and_must_i.
  Qed.

  End FWⁿ.
  (* ---- *)
  Section Lⁿ.

  Context `{!gLtsObaFB P A, !FiniteNonBlockingChain_LtsOba P}
          `{!gLtsObaFB Q A, !FiniteNonBlockingChain_LtsOba Q}
          `{!gLtsObaFB T A, !FiniteNonBlockingChain_LtsOba T}.

  (* The label abstraction is assumed on [toFW(L)] itself. It can be obtained
     from the one on [L] through [FinitaryPreActActionForFW]. *)
  Context `{!FinitaryAbsAction (P * MO A) T αᴛᴇꜱᴛ αᴘʀᴏ}
          `{!FinitaryAbsAction (Q * MO A) T αᴛᴇꜱᴛ αᴘʀᴏ}.

  (* ** The co_inductive_acc_set characterisation on toFW is equivalent to the inductive must preorder *)
  Theorem equivalence_co_inductive_acc_set_and_must_i (p : P) (q : Q) :
    p ⊑ₘᵤₛₜᵢ q <-> ({[ (p, ∅) ]} : gset (P * MO A)) ᶜᵒ≼ₐₛ ({[ (q, ∅) ]}  : gset (Q * MO A)).
  Proof.
    split.
    - intros hpre. eapply equivalence_co_inductive_acc_set_and_acc_set.
      eapply alt_set_singleton_iff.
      eapply equivalence_fw_acc_set_and_must_i.
      destruct (lift_fw_ctx_pre p q) as (Hyp1 & Hyp2).
      eapply Hyp1. exact hpre.
    - intros hpre. eapply equivalence_co_inductive_acc_set_and_acc_set in hpre. eapply alt_set_singleton_iff in hpre.
      eapply lift_fw_ctx_pre. eapply equivalence_fw_acc_set_and_must_i;eauto.
  Qed.

  (* ---- *)

  (* ** The co_inductive_acc_set characterisation on toFW is equivalent to the extensional must preorder *)
  Theorem equivalence_co_inductive_acc_set_and_must {bi : Bar.BarInduction} (p : P) (q : Q) :
    pre_extensional outcome p q <-> ({[ (p, ∅) ]} : gset (P * MO A)) ᶜᵒ≼ₐₛ ({[ (q, ∅) ]}  : gset (Q * MO A)).
  Proof.
    rewrite pre_extensional_eq. apply equivalence_co_inductive_acc_set_and_must_i.
  Qed.

  End Lⁿ.

End eq_contextual.