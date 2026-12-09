(* begin hide *)
(*
   Copyright (c) 2024 Nomadic Labs
   Copyright (c) 2024 Paul Laforgue <paul.laforgue@nomadic-labs.com>
   Copyright (c) 2024 Léo Stefanesco <leo.stefanesco@mpi-sws.org>
   Copyright (c) 2025 Gaëtan Lopez <glopez@irif.fr>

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

From stdpp Require Import base decidable gmap finite.
From Stdlib Require Import ssreflect.
From Stdlib.Program Require Import Equality.
From TestingTheory Require Import ActTau gLts Bisimulation Lts_OBA Lts_FW Lts_OBA_FB StateTransitionSystems Termination
    Must Bar Completeness Soundness Lift Subset_Act FiniteImageLTS WeakTransitions Convergence
    InteractionBetweenLts MultisetLTSConstruction ForwarderConstruction ParallelLTSConstruction ActTau
    Testing_Predicate DefinitionAS MustE Lts_Finite_Non_Blocking_Chain.


Section preorder.
  Context `{outcome : T -> Prop} `{outcome_dec : forall t, Decision (outcome t)} `{P : Type} `{Q : Type}
          `{H : !ExtAction A} {unique_nb : UniqueDual A}.

  Context `{!gLtsOba P gLtsEqP, !FiniteImagegLts P A} `{!gLtsOba Q gLtsEqQ, !FiniteImagegLts Q A}
          `{!gLtsOba T gLtsEqT, !CountablegLts T A, !Testing_Predicate outcome _}.

  Context `{!Prop_of_Inter P T A A dual} `{!Prop_of_Inter Q T A A dual}.

  Context `{CC : Countable PreAct} `{!FinitaryAbsAction P T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct) }
          `{!FinitaryAbsAction Q T (αᴛᴇꜱᴛ : A → FinA) (αᴘʀᴏ : FinA → PreAct) }.

  Context `{tc_spec : !test_convergence_spec (t_conv : list A → T)}
          `{ta_spec : !test_co_acceptance_set_spec (ta : gset PreAct → list A → T) (fun x => αᴘʀᴏ (αᴛᴇꜱᴛ x))}.

  (** ** Main theorem *)

  Section FWⁿ.

  Context `{!gLtsObaFW P A} `{!gLtsObaFW Q A} `{!gLtsObaFB T A}.

  (** *** Characterisation on FW for the inductive must preorder *)

  Theorem equivalence_fw_acc_set_and_must_i (p : P) (q : Q) :
    p ⊑ₘᵤₛₜᵢ q <-> p ≼ₐₛ q.
  Proof.
    split.
    - intros hpre. now eapply completeness_fw in hpre.
    - now intros hpre%soundness_fw.
  Qed.

  (** ---- *)

  (** *** Characterisation on FW for the extensional must preorder *)

  Theorem equivalence_fw_bhv_acc_ctx {bi : BarInduction} (p : P) (q : Q) :
    pre_extensional outcome p q <-> p ≼ₐₛ q.
  Proof.
    rewrite pre_extensional_eq. eapply equivalence_fw_acc_set_and_must_i.
  Qed.

  End FWⁿ.

  (** ---- *)

  Section Lⁿ.


  Context `{!gLtsObaFB P A, !FiniteNonBlockingChain_LtsOba P}
          `{!gLtsObaFB Q A, !FiniteNonBlockingChain_LtsOba Q}
          `{!gLtsObaFB T A, !FiniteNonBlockingChain_LtsOba T}.

  Context `{!Prop_of_Inter P (MO A) A A fw_inter} `{!Prop_of_Inter (P * MO A) T A A dual}
          `{!Prop_of_Inter Q (MO A) A A fw_inter} `{!Prop_of_Inter (Q * MO A) T A A dual}.

  (* The label abstraction is assumed on [toFW(L)] itself. It can be obtained
     from the one on [L] through [FinitaryPreActActionForFW]. *)
  Context `{!FinitaryAbsAction (P * MO A) T αᴛᴇꜱᴛ αᴘʀᴏ}
          `{!FinitaryAbsAction (Q * MO A) T αᴛᴇꜱᴛ αᴘʀᴏ}.

  (** *** Characterisation on toFW(Lⁿ) for the inductive must preorder *)

  Theorem equivalence_acc_set_and_must_i (p : P) (q : Q) :
    p ⊑ₘᵤₛₜᵢ q <-> (p, ∅) ≼ₐₛ (q, ∅).
  Proof.
    split.
    - intros hpre. now eapply lift_fw_ctx_pre, completeness_fw in hpre.
    - intros hpre%soundness_fw.
      now eapply lift_fw_ctx_pre.
  Qed.

  (** ---- *)

  (** *** Characterisation on toFW(Lⁿ) for the extensional must preorder *)
  Theorem equivalence_bhv_acc_ctx {bi : BarInduction} (p : P) (q : Q) :
    pre_extensional outcome p q <-> (p, ∅) ≼ₐₛ (q, ∅).
  Proof.
    rewrite pre_extensional_eq. apply equivalence_acc_set_and_must_i.
  Qed.

  End Lⁿ.

End preorder.
