/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Weihrauch.Admissibility
public import PaperLib.Computability.Weihrauch.Problem.Basic
public import PaperLib.Computability.Weihrauch.Problem.Defs

/-!
# Realizer and Factorization Characterizations of Weihrauch Reducibility

This module establishes the realizer-transformer and represented-space factorization
characterizations of continuous Weihrauch reducibility (`Weihrauch.Problem.WeihrauchLe`) and strong
continuous Weihrauch reducibility (`Weihrauch.Problem.StrongWeihrauchLe`), proves compatibility with
continuous representation translations (`Weihrauch.Representation.Translates`) and downward transfer
of continuous realizability (`Weihrauch.Problem.IsContinuouslyRealizable`), and deduces strict
Weihrauch and strong Weihrauch separations below the Limited Principle of Omniscience
(`Weihrauch.Problem.lpo`). All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `Weihrauch.Problem.IsRealizer`, `Weihrauch.Problem.IsContinuousRealizer`,
  `Weihrauch.Problem.IsContinuouslyRealizable`: realizers, continuous realizers, and continuous
  realizability of bundled computational problems.

## Main results

- `Weihrauch.Problem.isContinuouslyRealizable_id`,
  `Weihrauch.Problem.isContinuouslyRealizable_idBaire`,
  `Weihrauch.Problem.isContinuouslyRealizable_idBool`,
  `Weihrauch.Problem.isContinuouslyRealizable_zeroHeadTest`: continuous realizability of
  identities and the zero-head test.
- `Weihrauch.Problem.weihrauchLe_iff_forall_isRealizer`,
  `Weihrauch.Problem.strongWeihrauchLe_iff_forall_isRealizer`: realizer-transformer
  characterizations of `WeihrauchLe` and `StrongWeihrauchLe`.
- `Weihrauch.Problem.weihrauchLe_iff_exists_factorization`,
  `Weihrauch.Problem.strongWeihrauchLe_iff_exists_factorization`: represented-space factorization
  characterizations of `WeihrauchLe` and `StrongWeihrauchLe` via `Multifunction.Solves`.
- `Weihrauch.Problem.strongWeihrauchLe_of_translates`,
  `Weihrauch.Problem.weihrauchLe_of_translates`,
  `Weihrauch.Problem.strongWeihrauchEquiv_of_equiv`,
  `Weihrauch.Problem.WeihrauchLe.isContinuouslyRealizable`,
  `Weihrauch.Problem.StrongWeihrauchLe.isContinuouslyRealizable`,
  `Weihrauch.Problem.WeihrauchEquiv.isContinuouslyRealizable_iff`: representation-translation
  monotonicity and downward transfer of continuous realizability.
- `Weihrauch.Problem.not_isContinuouslyRealizable_lpo`,
  `Weihrauch.Problem.idBaire_weihrauchLt_lpo`,
  `Weihrauch.Problem.idBool_strongWeihrauchLt_lpo`,
  `Weihrauch.Problem.zeroHeadTest_strongWeihrauchLt_lpo`,
  `Weihrauch.Problem.zeroHeadTest_mk_lt_lpo_mk`,
  `Weihrauch.Problem.zeroHeadTest_strongMk_lt_lpo_strongMk`: non-realizability of `lpo` and strict
  degree separations below `lpo`.

## References

* K. Weihrauch, *Computable Analysis. An Introduction*, Texts in Theoretical Computer Science,
  Springer, Berlin, 2000, ISBN 3-540-66817-9, Zbl 0956.68056.
* V. Brattka and G. Gherardi, *Weihrauch degrees, omniscience principles and weak computability*,
  J. Symbolic Logic 76 (2011), 143–176, doi:10.2178/jsl/1294170993, arXiv:0905.4679.
* V. Brattka and A. Pauly, *On the algebraic structure of Weihrauch degrees*, Log. Methods Comput.
  Sci. 14(4:4) (2018), doi:10.23638/lmcs-14(4:4)2018, arXiv:1604.08348.
* V. Brattka, G. Gherardi, and A. Pauly, *Weihrauch Complexity in Computable Analysis*, in
  *Handbook of Computability and Complexity in Analysis*, Springer, Cham, 2021, 367–417,
  doi:10.1007/978-3-030-59234-9_11.

## Tags

Weihrauch reducibility, strong Weihrauch reducibility, realizer, factorization, LPO
-/

public section

namespace Weihrauch.Problem

section Realizers

variable {X Y : Type*}

/-- The realizer domain `P.realizerDom` of a bundled problem `P` coincides with
`P.toMultifunction.realizerDom P.ρX`. -/
theorem realizerDom_eq_multifunction_realizerDom (P : Problem X Y) :
    P.realizerDom = P.toMultifunction.realizerDom P.ρX := by ext u; simp

/-- Predicate stating that `F : (ℕ → ℕ) → (ℕ → ℕ)` realizes a bundled problem `P` with respect to
`(P.ρX, P.ρY)`. -/
@[expose] def IsRealizer (P : Problem X Y) (F : (ℕ → ℕ) → (ℕ → ℕ)) : Prop :=
  P.toMultifunction.IsRealizer P.ρX P.ρY F

/-- Definitional unfolding of `P.IsRealizer F`. -/
lemma isRealizer_def (P : Problem X Y) (F : (ℕ → ℕ) → (ℕ → ℕ)) :
    P.IsRealizer F = P.toMultifunction.IsRealizer P.ρX P.ρY F := rfl

/-- Characterization of `P.IsRealizer F` via the underlying multi-function of `P`. -/
@[simp, grind =] theorem isRealizer_iff (P : Problem X Y) (F : (ℕ → ℕ) → (ℕ → ℕ)) :
    P.IsRealizer F ↔ P.toMultifunction.IsRealizer P.ρX P.ρY F := Iff.rfl

/-- Predicate stating that `F : (ℕ → ℕ) → (ℕ → ℕ)` is a continuous realizer of a bundled problem
`P` with respect to `(P.ρX, P.ρY)`. -/
@[expose] def IsContinuousRealizer (P : Problem X Y) (F : (ℕ → ℕ) → (ℕ → ℕ)) : Prop :=
  P.toMultifunction.IsContinuousRealizer P.ρX P.ρY F

/-- Definitional unfolding of `P.IsContinuousRealizer F`. -/
lemma isContinuousRealizer_def (P : Problem X Y) (F : (ℕ → ℕ) → (ℕ → ℕ)) :
    P.IsContinuousRealizer F = P.toMultifunction.IsContinuousRealizer P.ρX P.ρY F := rfl

/-- Characterization of `P.IsContinuousRealizer F` via the underlying multi-function of `P`. -/
@[simp, grind =] theorem isContinuousRealizer_iff (P : Problem X Y) (F : (ℕ → ℕ) → (ℕ → ℕ)) :
    P.IsContinuousRealizer F ↔ P.toMultifunction.IsContinuousRealizer P.ρX P.ρY F := Iff.rfl

/-- Predicate stating that a bundled problem `P` admits at least one continuous realizer. -/
@[expose] def IsContinuouslyRealizable (P : Problem X Y) : Prop :=
  P.toMultifunction.IsContinuouslyRealizable P.ρX P.ρY

/-- Definitional unfolding of `P.IsContinuouslyRealizable`. -/
lemma isContinuouslyRealizable_def (P : Problem X Y) :
    P.IsContinuouslyRealizable = P.toMultifunction.IsContinuouslyRealizable P.ρX P.ρY := rfl

/-- Characterization of `P.IsContinuouslyRealizable` via the underlying multi-function of `P`. -/
@[simp, grind =] theorem isContinuouslyRealizable_iff (P : Problem X Y) :
    P.IsContinuouslyRealizable ↔ P.toMultifunction.IsContinuouslyRealizable P.ρX P.ρY := Iff.rfl

/-- The identity bundled problem `Problem.id ρX` is continuously realizable for every
representation `ρX`. -/
theorem isContinuouslyRealizable_id (ρX : Representation X) :
    (Problem.id ρX).IsContinuouslyRealizable := by
  rw [isContinuouslyRealizable_iff, id_toMultifunction, id_ρX, id_ρY]
  exact Multifunction.isContinuouslyRealizable_id ρX

/-- The Baire-space identity problem `idBaire` is continuously realizable. -/
theorem isContinuouslyRealizable_idBaire : idBaire.IsContinuouslyRealizable := by
  rw [idBaire_def]; exact isContinuouslyRealizable_id Representation.idBaire

/-- The Boolean identity problem `idBool` is continuously realizable. -/
theorem isContinuouslyRealizable_idBool : idBool.IsContinuouslyRealizable := by
  rw [idBool_def]; exact isContinuouslyRealizable_id Representation.boolRep

/-- The continuous zero-head test problem `zeroHeadTest` is continuously realizable. -/
theorem isContinuouslyRealizable_zeroHeadTest : zeroHeadTest.IsContinuouslyRealizable := by
  rw [isContinuouslyRealizable_iff, zeroHeadTest_toMultifunction, zeroHeadTest_ρX, zeroHeadTest_ρY]
  refine ⟨_root_.id, ⟨continuousOn_id, ?_⟩⟩
  refine (Multifunction.isRealizer_ofFun_iff _ _ _ _).mpr fun u x hu ↦ ?_
  rw [Representation.isName_idBaire_iff] at hu; rw [Representation.isName_boolRep_iff, hu]; rfl

end Realizers

section RealizerTransformers

variable {X Y Z W : Type*}

private lemma isRealizer_of_override (P : Problem Z W) {s₀ v₀ : ℕ → ℕ} {z₀ : Z}
    {w₀ : W} (hs₀ : P.ρX.IsName s₀ z₀) (hv₀ : P.ρY.IsName v₀ w₀) (hw₀ : w₀ ∈ P.toMultifunction z₀)
    {G : (ℕ → ℕ) → (ℕ → ℕ)} (hG₀ : G s₀ = v₀)
    (hG_ne : ∀ s, s ≠ s₀ → G s = P.toMultifunction.choiceRealizer P.ρX P.ρY s) :
    P.IsRealizer G := by
  rw [isRealizer_iff, Multifunction.isRealizer_iff]; intro s z hs hz
  by_cases h_eq : s = s₀
  · subst h_eq; have hz_eq : z = z₀ := hs.unique hs₀; subst hz_eq
    exact ⟨w₀, hw₀, hG₀.symm ▸ hv₀⟩
  · rcases (P.toMultifunction.isRealizer_iff P.ρX P.ρY _).mp
      (P.toMultifunction.isRealizer_choiceRealizer P.ρX P.ρY) s z hs hz with ⟨w, hw_m, hw_n⟩
    exact ⟨w, hw_m, (hG_ne s h_eq).symm ▸ hw_n⟩

private noncomputable def overrideChoiceRealizer (P : Problem Z W) (s₀ v₀ : ℕ → ℕ) :
    (ℕ → ℕ) → (ℕ → ℕ) := by
  classical
  exact fun s ↦ if s = s₀ then v₀ else P.toMultifunction.choiceRealizer P.ρX P.ρY s

private lemma overrideChoiceRealizer_self (P : Problem Z W) (s₀ v₀ : ℕ → ℕ) :
    overrideChoiceRealizer P s₀ v₀ s₀ = v₀ := by
  classical
  simp [overrideChoiceRealizer]

private lemma isRealizer_overrideChoiceRealizer (P : Problem Z W) {s₀ v₀ : ℕ → ℕ} {z₀ : Z}
    {w₀ : W} (hs₀ : P.ρX.IsName s₀ z₀) (hv₀ : P.ρY.IsName v₀ w₀) (hw₀ : w₀ ∈ P.toMultifunction z₀) :
    P.IsRealizer (overrideChoiceRealizer P s₀ v₀) := by
  classical
  exact isRealizer_of_override P hs₀ hv₀ hw₀ (overrideChoiceRealizer_self P s₀ v₀)
    (fun s hs ↦ by simp [overrideChoiceRealizer, hs])

/-- Any witness pair `(K, H)` for `Q.WeihrauchLe P` transforms every realizer `G` of `P` into the
realizer `u ↦ H (interleaveSeq u (G (K u)))` of `Q`. -/
theorem isRealizer_of_weihrauchLe_witness {Q : Problem X Y} {P : Problem Z W}
    {K H : (ℕ → ℕ) → (ℕ → ℕ)} (hK_dom : ∀ u ∈ Q.realizerDom, K u ∈ P.realizerDom)
    (hH_spec : ∀ u x z v w, Q.ρX.IsName u x → x ∈ Q.dom → P.ρX.IsName (K u) z →
      P.ρY.IsName v w → w ∈ P.toMultifunction z →
      ∃ y ∈ Q.toMultifunction x, Q.ρY.IsName (H (interleaveSeq u v)) y)
    {G : (ℕ → ℕ) → (ℕ → ℕ)} (hG : P.IsRealizer G) :
    Q.IsRealizer (fun u ↦ H (interleaveSeq u (G (K u)))) := by
  rw [isRealizer_iff, Multifunction.isRealizer_iff] at hG ⊢; intro u x hu hx
  have hu_dom : u ∈ Q.realizerDom := (Q.mem_realizerDom_iff).mpr ⟨x, hu, (Q.dom_eq).symm ▸ hx⟩
  rcases (P.mem_realizerDom_iff).mp (hK_dom u hu_dom) with ⟨z, hKu_z, hz⟩
  rcases hG (K u) z hKu_z ((P.dom_eq) ▸ hz) with ⟨w, hw_mem, hw_name⟩
  exact hH_spec u x z (G (K u)) w hu ((Q.dom_eq).symm ▸ hx) hKu_z hw_name hw_mem

/-- Realizer-transformer characterization of continuous Weihrauch reducibility `Q.WeihrauchLe P`. -/
theorem weihrauchLe_iff_forall_isRealizer (Q : Problem X Y) (P : Problem Z W) :
    Q.WeihrauchLe P ↔ ∃ K H : (ℕ → ℕ) → (ℕ → ℕ),
      ContinuousOn K Q.realizerDom ∧
      (∀ u ∈ Q.realizerDom, K u ∈ P.realizerDom) ∧
      ContinuousOn H (Q.postDom P K) ∧
      ∀ G, P.IsRealizer G → Q.IsRealizer (fun u ↦ H (interleaveSeq u (G (K u)))) := by
  rw [weihrauchLe_iff]
  refine ⟨fun ⟨K, H, hK_cont, hK_dom, hH_cont, hH_spec⟩ ↦
      ⟨K, H, hK_cont, hK_dom, hH_cont,
        fun _ hG ↦ isRealizer_of_weihrauchLe_witness hK_dom hH_spec hG⟩,
    fun ⟨K, H, hK_cont, hK_dom, hH_cont, h_tr⟩ ↦
      ⟨K, H, hK_cont, hK_dom, hH_cont, fun u₀ x₀ z₀ v₀ w₀ hu₀ hx₀ hKu₀ hv₀ hw₀ ↦ ?_⟩⟩
  have hG : P.IsRealizer (overrideChoiceRealizer P (K u₀) v₀) :=
    isRealizer_overrideChoiceRealizer P hKu₀ hv₀ hw₀
  have hQ_G :=
    (Q.toMultifunction.isRealizer_iff Q.ρX Q.ρY _).mp ((Q.isRealizer_iff _).mp (h_tr _ hG))
  simpa only [overrideChoiceRealizer_self] using hQ_G u₀ x₀ hu₀ ((Q.dom_eq) ▸ hx₀)

/-- Any witness pair `(K, H)` for `Q.StrongWeihrauchLe P` transforms every realizer `G` of `P` into
the realizer `u ↦ H (G (K u))` of `Q`. -/
theorem isRealizer_of_strongWeihrauchLe_witness {Q : Problem X Y} {P : Problem Z W}
    {K H : (ℕ → ℕ) → (ℕ → ℕ)} (hK_dom : ∀ u ∈ Q.realizerDom, K u ∈ P.realizerDom)
    (hH_spec : ∀ u x z v w, Q.ρX.IsName u x → x ∈ Q.dom → P.ρX.IsName (K u) z →
      P.ρY.IsName v w → w ∈ P.toMultifunction z →
      ∃ y ∈ Q.toMultifunction x, Q.ρY.IsName (H v) y)
    {G : (ℕ → ℕ) → (ℕ → ℕ)} (hG : P.IsRealizer G) :
    Q.IsRealizer (fun u ↦ H (G (K u))) := by
  rw [isRealizer_iff, Multifunction.isRealizer_iff] at hG ⊢; intro u x hu hx
  have hu_dom : u ∈ Q.realizerDom := (Q.mem_realizerDom_iff).mpr ⟨x, hu, (Q.dom_eq).symm ▸ hx⟩
  rcases (P.mem_realizerDom_iff).mp (hK_dom u hu_dom) with ⟨z, hKu_z, hz⟩
  rcases hG (K u) z hKu_z ((P.dom_eq) ▸ hz) with ⟨w, hw_mem, hw_name⟩
  exact hH_spec u x z (G (K u)) w hu ((Q.dom_eq).symm ▸ hx) hKu_z hw_name hw_mem

/-- Realizer-transformer characterization of strong continuous Weihrauch reducibility
`Q.StrongWeihrauchLe P`. -/
theorem strongWeihrauchLe_iff_forall_isRealizer (Q : Problem X Y) (P : Problem Z W) :
    Q.StrongWeihrauchLe P ↔ ∃ K H : (ℕ → ℕ) → (ℕ → ℕ),
      ContinuousOn K Q.realizerDom ∧
      (∀ u ∈ Q.realizerDom, K u ∈ P.realizerDom) ∧
      ContinuousOn H (Q.strongPostDom P K) ∧
      ∀ G, P.IsRealizer G → Q.IsRealizer (fun u ↦ H (G (K u))) := by
  rw [strongWeihrauchLe_iff]
  refine ⟨fun ⟨K, H, hK_cont, hK_dom, hH_cont, hH_spec⟩ ↦
      ⟨K, H, hK_cont, hK_dom, hH_cont,
        fun _ hG ↦ isRealizer_of_strongWeihrauchLe_witness hK_dom hH_spec hG⟩,
    fun ⟨K, H, hK_cont, hK_dom, hH_cont, h_tr⟩ ↦
      ⟨K, H, hK_cont, hK_dom, hH_cont, fun u₀ x₀ z₀ v₀ w₀ hu₀ hx₀ hKu₀ hv₀ hw₀ ↦ ?_⟩⟩
  have hG : P.IsRealizer (overrideChoiceRealizer P (K u₀) v₀) :=
    isRealizer_overrideChoiceRealizer P hKu₀ hv₀ hw₀
  have hQ_G :=
    (Q.toMultifunction.isRealizer_iff Q.ρX Q.ρY _).mp ((Q.isRealizer_iff _).mp (h_tr _ hG))
  simpa only [overrideChoiceRealizer_self] using hQ_G u₀ x₀ hu₀ ((Q.dom_eq) ▸ hx₀)

end RealizerTransformers

section Factorizations

variable {X Y Z W : Type*}

private lemma realizerDom_subset_of_comp_solves {Q : Problem X Y} {U : Type*}
    {k : Multifunction X U} {h' : Multifunction U Y}
    (h_solves : (h'.comp k).Solves Q.toMultifunction) :
    ∀ u ∈ Q.realizerDom, u ∈ k.realizerDom Q.ρX := fun u hu ↦ by
  rcases (Q.mem_realizerDom_iff).mp hu with ⟨x, hu_x, hx⟩
  have hx_comp := (Multifunction.solves_iff _ _).mp h_solves |>.1 ((Q.dom_eq) ▸ hx)
  exact (k.mem_realizerDom_iff Q.ρX).mpr
    ⟨x, hu_x, ((Multifunction.mem_comp_dom_iff h' k).mp hx_comp).1⟩

private lemma weihrauchLe_exists_factorization {Q : Problem X Y} {P : Problem Z W}
    (hQP : Q.WeihrauchLe P) :
    ∃ (V : Type) (ρV : Representation V) (k : Multifunction X (V × Z))
      (h : Multifunction (V × W) Y),
      k.IsContinuouslyRealizable Q.ρX (ρV.prod P.ρX) ∧
      h.IsContinuouslyRealizable (ρV.prod P.ρY) Q.ρY ∧
      ((h.comp ((Multifunction.id V).prod P.toMultifunction)).comp k).Solves Q.toMultifunction := by
  rcases (weihrauchLe_iff Q P).mp hQP with ⟨K, H, hK_cont, hK_dom, hH_cont, hH_spec⟩
  let k : Multifunction X ((ℕ → ℕ) × Z) :=
    ⟨fun x ↦ {p | x ∈ Q.dom ∧ Q.ρX.IsName p.1 x ∧ P.ρX.IsName (K p.1) p.2}⟩
  let h : Multifunction ((ℕ → ℕ) × W) Y :=
    ⟨fun q ↦ {y | q.1 ∈ Q.realizerDom ∧
      (∃ z, P.ρX.IsName (K q.1) z ∧ q.2 ∈ P.toMultifunction z) ∧
      ∃ v, P.ρY.IsName v q.2 ∧ Q.ρY.IsName (H (interleaveSeq q.1 v)) y}⟩
  refine ⟨ℕ → ℕ, Representation.idBaire, k, h, ?_, ?_, ?_⟩
  · -- Step 1: `u ↦ interleaveSeq u (K u)` continuously realizes `k`.
    refine ⟨fun u ↦ interleaveSeq u (K u), ?_, ?_⟩
    · refine continuousOn_interleaveSeq continuousOn_id (hK_cont.mono fun u hu ↦ ?_)
      rcases (k.mem_realizerDom_iff Q.ρX).mp hu with ⟨x, hu_x, p, hp⟩
      exact (Q.mem_realizerDom_iff).mpr ⟨x, hu_x, hp.1⟩
    · refine (k.isRealizer_iff Q.ρX (Representation.idBaire.prod P.ρX) _).mpr fun u x hu hx ↦ ?_
      rcases hx with ⟨_, hx_dom, -, -⟩
      have hu_dom : u ∈ Q.realizerDom := (Q.mem_realizerDom_iff).mpr ⟨x, hu, hx_dom⟩
      rcases (P.mem_realizerDom_iff).mp (hK_dom u hu_dom) with ⟨z, hKu_z, -⟩
      refine ⟨(u, z), ⟨hx_dom, hu, hKu_z⟩, ?_⟩
      rw [Representation.isName_prod_iff, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq,
        Representation.isName_idBaire_iff]
      exact ⟨rfl, hKu_z⟩
  · -- Step 2: `H` continuously realizes `h`.
    refine ⟨H, hH_cont.mono fun s hs ↦ ?_, ?_⟩
    · rcases (h.mem_realizerDom_iff (Representation.idBaire.prod P.ρY)).mp hs with
        ⟨q, hs_q, hq⟩
      rcases (Representation.isName_prod_iff _ _).mp hs_q with ⟨hs_even, hs_odd⟩
      rw [Representation.isName_idBaire_iff] at hs_even
      rcases hq with ⟨_, hq_dom, ⟨z, hz_name, hw_mem⟩, -⟩
      rw [← hs_even] at hq_dom hz_name
      exact (Q.mem_postDom_iff P K).mpr ⟨hq_dom, z, q.2, hz_name, hs_odd, hw_mem⟩
    · refine (h.isRealizer_iff (Representation.idBaire.prod P.ρY) Q.ρY H).mpr fun s q hs hq ↦ ?_
      rcases (Representation.isName_prod_iff _ _).mp hs with ⟨hs_even, hs_odd⟩
      rw [Representation.isName_idBaire_iff] at hs_even
      rcases hq with ⟨_, hq_dom, ⟨z, hz_name, hw_mem⟩, -⟩
      rcases (Q.mem_realizerDom_iff).mp hq_dom with ⟨x, hq_x, hx_dom⟩
      have h_inter : H s = H (interleaveSeq q.1 (oddSubseq s)) := by
        rw [← hs_even, interleaveSeq_evenSubseq_oddSubseq]
      rcases hH_spec q.1 x z (oddSubseq s) q.2 hq_x hx_dom hz_name hs_odd hw_mem with
        ⟨y, -, hy_name⟩
      exact ⟨y, ⟨hq_dom, ⟨z, hz_name, hw_mem⟩, oddSubseq s, hs_odd, hy_name⟩,
        h_inter.symm ▸ hy_name⟩
  · -- Step 3: `(h ∘ (id × P)) ∘ k` solves `Q`.
    let g := (Multifunction.id (ℕ → ℕ)).prod P.toMultifunction
    have hk_sub : ∀ x ∈ Q.toMultifunction.dom, k x ⊆ (h.comp g).dom := by
      rintro x - ⟨u, z⟩ ⟨hx_dom, hp_x, hp_z⟩
      have hp1_dom : u ∈ Q.realizerDom := (Q.mem_realizerDom_iff).mpr ⟨x, hp_x, hx_dom⟩
      rcases (P.mem_realizerDom_iff).mp (hK_dom u hp1_dom) with ⟨z', hz'_n, hz'_d⟩
      have hz_eq : z' = z := hz'_n.unique hp_z; subst hz_eq
      refine (Multifunction.mem_comp_dom_iff h g).mpr ⟨?_, ?_⟩
      · rw [Multifunction.prod_dom, Set.mem_prod, Multifunction.id_dom]
        exact ⟨trivial, (P.dom_eq) ▸ hz'_d⟩
      · rintro ⟨u', w⟩ hq
        rcases (Multifunction.mem_prod_iff _ _).mp hq with ⟨hq1, hq2⟩
        rw [Multifunction.id_apply, Set.mem_singleton_iff] at hq1; subst hq1
        rcases P.ρY.exists_isName w with ⟨v, hv⟩
        rcases hH_spec u' x z' v w hp_x hx_dom hp_z hv hq2 with ⟨y, -, hy_name⟩
        exact ⟨y, hp1_dom, ⟨z', hp_z, hq2⟩, v, hv, hy_name⟩
    refine (Multifunction.solves_iff _ _).mpr ⟨fun x hx ↦ ?_, ?_⟩
    · refine (Multifunction.mem_comp_dom_iff (h.comp g) k).mpr ⟨?_, hk_sub x hx⟩
      rcases Q.ρX.exists_isName x with ⟨u, hu⟩
      have hu_dom : u ∈ Q.realizerDom :=
        (Q.mem_realizerDom_iff).mpr ⟨x, hu, (Q.dom_eq).symm ▸ hx⟩
      rcases (P.mem_realizerDom_iff).mp (hK_dom u hu_dom) with ⟨z, hz_n, -⟩
      exact ⟨(u, z), (Q.dom_eq).symm ▸ hx, hu, hz_n⟩
    · rintro x - y hy
      rcases (Multifunction.mem_comp_iff (h.comp g) k).mp hy with ⟨-, ⟨u, z⟩, hp, hy_hg⟩
      rcases hp with ⟨hx_dom, hp_x, hp_z⟩
      rcases (Multifunction.mem_comp_iff h g).mp hy_hg with ⟨-, ⟨u', w⟩, hq_g, hy_h⟩
      rcases (Multifunction.mem_prod_iff _ _).mp hq_g with ⟨hq1, hq2⟩
      rw [Multifunction.id_apply, Set.mem_singleton_iff] at hq1; subst hq1
      rcases hy_h with ⟨-, -, v, hv_q2, hy_H⟩
      rcases hH_spec u' x z v w hp_x hx_dom hp_z hv_q2 hq2 with ⟨y', hy'_mem, hy'_H⟩
      exact (hy_H.unique hy'_H) ▸ hy'_mem

private lemma weihrauchLe_of_factorization {Q : Problem X Y} {P : Problem Z W}
    (h_fac : ∃ (V : Type) (ρV : Representation V) (k : Multifunction X (V × Z))
      (h : Multifunction (V × W) Y),
      k.IsContinuouslyRealizable Q.ρX (ρV.prod P.ρX) ∧
      h.IsContinuouslyRealizable (ρV.prod P.ρY) Q.ρY ∧
      ((h.comp ((Multifunction.id V).prod P.toMultifunction)).comp k).Solves Q.toMultifunction) :
    Q.WeihrauchLe P := by
  rcases h_fac with ⟨V, ρV, k, h, ⟨Fk, hFk⟩, ⟨Fh, hFh⟩, h_solves⟩
  rcases (Multifunction.isContinuousRealizer_iff _ _ _ _).mp hFk with ⟨hFk_cont, hFk_real⟩
  rcases (Multifunction.isContinuousRealizer_iff _ _ _ _).mp hFh with ⟨hFh_cont, hFh_real⟩
  rcases (Multifunction.solves_iff _ _).mp h_solves with ⟨h_dom_sub, h_val_sub⟩
  let g := (Multifunction.id V).prod P.toMultifunction
  let K : (ℕ → ℕ) → (ℕ → ℕ) := fun u ↦ oddSubseq (Fk u)
  let φ : (ℕ → ℕ) → (ℕ → ℕ) :=
    fun s ↦ interleaveSeq (evenSubseq (Fk (evenSubseq s))) (oddSubseq s)
  let H : (ℕ → ℕ) → (ℕ → ℕ) := fun s ↦ Fh (φ s)
  have hQ_to_k : ∀ u ∈ Q.realizerDom, u ∈ k.realizerDom Q.ρX :=
    realizerDom_subset_of_comp_solves h_solves
  refine (weihrauchLe_iff Q P).mpr ⟨K, H, ?_, ?_, ?_, ?_⟩
  · -- Step 1: `K` is continuous on `Q.realizerDom`.
    exact continuous_oddSubseq.comp_continuousOn (hFk_cont.mono hQ_to_k)
  · -- Step 2: `K` maps `Q.realizerDom` into `P.realizerDom`.
    intro u hu
    rcases (Q.mem_realizerDom_iff).mp hu with ⟨x, hu_x, hx⟩
    have hx_comp := h_dom_sub ((Q.dom_eq) ▸ hx)
    rcases (Multifunction.mem_comp_dom_iff (h.comp g) k).mp hx_comp with ⟨hx_k, hk_sub⟩
    rcases (k.isRealizer_iff _ _ _).mp hFk_real u x hu_x hx_k with ⟨p, hp_k, hp_name⟩
    rcases (ρV.isName_prod_iff P.ρX).mp hp_name with ⟨-, hp2_name⟩
    have hp_hg := hk_sub hp_k
    rcases (Multifunction.mem_comp_dom_iff h g).mp hp_hg with ⟨hp_g, -⟩
    rw [Multifunction.prod_dom, Set.mem_prod] at hp_g
    exact (P.mem_realizerDom_iff).mpr ⟨p.2, hp2_name, (P.dom_eq).symm ▸ hp_g.2⟩
  · -- Step 3: `H` is continuous on `Q.postDom P K`.
    have hφ_cont : ContinuousOn φ (Q.postDom P K) := by
      refine continuousOn_interleaveSeq (continuous_evenSubseq.comp_continuousOn ?_)
        continuous_oddSubseq.continuousOn
      exact hFk_cont.comp continuous_evenSubseq.continuousOn fun s hs ↦
        hQ_to_k (evenSubseq s) ((Q.mem_postDom_iff P K).mp hs).1
    refine hFh_cont.comp hφ_cont fun s hs ↦ ?_
    rcases (Q.mem_postDom_iff P K).mp hs with ⟨hs_even, z, w, hz_n, hw_n, hw_mem⟩
    rcases (Q.mem_realizerDom_iff).mp hs_even with ⟨x, hs_x, hx⟩
    have hx_comp := h_dom_sub ((Q.dom_eq) ▸ hx)
    rcases (Multifunction.mem_comp_dom_iff (h.comp g) k).mp hx_comp with ⟨hx_k, hk_sub⟩
    rcases (k.isRealizer_iff _ _ _).mp hFk_real (evenSubseq s) x hs_x hx_k with ⟨p, hp_k, hp_n⟩
    rcases (ρV.isName_prod_iff P.ρX).mp hp_n with ⟨hp1_n, hp2_n⟩
    have hp2_eq : p.2 = z := hp2_n.unique hz_n
    rcases (Multifunction.mem_comp_dom_iff h g).mp (hk_sub hp_k) with ⟨-, hg_sub⟩
    have hpw_g : (p.1, w) ∈ g p :=
      (Multifunction.mem_prod_iff _ _).mpr ⟨by simp, hp2_eq ▸ hw_mem⟩
    refine (h.mem_realizerDom_iff (ρV.prod P.ρY)).mpr ⟨(p.1, w), ?_, hg_sub hpw_g⟩
    rw [ρV.isName_prod_iff P.ρY]
    simpa only [φ, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq] using And.intro hp1_n hw_n
  · -- Step 4: Pointwise post-processor specification for `H`.
    intro u x z v w hu hx hz hv hw
    have hx_m : x ∈ Q.toMultifunction.dom := (Q.dom_eq) ▸ hx
    rcases (Multifunction.mem_comp_dom_iff (h.comp g) k).mp (h_dom_sub hx_m) with ⟨hx_k, hk_sub⟩
    rcases (k.isRealizer_iff _ _ _).mp hFk_real u x hu hx_k with ⟨p, hp_k, hp_n⟩
    rcases (ρV.isName_prod_iff P.ρX).mp hp_n with ⟨hp1_n, hp2_n⟩
    have hp2_eq : p.2 = z := hp2_n.unique hz
    rcases (Multifunction.mem_comp_dom_iff h g).mp (hk_sub hp_k) with ⟨-, hg_sub⟩
    have hpw_g : (p.1, w) ∈ g p :=
      (Multifunction.mem_prod_iff _ _).mpr ⟨by simp, hp2_eq ▸ hw⟩
    have hφ_n : (ρV.prod P.ρY).IsName (φ (interleaveSeq u v)) (p.1, w) := by
      rw [ρV.isName_prod_iff P.ρY]
      simpa only [φ, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq] using And.intro hp1_n hv
    rcases (h.isRealizer_iff _ _ _).mp hFh_real (φ (interleaveSeq u v)) (p.1, w) hφ_n
        (hg_sub hpw_g) with ⟨y, hy_h, hy_n⟩
    have hy_comp : y ∈ ((h.comp g).comp k) x :=
      (Multifunction.mem_comp_iff (h.comp g) k).mpr
        ⟨hk_sub, p, hp_k, (Multifunction.mem_comp_iff h g).mpr ⟨hg_sub, (p.1, w), hpw_g, hy_h⟩⟩
    exact ⟨y, h_val_sub x hx_m hy_comp, hy_n⟩

/-- Represented-space factorization characterization of continuous Weihrauch reducibility
`Q.WeihrauchLe P`. -/
theorem weihrauchLe_iff_exists_factorization (Q : Problem X Y) (P : Problem Z W) :
    Q.WeihrauchLe P ↔ ∃ (V : Type) (ρV : Representation V) (k : Multifunction X (V × Z))
      (h : Multifunction (V × W) Y),
      k.IsContinuouslyRealizable Q.ρX (ρV.prod P.ρX) ∧
      h.IsContinuouslyRealizable (ρV.prod P.ρY) Q.ρY ∧
      ((h.comp ((Multifunction.id V).prod P.toMultifunction)).comp k).Solves Q.toMultifunction :=
  ⟨weihrauchLe_exists_factorization, weihrauchLe_of_factorization⟩

private lemma strongWeihrauchLe_exists_factorization {Q : Problem X Y} {P : Problem Z W}
    (hQP : Q.StrongWeihrauchLe P) :
    ∃ (k : Multifunction X Z) (h : Multifunction W Y),
      k.IsContinuouslyRealizable Q.ρX P.ρX ∧
      h.IsContinuouslyRealizable P.ρY Q.ρY ∧
      ((h.comp P.toMultifunction).comp k).Solves Q.toMultifunction := by
  rcases (strongWeihrauchLe_iff Q P).mp hQP with ⟨K, H, hK_cont, hK_dom, hH_cont, hH_spec⟩
  let k : Multifunction X Z :=
    ⟨fun x ↦ {z | x ∈ Q.dom ∧ ∃ u, Q.ρX.IsName u x ∧ P.ρX.IsName (K u) z}⟩
  let h : Multifunction W Y :=
    ⟨fun w ↦ {y | (∃ u ∈ Q.realizerDom, ∃ z, P.ρX.IsName (K u) z ∧ w ∈ P.toMultifunction z) ∧
      ∃ v, P.ρY.IsName v w ∧ Q.ρY.IsName (H v) y}⟩
  refine ⟨k, h, ?_, ?_, ?_⟩
  · -- Step 1: `K` continuously realizes `k`.
    refine ⟨K, hK_cont.mono fun u hu ↦ ?_, ?_⟩
    · rcases (k.mem_realizerDom_iff Q.ρX).mp hu with ⟨x, hu_x, _, hx_dom, -⟩
      exact (Q.mem_realizerDom_iff).mpr ⟨x, hu_x, hx_dom⟩
    · refine (k.isRealizer_iff Q.ρX P.ρX K).mpr fun u x hu hx ↦ ?_
      rcases hx with ⟨_, hx_dom, -⟩
      have hu_dom : u ∈ Q.realizerDom := (Q.mem_realizerDom_iff).mpr ⟨x, hu, hx_dom⟩
      rcases (P.mem_realizerDom_iff).mp (hK_dom u hu_dom) with ⟨z, hKu_z, -⟩
      exact ⟨z, ⟨hx_dom, u, hu, hKu_z⟩, hKu_z⟩
  · -- Step 2: `H` continuously realizes `h`.
    refine ⟨H, hH_cont.mono fun v hv ↦ ?_, ?_⟩
    · rcases (h.mem_realizerDom_iff P.ρY).mp hv with ⟨w, hv_w, _, ⟨u, hu_dom, z, hz_n, hw_m⟩, -⟩
      exact (Q.mem_strongPostDom_iff P K).mpr ⟨u, hu_dom, z, w, hz_n, hv_w, hw_m⟩
    · refine (h.isRealizer_iff P.ρY Q.ρY H).mpr fun v w hv hw ↦ ?_
      rcases hw with ⟨_, ⟨u, hu_dom, z, hz_n, hw_m⟩, -⟩
      rcases (Q.mem_realizerDom_iff).mp hu_dom with ⟨x, hu_x, hx_dom⟩
      rcases hH_spec u x z v w hu_x hx_dom hz_n hv hw_m with ⟨y, -, hy_n⟩
      exact ⟨y, ⟨⟨u, hu_dom, z, hz_n, hw_m⟩, v, hv, hy_n⟩, hy_n⟩
  · -- Step 3: `(h ∘ P) ∘ k` solves `Q`.
    have hk_sub : ∀ x ∈ Q.toMultifunction.dom, k x ⊆ (h.comp P.toMultifunction).dom := by
      rintro x - z ⟨hx_dom, u, hu_x, hz_n⟩
      have hu_dom : u ∈ Q.realizerDom := (Q.mem_realizerDom_iff).mpr ⟨x, hu_x, hx_dom⟩
      rcases (P.mem_realizerDom_iff).mp (hK_dom u hu_dom) with ⟨z', hz'_n, hz'_d⟩
      have hz_eq : z' = z := hz'_n.unique hz_n; subst hz_eq
      refine (Multifunction.mem_comp_dom_iff h P.toMultifunction).mpr
        ⟨(P.dom_eq) ▸ hz'_d, fun w hw ↦ ?_⟩
      rcases P.ρY.exists_isName w with ⟨v, hv⟩
      rcases hH_spec u x z' v w hu_x hx_dom hz_n hv hw with ⟨y, -, hy_n⟩
      exact ⟨y, ⟨u, hu_dom, z', hz_n, hw⟩, v, hv, hy_n⟩
    refine (Multifunction.solves_iff _ _).mpr ⟨fun x hx ↦ ?_, ?_⟩
    · refine (Multifunction.mem_comp_dom_iff (h.comp P.toMultifunction) k).mpr
        ⟨?_, hk_sub x hx⟩
      rcases Q.ρX.exists_isName x with ⟨u, hu⟩
      have hu_dom : u ∈ Q.realizerDom :=
        (Q.mem_realizerDom_iff).mpr ⟨x, hu, (Q.dom_eq).symm ▸ hx⟩
      rcases (P.mem_realizerDom_iff).mp (hK_dom u hu_dom) with ⟨z, hz_n, -⟩
      exact ⟨z, (Q.dom_eq).symm ▸ hx, u, hu, hz_n⟩
    · rintro x - y hy
      rcases (Multifunction.mem_comp_iff (h.comp P.toMultifunction) k).mp hy with
        ⟨-, z, hz_k, hy_hP⟩
      rcases hz_k with ⟨hx_dom, u, hu_x, hz_n⟩
      rcases (Multifunction.mem_comp_iff h P.toMultifunction).mp hy_hP with ⟨-, w, hw_P, hy_h⟩
      rcases hy_h with ⟨-, v, hv_w, hy_H⟩
      rcases hH_spec u x z v w hu_x hx_dom hz_n hv_w hw_P with ⟨y', hy'_m, hy'_H⟩
      exact (hy_H.unique hy'_H) ▸ hy'_m

private lemma strongWeihrauchLe_of_factorization {Q : Problem X Y} {P : Problem Z W}
    (h_fac : ∃ (k : Multifunction X Z) (h : Multifunction W Y),
      k.IsContinuouslyRealizable Q.ρX P.ρX ∧
      h.IsContinuouslyRealizable P.ρY Q.ρY ∧
      ((h.comp P.toMultifunction).comp k).Solves Q.toMultifunction) :
    Q.StrongWeihrauchLe P := by
  rcases h_fac with ⟨k, h, ⟨Fk, hFk⟩, ⟨Fh, hFh⟩, h_solves⟩
  rcases (Multifunction.isContinuousRealizer_iff _ _ _ _).mp hFk with ⟨hFk_cont, hFk_real⟩
  rcases (Multifunction.isContinuousRealizer_iff _ _ _ _).mp hFh with ⟨hFh_cont, hFh_real⟩
  rcases (Multifunction.solves_iff _ _).mp h_solves with ⟨h_dom_sub, h_val_sub⟩
  have hQ_to_k : ∀ u ∈ Q.realizerDom, u ∈ k.realizerDom Q.ρX :=
    realizerDom_subset_of_comp_solves h_solves
  refine (strongWeihrauchLe_iff Q P).mpr ⟨Fk, Fh, hFk_cont.mono hQ_to_k, ?_, hFh_cont.mono ?_, ?_⟩
  · -- Step 1: `Fk` maps `Q.realizerDom` into `P.realizerDom`.
    intro u hu
    rcases (Q.mem_realizerDom_iff).mp hu with ⟨x, hu_x, hx⟩
    have hx_comp := h_dom_sub ((Q.dom_eq) ▸ hx)
    rcases (Multifunction.mem_comp_dom_iff (h.comp P.toMultifunction) k).mp hx_comp with
      ⟨hx_k, hk_sub⟩
    rcases (k.isRealizer_iff _ _ _).mp hFk_real u x hu_x hx_k with ⟨z, hz_k, hz_n⟩
    rcases (Multifunction.mem_comp_dom_iff h P.toMultifunction).mp (hk_sub hz_k) with ⟨hz_P, -⟩
    exact (P.mem_realizerDom_iff).mpr ⟨z, hz_n, (P.dom_eq).symm ▸ hz_P⟩
  · -- Step 2: `Q.strongPostDom P Fk ⊆ h.realizerDom P.ρY`.
    intro v hv
    rcases (Q.mem_strongPostDom_iff P Fk).mp hv with ⟨u, hu_dom, z, w, hz_n, hv_w, hw_P⟩
    rcases (Q.mem_realizerDom_iff).mp hu_dom with ⟨x, hu_x, hx⟩
    have hx_comp := h_dom_sub ((Q.dom_eq) ▸ hx)
    rcases (Multifunction.mem_comp_dom_iff (h.comp P.toMultifunction) k).mp hx_comp with
      ⟨hx_k, hk_sub⟩
    rcases (k.isRealizer_iff _ _ _).mp hFk_real u x hu_x hx_k with ⟨z', hz'_k, hz'_n⟩
    have hz_eq : z' = z := hz'_n.unique hz_n; subst hz_eq
    have hP_sub := ((Multifunction.mem_comp_dom_iff h P.toMultifunction).mp (hk_sub hz'_k)).2
    exact (h.mem_realizerDom_iff P.ρY).mpr ⟨w, hv_w, hP_sub hw_P⟩
  · -- Step 3: Pointwise post-processor specification for `Fh`.
    intro u x z v w hu hx hz hv hw
    have hx_m : x ∈ Q.toMultifunction.dom := (Q.dom_eq) ▸ hx
    rcases (Multifunction.mem_comp_dom_iff (h.comp P.toMultifunction) k).mp (h_dom_sub hx_m) with
      ⟨hx_k, hk_sub⟩
    rcases (k.isRealizer_iff _ _ _).mp hFk_real u x hu hx_k with ⟨z', hz'_k, hz'_n⟩
    have hz_eq : z' = z := hz'_n.unique hz; subst hz_eq
    have hP_sub := ((Multifunction.mem_comp_dom_iff h P.toMultifunction).mp (hk_sub hz'_k)).2
    rcases (h.isRealizer_iff _ _ _).mp hFh_real v w hv (hP_sub hw) with ⟨y, hy_h, hy_n⟩
    have hy_comp : y ∈ ((h.comp P.toMultifunction).comp k) x :=
      (Multifunction.mem_comp_iff (h.comp P.toMultifunction) k).mpr
        ⟨hk_sub, z', hz'_k,
          (Multifunction.mem_comp_iff h P.toMultifunction).mpr ⟨hP_sub, w, hw, hy_h⟩⟩
    exact ⟨y, h_val_sub x hx_m hy_comp, hy_n⟩

/-- Represented-space factorization characterization of strong continuous Weihrauch reducibility
`Q.StrongWeihrauchLe P`. -/
theorem strongWeihrauchLe_iff_exists_factorization (Q : Problem X Y) (P : Problem Z W) :
    Q.StrongWeihrauchLe P ↔ ∃ (k : Multifunction X Z) (h : Multifunction W Y),
      k.IsContinuouslyRealizable Q.ρX P.ρX ∧
      h.IsContinuouslyRealizable P.ρY Q.ρY ∧
      ((h.comp P.toMultifunction).comp k).Solves Q.toMultifunction :=
  ⟨strongWeihrauchLe_exists_factorization, strongWeihrauchLe_of_factorization⟩

end Factorizations

section TranslationsAndTransfer

variable {X Y Z W : Type*}

/-- Replacing domain and codomain representations along continuous translations
`ρX₁.Translates ρX₂` and `ρY₂.Translates ρY₁` induces a strong Weihrauch reduction. -/
theorem strongWeihrauchLe_of_translates (f : Multifunction X Y) {ρX₁ ρX₂ : Representation X}
    {ρY₁ ρY₂ : Representation Y} (hX : ρX₁.Translates ρX₂) (hY : ρY₂.Translates ρY₁) :
    (Problem.mk ρX₁ ρY₁ f).StrongWeihrauchLe (Problem.mk ρX₂ ρY₂ f) := by
  refine (strongWeihrauchLe_iff_exists_factorization _ _).mpr
    ⟨Multifunction.id X, Multifunction.id Y, hX, hY, ?_⟩
  rw [Multifunction.id_comp, Multifunction.comp_id]

/-- Replacing domain and codomain representations along continuous translations
`ρX₁.Translates ρX₂` and `ρY₂.Translates ρY₁` induces a continuous Weihrauch reduction. -/
theorem weihrauchLe_of_translates (f : Multifunction X Y) {ρX₁ ρX₂ : Representation X}
    {ρY₁ ρY₂ : Representation Y} (hX : ρX₁.Translates ρX₂) (hY : ρY₂.Translates ρY₁) :
    (Problem.mk ρX₁ ρY₁ f).WeihrauchLe (Problem.mk ρX₂ ρY₂ f) :=
  (strongWeihrauchLe_of_translates f hX hY).weihrauchLe

/-- Replacing domain and codomain representations by continuously equivalent ones preserves strong
Weihrauch equivalence. -/
theorem strongWeihrauchEquiv_of_equiv (f : Multifunction X Y) {ρX₁ ρX₂ : Representation X}
    {ρY₁ ρY₂ : Representation Y} (hX : ρX₁.Equiv ρX₂) (hY : ρY₁.Equiv ρY₂) :
    (Problem.mk ρX₁ ρY₁ f).StrongWeihrauchEquiv (Problem.mk ρX₂ ρY₂ f) :=
  ⟨strongWeihrauchLe_of_translates f hX.1 hY.2, strongWeihrauchLe_of_translates f hX.2 hY.1⟩

namespace WeihrauchLe

/-- Continuous realizability transfers downward along continuous Weihrauch reducibility
`Q.WeihrauchLe P`. -/
theorem isContinuouslyRealizable {Q : Problem X Y} {P : Problem Z W}
    (hQP : Q.WeihrauchLe P) (hP : P.IsContinuouslyRealizable) : Q.IsContinuouslyRealizable := by
  rcases (weihrauchLe_iff_exists_factorization Q P).mp hQP with
    ⟨V, ρV, k, h, hk_real, hh_real, h_solves⟩
  exact (isContinuouslyRealizable_iff Q).mpr <| h_solves.isContinuouslyRealizable
    ((hh_real.comp ((Multifunction.isContinuouslyRealizable_id ρV).prod
      ((isContinuouslyRealizable_iff P).mp hP))).comp hk_real)

end WeihrauchLe

namespace StrongWeihrauchLe

/-- Continuous realizability transfers downward along strong continuous Weihrauch reducibility
`Q.StrongWeihrauchLe P`. -/
theorem isContinuouslyRealizable {Q : Problem X Y} {P : Problem Z W}
    (hQP : Q.StrongWeihrauchLe P) (hP : P.IsContinuouslyRealizable) :
    Q.IsContinuouslyRealizable :=
  hQP.weihrauchLe.isContinuouslyRealizable hP

end StrongWeihrauchLe

namespace WeihrauchEquiv

/-- Continuous realizability is invariant under continuous Weihrauch equivalence. -/
theorem isContinuouslyRealizable_iff {Q : Problem X Y} {P : Problem Z W}
    (h : Q.WeihrauchEquiv P) : Q.IsContinuouslyRealizable ↔ P.IsContinuouslyRealizable :=
  ⟨h.2.isContinuouslyRealizable, h.1.isContinuouslyRealizable⟩

end WeihrauchEquiv

end TranslationsAndTransfer

section LpoSeparations

/-- The Limited Principle of Omniscience bundled problem `lpo` is not continuously realizable. -/
theorem not_isContinuouslyRealizable_lpo : ¬ lpo.IsContinuouslyRealizable := by
  rw [isContinuouslyRealizable_iff, lpo_toMultifunction, lpo_ρX, lpo_ρY]
  exact Representation.not_isContinuouslyRealizable_lpoFun

/-- `lpo` does not Weihrauch reduce to the Baire-space identity problem `idBaire`. -/
theorem not_lpo_weihrauchLe_idBaire : ¬ lpo.WeihrauchLe idBaire := fun h ↦
  not_isContinuouslyRealizable_lpo (h.isContinuouslyRealizable isContinuouslyRealizable_idBaire)

/-- `lpo` does not Weihrauch reduce to the Boolean identity problem `idBool`. -/
theorem not_lpo_weihrauchLe_idBool : ¬ lpo.WeihrauchLe idBool := fun h ↦
  not_isContinuouslyRealizable_lpo (h.isContinuouslyRealizable isContinuouslyRealizable_idBool)

/-- The Baire-space identity problem `idBaire` strictly Weihrauch reduces to `lpo`. -/
theorem idBaire_weihrauchLt_lpo : idBaire.WeihrauchLt lpo :=
  (weihrauchLt_iff idBaire lpo).mpr ⟨idBaire_weihrauchLe_lpo, not_lpo_weihrauchLe_idBaire⟩

/-- The Boolean identity problem `idBool` strictly strongly Weihrauch reduces to `lpo`. -/
theorem idBool_strongWeihrauchLt_lpo : idBool.StrongWeihrauchLt lpo :=
  (strongWeihrauchLt_iff idBool lpo).mpr
    ⟨idBool_strongWeihrauchLe_lpo, fun h ↦ not_lpo_weihrauchLe_idBool h.weihrauchLe⟩

/-- The Boolean identity problem `idBool` strictly Weihrauch reduces to `lpo`. -/
theorem idBool_weihrauchLt_lpo : idBool.WeihrauchLt lpo :=
  (weihrauchLt_iff idBool lpo).mpr
    ⟨idBool_strongWeihrauchLe_lpo.weihrauchLe, not_lpo_weihrauchLe_idBool⟩

/-- The continuous zero-head test `zeroHeadTest` strictly strongly Weihrauch reduces to `lpo`. -/
theorem zeroHeadTest_strongWeihrauchLt_lpo : zeroHeadTest.StrongWeihrauchLt lpo :=
  zeroHeadTest_strongWeihrauchEquiv_idBool.1.trans_lt idBool_strongWeihrauchLt_lpo

/-- In `WeihrauchDegree (ℕ → ℕ) Bool`, the degree of `zeroHeadTest` is strictly below `lpo`. -/
theorem zeroHeadTest_mk_lt_lpo_mk : WeihrauchDegree.mk zeroHeadTest < WeihrauchDegree.mk lpo :=
  WeihrauchDegree.mk_lt_mk_iff.mpr
    (zeroHeadTest_strongWeihrauchEquiv_idBool.1.weihrauchLe.trans_lt idBool_weihrauchLt_lpo)

/-- In `StrongWeihrauchDegree (ℕ → ℕ) Bool`, the strong degree of `zeroHeadTest` is strictly below
`lpo`. -/
theorem zeroHeadTest_strongMk_lt_lpo_strongMk :
    StrongWeihrauchDegree.mk zeroHeadTest < StrongWeihrauchDegree.mk lpo :=
  StrongWeihrauchDegree.mk_lt_mk_iff.mpr zeroHeadTest_strongWeihrauchLt_lpo

end LpoSeparations

end Weihrauch.Problem
