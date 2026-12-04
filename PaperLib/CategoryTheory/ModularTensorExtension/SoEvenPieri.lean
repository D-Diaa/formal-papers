/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenLimit
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rational Pieri Splitting, Alcove Idempotent Families, and Quantum Character Continuation

Constructs rational $U_q(\mathfrak{so}_{2r})$-equivariant idempotent families `WordIdemFamily` on
minuscule tensor words `TensorWordIdx L → ℂ` over `Set.Ioc 0 b` ($0 < b < 1$) and establishes:

* `WordIdemFamily`: a rational family of equivariant idempotents cutting out a direct summand of
  highest weight `w` with exact classical weight-space multiplicities `classicalChar r hr w hw`,
  ribbon twist `twistVal r w t`, and minuscule central characters `centralChar r H w t`.
* `small_t_pieri_submod_decomp` & `pieriSplit`: small-$t$ complete reducibility combined with
  rational analytic continuation and Bolzano--Weierstrass compactness (`limit_submod_char_eq`)
  producing pairwise orthogonal `WordIdemFamily` summands on all of `Set.Ioc 0 b`.
* `alcoveFamily`: inductive construction of a `WordIdemFamily` for every integrable alcove weight
  `w : soEvenAlcove r k` ($r \ge 4$, $k \ge 1$) on `Set.Ioc 0 (1 / soEvenModulus r k)`.
* `WordIdemFamily.centralAction_eq_smul`: rational analytic continuation of the double-braiding
  right partial trace to all of `Set.Ioc 0 b`, yielding exact quantum dimensions (including
  vanishing on affine wall weights) and exact Kac--Peterson Hopf links at $t = 1 / m$.
-/

@[expose] public section

namespace CategoryTheory

open scoped BigOperators TensorProduct MonoidalCategory
open MonoidalCategory BraidedCategory

/-! ### Part 1: Idempotent Traces, Constant Weight-Space Dimensions, and `WordIdemFamily` -/

lemma trace_idem_eq_finrank {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : V →ₗ[ℂ] V} (hQ : Q ∘ₗ Q = Q) :
    LinearMap.trace ℂ V Q = (Module.finrank ℂ (LinearMap.range Q) : ℂ) := by
  have h1 : (LinearMap.range Q).subtype ∘ₗ Q.rangeRestrict = Q := rfl
  have h2 : Q.rangeRestrict ∘ₗ (LinearMap.range Q).subtype = LinearMap.id := by
    ext ⟨_, x, rfl⟩
    exact congrArg (fun f : V →ₗ[ℂ] V ↦ f x) hQ
  conv_lhs => rw [← h1]
  rw [LinearMap.trace_comp_comm', h2, LinearMap.trace_id]

lemma range_comp_eq_inf_of_comm_idem {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W P : V →ₗ[ℂ] V} (hW : W ∘ₗ W = W) (hP : P ∘ₗ P = P) (hcomm : W ∘ₗ P = P ∘ₗ W) :
    (W ∘ₗ P) ∘ₗ (W ∘ₗ P) = W ∘ₗ P ∧
      LinearMap.range (W ∘ₗ P) = LinearMap.range P ⊓ LinearMap.range W := by
  have hidem : (W ∘ₗ P) ∘ₗ (W ∘ₗ P) = W ∘ₗ P := by
    calc (W ∘ₗ P) ∘ₗ (W ∘ₗ P) = W ∘ₗ (P ∘ₗ W) ∘ₗ P := by simp only [LinearMap.comp_assoc]
      _ = W ∘ₗ (W ∘ₗ P) ∘ₗ P := by rw [← hcomm]
      _ = (W ∘ₗ W) ∘ₗ (P ∘ₗ P) := by simp only [LinearMap.comp_assoc]
      _ = W ∘ₗ P := by rw [hW, hP]
  refine ⟨hidem, ?_⟩
  ext v
  simp only [LinearMap.mem_range, Submodule.mem_inf, LinearMap.comp_apply]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨W x, ?_⟩, ⟨P x, rfl⟩⟩
    exact congrArg (fun f : V →ₗ[ℂ] V ↦ f x) hcomm.symm
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    refine ⟨x, ?_⟩
    have hWy : W (W y) = W y := congrArg (fun f : V →ₗ[ℂ] V ↦ f y) hW
    rw [← hy, hWy]

lemma finrank_range_inf_eq_trace {ι : Type} [Fintype ι] [DecidableEq ι]
    {W P : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)}
    (hW : W ∘ₗ W = W) (hP : P ∘ₗ P = P) (hcomm : W ∘ₗ P = P ∘ₗ W) :
    (Module.finrank ℂ (LinearMap.range P ⊓ LinearMap.range W : Submodule ℂ (ι → ℂ)) : ℂ) =
      ∑ p : ι, (W ∘ₗ P) (Pi.single p 1) p := by
  obtain ⟨hidem, hrange⟩ := range_comp_eq_inf_of_comm_idem hW hP hcomm
  rw [← hrange, ← trace_idem_eq_finrank hidem,
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr]

lemma tensorWordWtProj_idem {r : ℕ} (L : List (MinusculeRep r)) (μ : SoEvenWt r) :
    tensorWordWtProj L μ ∘ₗ tensorWordWtProj L μ = tensorWordWtProj L μ := by
  apply LinearMap.ext; intro v; funext p
  simp only [LinearMap.comp_apply, tensorWordWtProj_apply]
  split_ifs <;> rfl

lemma isRationalPiFamily_sum {α ι κ : Type} [DecidableEq ι] {S : Set ℝ}
    (s : Finset α) (f : α → ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hf : ∀ a ∈ s, IsRationalPiFamily S (f a)) :
    IsRationalPiFamily S (fun t ↦ ∑ a ∈ s, f a t) := fun p q ↦ by
  have heq : (fun t ↦ (∑ a ∈ s, f a t) (Pi.single q 1) p) =
      fun t ↦ ∑ a ∈ s, f a t (Pi.single q 1) p := by
    funext t; simp [Finset.sum_apply]
  rw [heq]
  exact isRationalQZeta_sum s _ fun a ha ↦ hf a ha p q

lemma isRationalPiFamily_rightPartialTracePiExt {r : ℕ} (L₁ L₂ : List (MinusculeRep r))
    {S : Set ℝ}
    {F : ℝ → (TensorWordIdx L₁ × TensorWordIdx L₂ → ℂ) →ₗ[ℂ]
      (TensorWordIdx L₁ × TensorWordIdx L₂ → ℂ)}
    (hF : IsRationalPiFamily S F) :
    IsRationalPiFamily S (fun t ↦ rightPartialTracePiExt L₁ L₂ t (F t)) := fun p a ↦ by
  have heq : (fun t ↦ rightPartialTracePiExt L₁ L₂ t (F t) (Pi.single a 1) p) =
      fun t ↦ ∑ q : TensorWordIdx L₂,
        qZeta t ^ soEvenInner4 (tensorWordWt L₂ q).1 (soEvenFourRho r).1 *
          F t (Pi.single (a, q) 1) (p, q) := by
    funext t; exact rightPartialTracePiExt_single_apply L₁ L₂ t (F t) a p
  rw [heq]
  exact isRationalQZeta_sum Finset.univ _ fun q _ ↦
    ((isLaurentQZeta_qZeta_zpow _).toRational S).mul (hF (p, q) (a, q))

lemma nat_valued_continuousOn_Ioc_const {b : ℝ} {f : ℝ → ℂ} {g : ℝ → ℕ}
    (hf : ContinuousOn f (Set.Ioc 0 b))
    (hfg : ∀ t ∈ Set.Ioc 0 b, f t = (g t : ℂ))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Ioc 0 b) (ht₂ : t₂ ∈ Set.Ioc 0 b) :
    g t₁ = g t₂ := by
  have hle_case : ∀ {a c : ℝ}, a ∈ Set.Ioc 0 b → c ∈ Set.Ioc 0 b → a ≤ c → g a = g c := by
    intro a c ha hc hac
    by_contra hne
    have hsub : Set.Icc a c ⊆ Set.Ioc 0 b := fun s hs ↦
      ⟨lt_of_lt_of_le ha.1 hs.1, le_trans hs.2 hc.2⟩
    have hre : ContinuousOn (fun t ↦ (f t).re) (Set.Icc a c) :=
      (Complex.continuous_re.comp_continuousOn hf).mono hsub
    have hval : ∀ s ∈ Set.Icc a c, (f s).re = (g s : ℝ) := fun s hs ↦ by
      rw [hfg s (hsub hs), Complex.natCast_re]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : (g a : ℝ) + (1 / 2 : ℝ) ∈ Set.Icc (f a).re (f c).re := by
        rw [hval a (Set.left_mem_Icc.mpr hac), hval c (Set.right_mem_Icc.mpr hac)]
        have hltR : (g a : ℝ) + 1 ≤ (g c : ℝ) := by exact_mod_cast hlt
        constructor <;> linarith
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hac hre hmem
      dsimp only at hfs
      rw [hval s hs] at hfs
      have h2 : (2 * g s : ℝ) = (2 * g a + 1 : ℝ) := by linarith
      have h2N : 2 * g s = 2 * g a + 1 := by exact_mod_cast h2
      omega
    · have hmem : (g c : ℝ) + (1 / 2 : ℝ) ∈ Set.Icc (f c).re (f a).re := by
        rw [hval a (Set.left_mem_Icc.mpr hac), hval c (Set.right_mem_Icc.mpr hac)]
        have hltR : (g c : ℝ) + 1 ≤ (g a : ℝ) := by exact_mod_cast hgt
        constructor <;> linarith
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' hac hre hmem
      dsimp only at hfs
      rw [hval s hs] at hfs
      have h2 : (2 * g s : ℝ) = (2 * g c + 1 : ℝ) := by linarith
      have h2N : 2 * g s = 2 * g c + 1 := by exact_mod_cast h2
      omega
  rcases le_total t₁ t₂ with h | h
  · exact hle_case ht₁ ht₂ h
  · exact (hle_case ht₂ ht₁ h).symm

lemma finrank_range_const_on_Ioc {r : ℕ} (L : List (MinusculeRep r)) {b : ℝ}
    {P : ℝ → (TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L → ℂ)}
    (hP_rat : IsRationalPiFamily (Set.Ioc 0 b) P)
    (hP_idem : ∀ t ∈ Set.Ioc 0 b, P t ∘ₗ P t = P t)
    (μ : SoEvenWt r)
    (hP_comm : ∀ t ∈ Set.Ioc 0 b,
      tensorWordWtProj L μ ∘ₗ P t = P t ∘ₗ tensorWordWtProj L μ)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Ioc 0 b) (ht₂ : t₂ ∈ Set.Ioc 0 b) :
    Module.finrank ℂ (LinearMap.range (P t₁) ⊓ LinearMap.range (tensorWordWtProj L μ) :
        Submodule ℂ (TensorWordIdx L → ℂ)) =
      Module.finrank ℂ (LinearMap.range (P t₂) ⊓ LinearMap.range (tensorWordWtProj L μ) :
        Submodule ℂ (TensorWordIdx L → ℂ)) := by
  let f : ℝ → ℂ := fun t ↦ ∑ p : TensorWordIdx L, (tensorWordWtProj L μ ∘ₗ P t) (Pi.single p 1) p
  let g : ℝ → ℕ := fun t ↦
    Module.finrank ℂ (LinearMap.range (P t) ⊓ LinearMap.range (tensorWordWtProj L μ) :
      Submodule ℂ (TensorWordIdx L → ℂ))
  have hQ_rat : IsRationalPiFamily (Set.Ioc 0 b) (fun t ↦ tensorWordWtProj L μ ∘ₗ P t) :=
    isRationalPiFamily_comp (isRationalPiFamily_const _ _) hP_rat
  have hf_rat : IsRationalQZeta (Set.Ioc 0 b) f :=
    isRationalQZeta_sum Finset.univ _ fun p _ ↦ hQ_rat p p
  have hfg : ∀ t ∈ Set.Ioc 0 b, f t = (g t : ℂ) := fun t ht ↦
    (finrank_range_inf_eq_trace (tensorWordWtProj_idem L μ) (hP_idem t ht) (hP_comm t ht)).symm
  exact nat_valued_continuousOn_Ioc_const hf_rat.continuousOn hfg ht₁ ht₂

lemma toWordMap_comm_wtProj {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L : List (MinusculeRep r)}
    (f : tensorWordMod hr t ht L ⟶ tensorWordMod hr t ht L) (μ : SoEvenWt r) :
    tensorWordWtProj L μ ∘ₗ toWordMap f = toWordMap f ∘ₗ tensorWordWtProj L μ := by
  apply LinearMap.ext; intro v
  simp only [LinearMap.comp_apply, toWordMap_apply]
  have h1 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g ((tensorWordEquiv hr t ht L)
      (f.toLinearMap ((tensorWordEquiv hr t ht L).symm v))))
    (tensorWordEquiv_wtProj hr t ht L μ)
  have h2 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g ((tensorWordEquiv hr t ht L).symm v))
    (f.map_wtProj μ)
  have h3 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g v) (tensorWordEquiv_wtProj hr t ht L μ)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply] at h1 h2 h3
  rw [← h1, ← h2, ← h3, LinearEquiv.symm_apply_apply]

lemma toWordMap_comm_opE {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L : List (MinusculeRep r)}
    (f : tensorWordMod hr t ht L ⟶ tensorWordMod hr t ht L) (i : Fin r) :
    tensorWordOpEExt L t i ∘ₗ toWordMap f = toWordMap f ∘ₗ tensorWordOpEExt L t i := by
  apply LinearMap.ext; intro v
  simp only [LinearMap.comp_apply, toWordMap_apply]
  have h1 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g ((tensorWordEquiv hr t ht L)
      (f.toLinearMap ((tensorWordEquiv hr t ht L).symm v))))
    (tensorWordOpEExt_eq_opE L hr t ht i)
  have h2 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g ((tensorWordEquiv hr t ht L).symm v))
    (f.map_opE i)
  have h3 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g v) (tensorWordOpEExt_eq_opE L hr t ht i)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply] at h1 h2 h3
  rw [h1, ← h2, h3, LinearEquiv.symm_apply_apply]

lemma toWordMap_comm_opF {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L : List (MinusculeRep r)}
    (f : tensorWordMod hr t ht L ⟶ tensorWordMod hr t ht L) (i : Fin r) :
    tensorWordOpFExt L t i ∘ₗ toWordMap f = toWordMap f ∘ₗ tensorWordOpFExt L t i := by
  apply LinearMap.ext; intro v
  simp only [LinearMap.comp_apply, toWordMap_apply]
  have h1 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g ((tensorWordEquiv hr t ht L)
      (f.toLinearMap ((tensorWordEquiv hr t ht L).symm v))))
    (tensorWordOpFExt_eq_opF L hr t ht i)
  have h2 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g ((tensorWordEquiv hr t ht L).symm v))
    (f.map_opF i)
  have h3 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g v) (tensorWordOpFExt_eq_opF L hr t ht i)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply] at h1 h2 h3
  rw [h1, ← h2, h3, LinearEquiv.symm_apply_apply]

/-- Construct a `SoEvenModHom` endomorphism of `tensorWordMod hr t ht L` from a coordinate-level
linear map commuting with all weight projections and Chevalley generators. -/
noncomputable def ofWordEndHom {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    (L : List (MinusculeRep r))
    (P : (TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L → ℂ))
    (hwt : ∀ μ, tensorWordWtProj L μ ∘ₗ P = P ∘ₗ tensorWordWtProj L μ)
    (hE : ∀ i, tensorWordOpEExt L t i ∘ₗ P = P ∘ₗ tensorWordOpEExt L t i)
    (hF : ∀ i, tensorWordOpFExt L t i ∘ₗ P = P ∘ₗ tensorWordOpFExt L t i) :
    tensorWordMod hr t ht L ⟶ tensorWordMod hr t ht L where
  toLinearMap :=
    (tensorWordEquiv hr t ht L).symm.toLinearMap ∘ₗ P ∘ₗ (tensorWordEquiv hr t ht L).toLinearMap
  map_wtProj μ := by
    apply LinearMap.ext; intro x
    apply (tensorWordEquiv hr t ht L).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    have h1 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g ((tensorWordEquiv hr t ht L) x))
      (tensorWordEquiv_wtProj hr t ht L μ)
    have h2 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g (P ((tensorWordEquiv hr t ht L) x)))
      (tensorWordEquiv_wtProj hr t ht L μ)
    have h3 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g ((tensorWordEquiv hr t ht L) x)) (hwt μ)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] at h1 h2 h3
    rw [h2, h1, h3]
  map_opE i := by
    apply LinearMap.ext; intro x
    apply (tensorWordEquiv hr t ht L).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    have h1 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g ((tensorWordEquiv hr t ht L) x))
      (tensorWordOpEExt_eq_opE L hr t ht i)
    have h2 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g (P ((tensorWordEquiv hr t ht L) x)))
      (tensorWordOpEExt_eq_opE L hr t ht i)
    have h3 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g ((tensorWordEquiv hr t ht L) x)) (hE i)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] at h1 h2 h3
    rw [← h2, ← h1, h3]
  map_opF i := by
    apply LinearMap.ext; intro x
    apply (tensorWordEquiv hr t ht L).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    have h1 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g ((tensorWordEquiv hr t ht L) x))
      (tensorWordOpFExt_eq_opF L hr t ht i)
    have h2 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g (P ((tensorWordEquiv hr t ht L) x)))
      (tensorWordOpFExt_eq_opF L hr t ht i)
    have h3 := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g ((tensorWordEquiv hr t ht L) x)) (hF i)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] at h1 h2 h3
    rw [← h2, ← h1, h3]

@[simp] lemma toWordMap_ofWordEndHom {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    (L : List (MinusculeRep r))
    (P : (TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L → ℂ))
    (hwt : ∀ μ, tensorWordWtProj L μ ∘ₗ P = P ∘ₗ tensorWordWtProj L μ)
    (hE : ∀ i, tensorWordOpEExt L t i ∘ₗ P = P ∘ₗ tensorWordOpEExt L t i)
    (hF : ∀ i, tensorWordOpFExt L t i ∘ₗ P = P ∘ₗ tensorWordOpFExt L t i) :
    toWordMap (ofWordEndHom (hr := hr) (ht := ht) L P hwt hE hF) = P := by
  apply LinearMap.ext; intro v
  simp only [toWordMap_apply, ofWordEndHom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]

/-- A rational family of $U_q(\mathfrak{so}_{2r})$-equivariant idempotents on a minuscule tensor
word `L` over a parameter set `S ⊆ ℝ` cutting out a direct summand of highest weight `w` with
exact classical character `classicalChar r hr w hw`, scalar ribbon twist `twistVal r w t`, and
scalar minuscule central characters `centralChar r H w t`. -/
structure WordIdemFamily {r : ℕ} (hr : 4 ≤ r) (S : Set ℝ) (L : List (MinusculeRep r))
    (w : SoEvenWt r) (hw : soEvenDominant r w) where
  /-- The 1-parameter family of idempotent coordinate operators on `TensorWordIdx L → ℂ`. -/
  proj : ℝ → (TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L → ℂ)
  /-- Entrywise rationality in $q_\zeta(t)$ on `S`. -/
  isRational : IsRationalPiFamily S proj
  /-- Idempotence `proj t ∘ proj t = proj t` on `S`. -/
  idem : ∀ t ∈ S, proj t ∘ₗ proj t = proj t
  /-- Commutation with all weight projections on `S`. -/
  comm_wtProj : ∀ t ∈ S, ∀ μ : SoEvenWt r,
    tensorWordWtProj L μ ∘ₗ proj t = proj t ∘ₗ tensorWordWtProj L μ
  /-- Commutation with all Chevalley raising operators on `S`. -/
  comm_opE : ∀ t ∈ S, ∀ i : Fin r,
    tensorWordOpEExt L t i ∘ₗ proj t = proj t ∘ₗ tensorWordOpEExt L t i
  /-- Commutation with all Chevalley lowering operators on `S`. -/
  comm_opF : ∀ t ∈ S, ∀ i : Fin r,
    tensorWordOpFExt L t i ∘ₗ proj t = proj t ∘ₗ tensorWordOpFExt L t i
  /-- Exact ribbon twist eigenvalue on `range (proj t)` for all `t ∈ S`. -/
  twist_eq : ∀ t ∈ S, twistWordExt L t ∘ₗ proj t = twistVal r w t • proj t
  /-- Exact minuscule central-character eigenvalues on `range (proj t)` for all `t ∈ S`. -/
  central_eq : ∀ t ∈ S, ∀ H : MinusculeRep r,
    centralWordExt L H t ∘ₗ proj t = centralChar r H w t • proj t
  /-- Exact classical weight-space multiplicities on `S`. -/
  wtSpace_finrank : ∀ t ∈ S, ∀ μ : SoEvenWt r,
    Module.finrank ℂ (LinearMap.range (proj t) ⊓ LinearMap.range (tensorWordWtProj L μ) :
      Submodule ℂ (TensorWordIdx L → ℂ)) = classicalChar r hr w hw μ

namespace WordIdemFamily

variable {r : ℕ} {hr : 4 ≤ r} {S : Set ℝ} {L : List (MinusculeRep r)}
  {w : SoEvenWt r} {hw : soEvenDominant r w}

lemma isWordSubmodAt (F : WordIdemFamily hr S L w hw) {t : ℝ} (htS : t ∈ S) :
    CategoryTheory.isWordSubmodAt L t (LinearMap.range (F.proj t)) := by
  refine ⟨fun μ _ ↦ ?_, fun i _ ↦ ?_, fun i _ ↦ ?_⟩
  · rintro ⟨v, rfl⟩
    exact ⟨tensorWordWtProj L μ v,
      (congrArg (fun g : _ →ₗ[ℂ] _ ↦ g v) (F.comm_wtProj t htS μ)).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨tensorWordOpEExt L t i v,
      (congrArg (fun g : _ →ₗ[ℂ] _ ↦ g v) (F.comm_opE t htS i)).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨tensorWordOpFExt L t i v,
      (congrArg (fun g : _ →ₗ[ℂ] _ ↦ g v) (F.comm_opF t htS i)).symm⟩

/-- The `SoEvenSubmod` of `tensorWordMod` cut out by `F.proj t`. -/
noncomputable def toSubmod (F : WordIdemFamily hr S L w hw) {t : ℝ} (htS : t ∈ S)
    (ht : qDiff t ≠ 0) :
    SoEvenMod.SoEvenSubmod (tensorWordMod (by omega) t ht L) :=
  toWordSoEvenSubmod L (LinearMap.range (F.proj t)) (F.isWordSubmodAt htS)

/-- The `SoEvenMod` object cut out by `F.proj t`. -/
noncomputable def toMod (F : WordIdemFamily hr S L w hw) {t : ℝ} (htS : t ∈ S)
    (ht : qDiff t ≠ 0) : SoEvenMod r (by omega) t ht :=
  (F.toSubmod htS ht).toSubMod

/-- The idempotent endomorphism of `tensorWordMod` induced by `F.proj t`. -/
noncomputable def toEndHom (F : WordIdemFamily hr S L w hw) {t : ℝ} (htS : t ∈ S)
    (ht : qDiff t ≠ 0) :
    tensorWordMod (by omega) t ht L ⟶ tensorWordMod (by omega) t ht L :=
  ofWordEndHom L (F.proj t)
    (F.comm_wtProj t htS) (F.comm_opE t htS) (F.comm_opF t htS)

@[simp] lemma toWordMap_toEndHom (F : WordIdemFamily hr S L w hw) {t : ℝ} (htS : t ∈ S)
    (ht : qDiff t ≠ 0) :
    toWordMap (F.toEndHom htS ht) = F.proj t :=
  toWordMap_ofWordEndHom _ _ _ _ _

/-- Inclusion morphism `F.toMod htS ht ⟶ tensorWordMod`. -/
noncomputable def incl (F : WordIdemFamily hr S L w hw) {t : ℝ} (htS : t ∈ S)
    (ht : qDiff t ≠ 0) :
    F.toMod htS ht ⟶ tensorWordMod (by omega) t ht L :=
  (F.toSubmod htS ht).subtypeHom

/-- Retraction morphism `tensorWordMod ⟶ F.toMod htS ht` induced by `F.proj t`. -/
noncomputable def retr (F : WordIdemFamily hr S L w hw) {t : ℝ} (htS : t ∈ S)
    (ht : qDiff t ≠ 0) :
    tensorWordMod (by omega) t ht L ⟶ F.toMod htS ht where
  toLinearMap :=
    { toFun := fun x ↦
        ⟨(F.toEndHom htS ht).toLinearMap x,
          ⟨F.proj t ((tensorWordEquiv (by omega) t ht L) x), ⟨_, rfl⟩, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x) }
  map_wtProj μ := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    exact congrArg (fun g : _ →ₗ[ℂ] _ ↦ g x) ((F.toEndHom htS ht).map_wtProj μ)
  map_opE i := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    exact congrArg (fun g : _ →ₗ[ℂ] _ ↦ g x) ((F.toEndHom htS ht).map_opE i)
  map_opF i := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    exact congrArg (fun g : _ →ₗ[ℂ] _ ↦ g x) ((F.toEndHom htS ht).map_opF i)

@[simp] lemma incl_comp_retr (F : WordIdemFamily hr S L w hw) {t : ℝ} (htS : t ∈ S)
    (ht : qDiff t ≠ 0) :
    F.incl htS ht ≫ F.retr htS ht = 𝟙 (F.toMod htS ht) := by
  apply SoEvenModHom.ext; apply LinearMap.ext; rintro ⟨x, v, ⟨u, rfl⟩, rfl⟩
  apply Subtype.ext
  change (tensorWordEquiv (by omega) t ht L).symm
      (F.proj t ((tensorWordEquiv (by omega) t ht L)
        ((tensorWordEquiv (by omega) t ht L).symm (F.proj t u)))) =
    (tensorWordEquiv (by omega) t ht L).symm (F.proj t u)
  rw [LinearEquiv.apply_symm_apply]
  congr 1
  exact congrArg (fun g : _ →ₗ[ℂ] _ ↦ g u) (F.idem t htS)

@[simp] lemma retr_comp_incl (F : WordIdemFamily hr S L w hw) {t : ℝ} (htS : t ∈ S)
    (ht : qDiff t ≠ 0) :
    F.retr htS ht ≫ F.incl htS ht = F.toEndHom htS ht := by
  apply SoEvenModHom.ext; apply LinearMap.ext; intro x; rfl

lemma isRibbonObj (F : WordIdemFamily hr S L w hw) {t : ℝ} (htS : t ∈ S) (ht : qDiff t ≠ 0) :
    SoEvenMod.isRibbonObj r (by omega) t ht (F.toMod htS ht) :=
  SoEvenMod.isRibbonObj_of_retract
    (tensorWordMod_isRibbonObj (by omega) t ht L)
    (F.incl htS ht) (F.retr htS ht) (F.incl_comp_retr htS ht)

lemma twist_app (F : WordIdemFamily hr S L w hw) {t : ℝ} (htS : t ∈ S) (ht : qDiff t ≠ 0) :
    TauCeti.BalancedCategory.twist.hom.app (F.toMod htS ht) =
      twistVal r w t • 𝟙 (F.toMod htS ht) := by
  rw [toMod, ← twist_submod_eq_smul_iff (F.toSubmod htS ht)]
  intro v hv
  rw [toSubmod, ofWordSoEvenSubmod_toWordSoEvenSubmod] at hv
  rcases hv with ⟨u, rfl⟩
  exact congrArg (fun g : _ →ₗ[ℂ] _ ↦ g u) (F.twist_eq t htS)

lemma wtSpace_finrank_toMod (F : WordIdemFamily hr S L w hw) {t : ℝ} (htS : t ∈ S)
    (ht : qDiff t ≠ 0) (μ : SoEvenWt r) :
    Module.finrank ℂ (LinearMap.range ((F.toMod htS ht).wtProj μ)) =
      classicalChar r hr w hw μ := by
  rw [toMod, ← wtSpace_finrank_eq_of_submod (F.toSubmod htS ht) μ, toSubmod,
    ofWordSoEvenSubmod_toWordSoEvenSubmod]
  exact F.wtSpace_finrank t htS μ

lemma wtSupp_covers (F : WordIdemFamily hr S L w hw) {t : ℝ} (htS : t ∈ S) {μ : SoEvenWt r}
    (hμ : classicalChar r hr w hw μ ≠ 0) :
    μ ∈ Finset.univ.image (tensorWordWt L) := by
  by_contra hnot
  have hW0 : tensorWordWtProj L μ = 0 := by
    apply LinearMap.ext; intro v; funext p
    rw [tensorWordWtProj_apply, LinearMap.zero_apply, Pi.zero_apply]
    have hne : tensorWordWt L p ≠ μ := fun heq ↦
      hnot (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, heq⟩)
    simp [hne]
  have hfin := F.wtSpace_finrank t htS μ
  rw [hW0, LinearMap.range_zero, inf_bot_eq, finrank_bot] at hfin
  exact hμ hfin.symm

lemma rightDim_eq (F : WordIdemFamily hr S L w hw) {t : ℝ} (htS : t ∈ S) (ht : qDiff t ≠ 0) :
    SoEvenMod.unitScalar (TauCeti.rightDim (F.toMod htS ht)) =
      ∑ μ ∈ Finset.univ.image (tensorWordWt L),
        (classicalChar r hr w hw μ : ℂ) * qZeta t ^ soEvenInner4 μ.1 (soEvenFourRho r).1 := by
  rw [SoEvenMod.rightDim_eq_sum_finrank]
  have hsupp : (F.toMod htS ht).wtSupp = Finset.univ.image (tensorWordWt L) := by
    rw [toMod, SoEvenMod.SoEvenSubmod.toSubMod_wtSupp, tensorWordMod_wtSupp]
  rw [hsupp]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [F.wtSpace_finrank_toMod htS ht μ, mul_comm]

lemma isSimple_small_t (F : WordIdemFamily hr S L w hw) {t : ℝ} (htS : t ∈ S)
    (ht0 : 0 < t) (ht : qDiff t ≠ 0)
    (ht_small : t < SoEvenMod.wtSuppSmallTBound
      (tensorWordMod (by omega) t ht L).wtSupp) :
    SoEvenMod.IsSimpleSoEvenMod (F.toMod htS ht) :=
  isSimple_toWordSoEvenSubmod_of_char_and_twist hr L w hw ht0 ht ht_small
    (LinearMap.range (F.proj t)) (F.isWordSubmodAt htS) (F.wtSpace_finrank t htS)
    (by rintro _ ⟨u, rfl⟩; exact congrArg (fun g : _ →ₗ[ℂ] _ ↦ g u) (F.twist_eq t htS))

end WordIdemFamily

/-! ### Part 2: Central Word Operators, Small-$t$ Pieri Decomposition, and Rational Splitting -/

/-- A distinguished central word operator: either the ribbon twist `twistWordExt` or a minuscule
central character `centralWordExt _ H`. -/
inductive WordCentralOp (r : ℕ) : Type 1
  /-- The ribbon twist operator `twistWordExt`. -/
  | twist : WordCentralOp r
  /-- The minuscule central-character operator `centralWordExt _ H`. -/
  | central (H : MinusculeRep r) : WordCentralOp r

namespace WordCentralOp

/-- Evaluation of a `WordCentralOp` as a family of linear maps on `TensorWordIdx L → ℂ`. -/
noncomputable def op {r : ℕ} (L : List (MinusculeRep r)) :
    WordCentralOp r → ℝ → (TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L → ℂ)
  | .twist => twistWordExt L
  | .central H => centralWordExt L H

/-- Highest-weight scalar eigenvalue of a `WordCentralOp` on weight `w`. -/
noncomputable def ev {r : ℕ} : WordCentralOp r → SoEvenWt r → ℝ → ℂ
  | .twist, w => twistVal r w
  | .central H, w => centralChar r H w

lemma isLaurent_op {r : ℕ} (L : List (MinusculeRep r)) (c : WordCentralOp r) :
    IsLaurentPiFamily (c.op L) := by
  cases c with
  | twist => exact isLaurentPiFamily_twistWordExt L
  | central H => exact isLaurentPiFamily_centralWordExt L H

lemma isLaurent_ev {r : ℕ} (c : WordCentralOp r) (w : SoEvenWt r) :
    IsLaurentQZeta (c.ev w) := by
  cases c with
  | twist => exact isLaurentQZeta_twistVal r w
  | central H => exact isLaurentQZeta_centralChar r H w

lemma eq_toWordMap {r : ℕ} (hr : 2 ≤ r) (L : List (MinusculeRep r)) (c : WordCentralOp r)
    {t : ℝ} (ht : qDiff t ≠ 0) :
    ∃ f : tensorWordMod hr t ht L ⟶ tensorWordMod hr t ht L, c.op L t = toWordMap f := by
  cases c with
  | twist =>
    exact ⟨TauCeti.BalancedCategory.twist.hom.app _, twistWordExt_eq_twist L hr t ht⟩
  | central H =>
    exact ⟨SoEvenMod.rightPartialTrace
      ((β_ (tensorWordMod hr t ht L) (tensorWordMod hr t ht [H])).hom ≫
        (β_ (tensorWordMod hr t ht [H]) (tensorWordMod hr t ht L)).hom),
      centralWordExt_eq L H hr t ht⟩

lemma comm_wtProj {r : ℕ} (hr : 2 ≤ r) (L : List (MinusculeRep r)) (c : WordCentralOp r)
    {t : ℝ} (ht : qDiff t ≠ 0) (μ : SoEvenWt r) :
    tensorWordWtProj L μ ∘ₗ c.op L t = c.op L t ∘ₗ tensorWordWtProj L μ := by
  obtain ⟨f, hf⟩ := c.eq_toWordMap hr L ht
  rw [hf]; exact toWordMap_comm_wtProj f μ

lemma comm_opE {r : ℕ} (hr : 2 ≤ r) (L : List (MinusculeRep r)) (c : WordCentralOp r)
    {t : ℝ} (ht : qDiff t ≠ 0) (i : Fin r) :
    tensorWordOpEExt L t i ∘ₗ c.op L t = c.op L t ∘ₗ tensorWordOpEExt L t i := by
  obtain ⟨f, hf⟩ := c.eq_toWordMap hr L ht
  rw [hf]; exact toWordMap_comm_opE f i

lemma comm_opF {r : ℕ} (hr : 2 ≤ r) (L : List (MinusculeRep r)) (c : WordCentralOp r)
    {t : ℝ} (ht : qDiff t ≠ 0) (i : Fin r) :
    tensorWordOpFExt L t i ∘ₗ c.op L t = c.op L t ∘ₗ tensorWordOpFExt L t i := by
  obtain ⟨f, hf⟩ := c.eq_toWordMap hr L ht
  rw [hf]; exact toWordMap_comm_opF f i

lemma simple_submod_apply {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L : List (MinusculeRep r)} (c : WordCentralOp r)
    (S : SoEvenMod.SoEvenSubmod (tensorWordMod hr t ht L))
    (hS : SoEvenMod.IsSimpleSoEvenMod S.toSubMod)
    {ν : SoEvenWt r} {x₀ : S.toSubmodule} (hx₀_ne : x₀ ≠ 0)
    (hx₀_wt : S.toSubMod.wtProj ν x₀ = x₀)
    (hx₀_E : ∀ i : Fin r, S.toSubMod.opE i x₀ = 0)
    {v : TensorWordIdx L → ℂ} (hv : v ∈ ofWordSoEvenSubmod S) :
    c.op L t v = c.ev ν t • v := by
  cases c with
  | twist =>
    exact (twist_submod_eq_smul_iff S (twistVal r ν t)).mpr
      (hS.twist_eq_smul hx₀_ne hx₀_wt hx₀_E) v hv
  | central H =>
    exact central_submod_eq_smul S hS hx₀_ne hx₀_wt hx₀_E H v hv

end WordCentralOp

lemma toWordMap_id_tensorHom {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    (G : MinusculeRep r) {L : List (MinusculeRep r)}
    (f : tensorWordMod hr t ht L ⟶ tensorWordMod hr t ht L) :
    toWordMap (L₁ := G :: L) (L₂ := G :: L)
        (𝟙 (G.toSoEvenMod hr t ht) ⊗ₘ f) =
      kroneckerMap (LinearMap.id : (G.idx → ℂ) →ₗ[ℂ] _) (toWordMap f) := by
  classical
  apply (Pi.basisFun ℂ (TensorWordIdx (G :: L))).ext; rintro ⟨p, l⟩
  simp only [Pi.basisFun_apply, kroneckerMap_eq, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  change tensorPairEquiv (minCarrierEquiv G hr t ht) (tensorWordEquiv hr t ht L)
      ((𝟙 (G.toSoEvenMod hr t ht) ⊗ₘ f).toLinearMap
        ((tensorPairEquiv (minCarrierEquiv G hr t ht)
          (tensorWordEquiv hr t ht L)).symm (Pi.single (p, l) 1))) =
    tensorPiEquiv ((TensorProduct.map (LinearMap.id : (G.idx → ℂ) →ₗ[ℂ] _) (toWordMap f))
      (tensorPiEquiv.symm (Pi.single (p, l) 1)))
  rw [tensorPairEquiv_symm_single, tensorPiEquiv_symm_single, TensorProduct.map_tmul,
    LinearMap.id_apply]
  have hfg : (𝟙 (G.toSoEvenMod hr t ht) ⊗ₘ f).toLinearMap
        ((tensorCarrierEquiv _ _).symm
          ((minCarrierEquiv G hr t ht).symm (Pi.single p 1) ⊗ₜ[ℂ]
            (tensorWordEquiv hr t ht L).symm (Pi.single l 1))) =
      (tensorCarrierEquiv _ _).symm
        ((minCarrierEquiv G hr t ht).symm (Pi.single p 1) ⊗ₜ[ℂ]
          f.toLinearMap ((tensorWordEquiv hr t ht L).symm (Pi.single l 1))) := by
    change TensorProduct.map (LinearMap.id : (G.toSoEvenMod hr t ht).carrier →ₗ[ℂ] _)
      f.toLinearMap _ = _
    exact TensorProduct.map_tmul _ _ _ _
  rw [hfg, tensorPairEquiv_apply_tmul, LinearEquiv.apply_symm_apply, toWordMap_apply]

/-- Small-$t$ Pieri submodule decomposition: if `U` is a coordinate-level submodule of
`TensorWordIdx L → ℂ` with classical character `classicalChar r hr w hw` and ribbon twist
`twistVal r w t`, then at sufficiently small `t > 0` the left tensor product `tensorMinSub G U`
splits into coordinate-level submodules `V ν` indexed by `ν ∈ pieriSet r w G` on which every
`WordCentralOp` acts by `c.ev ν t`, with `dim (V ν)_ν ≤ 1` and all weights of `V ν` below `ν`. -/
theorem small_t_pieri_submod_decomp {r : ℕ} (hr : 4 ≤ r) (G : MinusculeRep r)
    {L : List (MinusculeRep r)} (w : SoEvenWt r) (hw : soEvenDominant r w)
    {t : ℝ} (ht0 : 0 < t) (ht : qDiff t ≠ 0)
    (ht_small_L : t < SoEvenMod.wtSuppSmallTBound
      (tensorWordMod (by omega) t ht L).wtSupp)
    (ht_small_GL : t < SoEvenMod.wtSuppSmallTBound
      (tensorWordMod (by omega) t ht (G :: L)).wtSupp)
    (U : Submodule ℂ (TensorWordIdx L → ℂ)) (hU : isWordSubmodAt L t U)
    (hchar : ∀ μ : SoEvenWt r,
      Module.finrank ℂ (U ⊓ LinearMap.range (tensorWordWtProj L μ) :
        Submodule ℂ (TensorWordIdx L → ℂ)) = classicalChar r hr w hw μ)
    (htwist : ∀ v ∈ U, twistWordExt L t v = twistVal r w t • v) :
    ∃ V : SoEvenWt r → Submodule ℂ (TensorWordIdx (G :: L) → ℂ),
      (∀ ν, V ν ≤ tensorMinSub G U) ∧
      (∀ ν ∈ pieriSet r w G, ∀ c : WordCentralOp r, ∀ v ∈ V ν,
        c.op (G :: L) t v = c.ev ν t • v) ∧
      (∀ v ∈ tensorMinSub G U, ∃ f : SoEvenWt r → (TensorWordIdx (G :: L) → ℂ),
        (∀ ν ∈ pieriSet r w G, f ν ∈ V ν) ∧ v = ∑ ν ∈ pieriSet r w G, f ν) ∧
      (∀ ν ∈ pieriSet r w G,
        Module.finrank ℂ (V ν ⊓ LinearMap.range (tensorWordWtProj (G :: L) ν) :
          Submodule ℂ (TensorWordIdx (G :: L) → ℂ)) ≤ 1) ∧
      (∀ ν ∈ pieriSet r w G,
        Module.finrank ℂ (V ν ⊓ LinearMap.range (tensorWordWtProj (G :: L) ν) :
          Submodule ℂ (TensorWordIdx (G :: L) → ℂ)) = 0 → V ν = ⊥) ∧
      (∀ ν ∈ pieriSet r w G, ∀ μ : SoEvenWt r,
        Module.finrank ℂ (V ν ⊓ LinearMap.range (tensorWordWtProj (G :: L) μ) :
          Submodule ℂ (TensorWordIdx (G :: L) → ℂ)) ≠ 0 →
        ∃ c : Fin r → ℕ, ν - μ = degWt r c) := by
  classical
  let hr2 : 2 ≤ r := by omega
  let S_U := toWordSoEvenSubmod (hr := hr2) (ht := ht) L U hU
  have hU_simp : SoEvenMod.IsSimpleSoEvenMod S_U.toSubMod :=
    isSimple_toWordSoEvenSubmod_of_char_and_twist hr L w hw ht0 ht ht_small_L U hU hchar htwist
  obtain ⟨wU, xU, _, hxU_ne, hxU_wt, hxU_E, hxU_span, hxU_le, hxU_uniq⟩ := hU_simp.exists_unique_hw
  have hwU_eq : wU = w := by
    have hfin_w : Module.finrank ℂ (LinearMap.range (S_U.toSubMod.wtProj w)) = 1 := by
      rw [← wtSpace_finrank_eq_of_submod S_U w, ofWordSoEvenSubmod_toWordSoEvenSubmod, hchar w,
        classicalChar_self hr w hw]
    have hne_w : (LinearMap.range (S_U.toSubMod.wtProj w) : Submodule ℂ S_U.toSubMod.carrier) ≠ ⊥ :=
      fun hb ↦ by rw [hb, finrank_bot] at hfin_w; omega
    obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_w
    rcases hy_mem with ⟨z, rfl⟩
    have hy_wt : S_U.toSubMod.wtProj w (S_U.toSubMod.wtProj w z) = S_U.toSubMod.wtProj w z :=
      congrArg (fun g : _ →ₗ[ℂ] _ ↦ g z) (S_U.toSubMod.wtProj_idem w)
    obtain ⟨c₁, hc₁⟩ := hxU_le w _ hy_wt hy_ne
    have hfin_wU : Module.finrank ℂ (U ⊓ LinearMap.range (tensorWordWtProj L wU) :
        Submodule ℂ (TensorWordIdx L → ℂ)) ≠ 0 := by
      rw [← ofWordSoEvenSubmod_toWordSoEvenSubmod (hr := hr2) (ht := ht) L U hU,
        wtSpace_finrank_eq_of_submod S_U wU]
      intro h0
      have hb : LinearMap.range (S_U.toSubMod.wtProj wU) = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hmem : xU ∈ LinearMap.range (S_U.toSubMod.wtProj wU) := ⟨xU, hxU_wt⟩
      rw [hb, Submodule.mem_bot] at hmem
      exact hxU_ne hmem
    rw [hchar wU] at hfin_wU
    have hht_le := classicalChar_ht_le hr hw hfin_wU
    have hht1 := congrArg (fun u : SoEvenWt r ↦ soEvenInner4 u.1 (soEvenFourRho r).1) hc₁
    rw [AddSubgroup.coe_sub, sub_eq_add_neg, soEvenInner4_add_left, soEvenInner4_neg_left,
      SoEvenMod.soEvenInner4_degWt_fourRho hr2] at hht1
    have hc1_sum0 : ∑ i : Fin r, (c₁ i : ℤ) = 0 := by
      have hge : (0 : ℤ) ≤ ∑ i : Fin r, (c₁ i : ℤ) :=
        Finset.sum_nonneg fun i _ ↦ Int.natCast_nonneg _
      omega
    have hc1_0 : c₁ = 0 := by
      funext i
      have hle := Finset.single_le_sum (fun j _ ↦ Int.natCast_nonneg (c₁ j)) (Finset.mem_univ i)
      simp only [Pi.zero_apply]; omega
    rw [hc1_0, degWt_zero, sub_zero] at hc₁
    exact hc₁.symm
  subst wU
  let v₀ : TensorWordIdx L → ℂ := tensorWordEquiv hr2 t ht L xU.1
  have hv₀_span : ∀ y ∈ U, tensorWordWtProj L w y = y → ∃ c : ℂ, y = c • v₀ := by
    intro y hy hy_wt
    let x : S_U.toSubmodule := ⟨(tensorWordEquiv hr2 t ht L).symm y, ⟨y, hy, rfl⟩⟩
    have hx_wt : S_U.toSubMod.wtProj w x = x := by
      apply Subtype.ext; apply (tensorWordEquiv hr2 t ht L).injective
      change (tensorWordEquiv hr2 t ht L) ((tensorWordMod hr2 t ht L).wtProj w
        ((tensorWordEquiv hr2 t ht L).symm y)) =
        (tensorWordEquiv hr2 t ht L) ((tensorWordEquiv hr2 t ht L).symm y)
      rw [LinearEquiv.apply_symm_apply]
      have hW := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g y) (tensorWordEquiv_wtProj hr2 t ht L w)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hW
      exact hW.trans hy_wt
    obtain ⟨c, hc⟩ := hxU_span x hx_wt
    refine ⟨c, ?_⟩
    have h1 : y = (tensorWordEquiv hr2 t ht L) (c • xU.1) := by
      rw [← (tensorWordEquiv hr2 t ht L).apply_symm_apply y]
      exact congrArg (tensorWordEquiv hr2 t ht L) (congrArg Subtype.val hc)
    rw [map_smul] at h1
    exact h1
  have hv₀_uniq : ∀ μ : SoEvenWt r, μ ≠ w → ∀ y ∈ U, tensorWordWtProj L μ y = y →
      (∀ i : Fin r, tensorWordOpEExt L t i y = 0) → y = 0 := by
    intro μ hμ y hy hy_wt hy_E
    let x : S_U.toSubmodule := ⟨(tensorWordEquiv hr2 t ht L).symm y, ⟨y, hy, rfl⟩⟩
    have hx_wt : S_U.toSubMod.wtProj μ x = x := by
      apply Subtype.ext; apply (tensorWordEquiv hr2 t ht L).injective
      change (tensorWordEquiv hr2 t ht L) ((tensorWordMod hr2 t ht L).wtProj μ
        ((tensorWordEquiv hr2 t ht L).symm y)) =
        (tensorWordEquiv hr2 t ht L) ((tensorWordEquiv hr2 t ht L).symm y)
      rw [LinearEquiv.apply_symm_apply]
      have hW := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g y) (tensorWordEquiv_wtProj hr2 t ht L μ)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hW
      exact hW.trans hy_wt
    have hx_E : ∀ i : Fin r, S_U.toSubMod.opE i x = 0 := by
      intro i; apply Subtype.ext; apply (tensorWordEquiv hr2 t ht L).injective
      change (tensorWordEquiv hr2 t ht L) ((tensorWordMod hr2 t ht L).opE i
        ((tensorWordEquiv hr2 t ht L).symm y)) = (tensorWordEquiv hr2 t ht L) 0
      have hE := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g y) (tensorWordOpEExt_eq_opE L hr2 t ht i)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hE
      rw [hE.symm, hy_E i, map_zero]
    have hx0 := hxU_uniq μ hμ x hx_wt hx_E
    have h1 : y = (tensorWordEquiv hr2 t ht L) 0 := by
      rw [← (tensorWordEquiv hr2 t ht L).apply_symm_apply y]
      exact congrArg (tensorWordEquiv hr2 t ht L) (congrArg Subtype.val hx0)
    rw [map_zero] at h1
    exact h1
  let W_sub := toWordSoEvenSubmod (hr := hr2) (ht := ht) (G :: L) (tensorMinSub G U)
    (isWordSubmodAt_tensorMinSub G hU)
  obtain ⟨n, T, hT_simp, hT_dec⟩ :=
    SoEvenMod.complete_reducibility_small_t (X := W_sub.toSubMod) ht0 ht_small_GL
  let T_amb : Fin n → SoEvenMod.SoEvenSubmod (tensorWordMod hr2 t ht (G :: L)) :=
    fun j ↦ SoEvenMod.SoEvenSubmod.mapSubmod W_sub.subtypeHom (T j)
  have hT_amb_simp : ∀ j, SoEvenMod.IsSimpleSoEvenMod (T_amb j).toSubMod := by
    intro j
    let eSub : (T j).toSubMod ≅ (T_amb j).toSubMod :=
      { hom :=
          { toLinearMap :=
              { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }
            map_wtProj := fun _ ↦ rfl
            map_opE := fun _ ↦ rfl
            map_opF := fun _ ↦ rfl }
        inv :=
          { toLinearMap :=
              { toFun := fun y ↦
                  ⟨⟨y.1, by rcases y.2 with ⟨x, _, hxy⟩; exact hxy ▸ x.2⟩,
                    by
                      rcases y.2 with ⟨x, hx, hxy⟩
                      have heq : (⟨y.1, hxy ▸ x.2⟩ : W_sub.toSubmodule) = x :=
                        Subtype.ext hxy.symm
                      rw [heq]; exact hx⟩
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }
            map_wtProj := fun _ ↦ rfl
            map_opE := fun _ ↦ rfl
            map_opF := fun _ ↦ rfl }
        hom_inv_id := rfl
        inv_hom_id := rfl }
    exact (hT_simp j).of_iso eSub
  have hhw_j : ∀ j : Fin n, ∃ (ν : SoEvenWt r) (x : (T_amb j).toSubmodule),
      ν ∈ pieriSet r w G ∧ x ≠ 0 ∧ (T_amb j).toSubMod.wtProj ν x = x ∧
      (∀ i : Fin r, (T_amb j).toSubMod.opE i x = 0) ∧
      (∀ y : (T_amb j).toSubmodule, (T_amb j).toSubMod.wtProj ν y = y → ∃ c : ℂ, y = c • x) ∧
      (∀ u : SoEvenWt r, ∀ y : (T_amb j).toSubmodule,
        (T_amb j).toSubMod.wtProj u y = y → y ≠ 0 → ∃ c : Fin r → ℕ, u = ν - degWt r c) := by
    intro j
    obtain ⟨ν, x, _, hx_ne, hx_wt, hx_E, hx_span, hx_le, _⟩ :=
      (hT_amb_simp j).exists_unique_hw
    have hν_dom : soEvenDominant r ν :=
      SoEvenMod.hw_dominant_of_small_t (T_amb j).toSubMod ht0 ht_small_GL hx_ne hx_wt hx_E
    let v : TensorWordIdx (G :: L) → ℂ := tensorWordEquiv hr2 t ht (G :: L) x.1
    have hv_mem : v ∈ tensorMinSub G U := by
      have hxW : x.1 ∈ W_sub.toSubmodule := by
        rcases x.2 with ⟨y, _, hy⟩; rw [← hy]; exact y.2
      exact (mem_toWordSoEvenSubmod_iff (G :: L) (tensorMinSub G U) _ x.1).mp hxW
    have hv_ne : v ≠ 0 := fun hz ↦ hx_ne (Subtype.ext
      ((tensorWordEquiv hr2 t ht (G :: L)).injective (hz.trans (map_zero _).symm)))
    have hv_wt : tensorWordWtProj (G :: L) ν v = v := by
      have hW := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g v) (tensorWordEquiv_wtProj hr2 t ht (G :: L) ν)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, v,
        LinearEquiv.symm_apply_apply] at hW
      dsimp only [v]
      rw [← hW]
      exact congrArg (tensorWordEquiv hr2 t ht (G :: L)) (congrArg Subtype.val hx_wt)
    have hv_E : ∀ i : Fin r, tensorWordOpEExt (G :: L) t i v = 0 := by
      intro i
      have hE := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g v)
        (tensorWordOpEExt_eq_opE (G :: L) hr2 t ht i)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, v,
        LinearEquiv.symm_apply_apply] at hE
      have hEi : (tensorWordMod hr2 t ht (G :: L)).opE i x.1 = 0 := congrArg Subtype.val (hx_E i)
      dsimp only [v]
      rw [hE, hEi, map_zero]
    obtain ⟨p₀, _, hν_eq, _, _, _⟩ :=
      pieri_hw_slice hr2 G U hv₀_span hv₀_uniq hv_mem hv_ne hv_wt hv_E
    have hν_pieri : ν ∈ pieriSet r w G :=
      mem_pieriSet_iff.mpr ⟨hν_dom, ⟨p₀, hν_eq.symm⟩⟩
    exact ⟨ν, x, hν_pieri, hx_ne, hx_wt, hx_E, hx_span, hx_le⟩
  choose ν_of x_of hν_pieri hx_ne hx_wt hx_E hx_span hx_le using hhw_j
  have hν_inj : Function.Injective ν_of := by
    intro j₁ j₂ heq
    by_contra hne
    let v₁ : TensorWordIdx (G :: L) → ℂ := tensorWordEquiv hr2 t ht (G :: L) (x_of j₁).1
    let v₂ : TensorWordIdx (G :: L) → ℂ := tensorWordEquiv hr2 t ht (G :: L) (x_of j₂).1
    have hv_in : ∀ j, tensorWordEquiv hr2 t ht (G :: L) (x_of j).1 ∈ tensorMinSub G U := by
      intro j
      have hxW : (x_of j).1 ∈ W_sub.toSubmodule := by
        rcases (x_of j).2 with ⟨y, _, hy⟩; rw [← hy]; exact y.2
      exact (mem_toWordSoEvenSubmod_iff (G :: L) (tensorMinSub G U) _ (x_of j).1).mp hxW
    have hv_wt_j : ∀ j, tensorWordWtProj (G :: L) (ν_of j)
        (tensorWordEquiv hr2 t ht (G :: L) (x_of j).1) =
        tensorWordEquiv hr2 t ht (G :: L) (x_of j).1 := by
      intro j
      have hW := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g (tensorWordEquiv hr2 t ht (G :: L) (x_of j).1))
        (tensorWordEquiv_wtProj hr2 t ht (G :: L) (ν_of j))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply] at hW
      rw [← hW]
      exact congrArg (tensorWordEquiv hr2 t ht (G :: L)) (congrArg Subtype.val (hx_wt j))
    have hv_E_j : ∀ j i, tensorWordOpEExt (G :: L) t i
        (tensorWordEquiv hr2 t ht (G :: L) (x_of j).1) = 0 := by
      intro j i
      have hE := congrArg (fun g : _ →ₗ[ℂ] _ ↦ g (tensorWordEquiv hr2 t ht (G :: L) (x_of j).1))
        (tensorWordOpEExt_eq_opE (G :: L) hr2 t ht i)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply] at hE
      have hEi : (tensorWordMod hr2 t ht (G :: L)).opE i (x_of j).1 = 0 :=
        congrArg Subtype.val (hx_E j i)
      rw [hE, hEi, map_zero]
    have hv₁_ne : v₁ ≠ 0 := fun hz ↦ hx_ne j₁ (Subtype.ext
      ((tensorWordEquiv hr2 t ht (G :: L)).injective (hz.trans (map_zero _).symm)))
    obtain ⟨a, ha⟩ := pieri_hw_collinear hr2 G U hv₀_span hv₀_uniq (hv_in j₁) (hv_in j₂) hv₁_ne
      (hv_wt_j j₁) (heq ▸ hv_wt_j j₂) (hv_E_j j₁) (hv_E_j j₂)
    have hx_col : (x_of j₂).1 = a • (x_of j₁).1 :=
      (tensorWordEquiv hr2 t ht (G :: L)).injective (by rw [map_smul]; exact ha)
    have hmem_T : ∀ j, ∃ y : W_sub.toSubmodule, y ∈ (T j).toSubmodule ∧ y.1 = (x_of j).1 := by
      intro j; rcases (x_of j).2 with ⟨y, hy, hyx⟩; exact ⟨y, hy, hyx⟩
    obtain ⟨y₁, hy₁T, hy₁x⟩ := hmem_T j₁
    obtain ⟨y₂, hy₂T, hy₂x⟩ := hmem_T j₂
    let f : Fin n → W_sub.toSubmodule := fun j ↦
      if j = j₂ then y₂ else if j = j₁ then (-a) • y₁ else 0
    have hf_mem : ∀ j, f j ∈ (T j).toSubmodule := by
      intro j; dsimp only [f]
      split_ifs with h1 h2
      · subst h1; exact hy₂T
      · subst h2; exact (T j).toSubmodule.smul_mem (-a) hy₁T
      · exact (T j).toSubmodule.zero_mem
    have hf_sum : ∑ j : Fin n, f j = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₂),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₁⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase j₂).erase j₁, f j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj1 : j ≠ j₁ := (Finset.mem_erase.mp hj).1
          have hj2 : j ≠ j₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [f, hj1, hj2]
      rw [hrest, add_zero]
      simp only [f, ↓reduceIte, hne]
      apply Subtype.ext
      change y₂.1 + (-a) • y₁.1 = 0
      rw [hy₁x, hy₂x, hx_col, neg_smul, add_neg_cancel]
    have h0 := hT_dec.2 f hf_mem hf_sum j₂
    simp only [f, ↓reduceIte] at h0
    exact hx_ne j₂ (Subtype.ext (by rw [← hy₂x, h0]; rfl))
  let V : SoEvenWt r → Submodule ℂ (TensorWordIdx (G :: L) → ℂ) := fun ν ↦
    if h : ∃ j : Fin n, ν_of j = ν then ofWordSoEvenSubmod (T_amb h.choose) else ⊥
  refine ⟨V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ν v hv
    dsimp only [V] at hv
    split_ifs at hv with hex
    · rcases hv with ⟨x, ⟨y, _, rfl⟩, rfl⟩
      exact (mem_toWordSoEvenSubmod_iff (G :: L) (tensorMinSub G U) _ y.1).mp y.2
    · rw [Submodule.mem_bot] at hv; rw [hv]; exact (tensorMinSub G U).zero_mem
  · intro ν _ c v hv
    dsimp only [V] at hv
    split_ifs at hv with hex
    · have hν_eq : ν_of hex.choose = ν := hex.choose_spec
      rw [← hν_eq]
      exact c.simple_submod_apply (T_amb hex.choose) (hT_amb_simp hex.choose)
        (hx_ne hex.choose) (hx_wt hex.choose) (hx_E hex.choose) hv
    · rw [Submodule.mem_bot] at hv; rw [hv, map_zero, smul_zero]
  · intro v hv
    let y : W_sub.toSubmodule := ⟨(tensorWordEquiv hr2 t ht (G :: L)).symm v, ⟨v, hv, rfl⟩⟩
    obtain ⟨g, hg_mem, hg_sum⟩ := hT_dec.1 y
    let f : SoEvenWt r → (TensorWordIdx (G :: L) → ℂ) := fun ν ↦
      if h : ∃ j : Fin n, ν_of j = ν then
        tensorWordEquiv hr2 t ht (G :: L) (g h.choose).1
      else 0
    refine ⟨f, fun ν _ ↦ ?_, ?_⟩
    · dsimp only [f, V]
      split_ifs with hex
      · exact ⟨(g hex.choose).1, ⟨g hex.choose, hg_mem hex.choose, rfl⟩, rfl⟩
      · exact Submodule.zero_mem _
    · have hv_eq : v = ∑ j : Fin n, tensorWordEquiv hr2 t ht (G :: L) (g j).1 := by
        have hval : (tensorWordEquiv hr2 t ht (G :: L)).symm v = ∑ j : Fin n, (g j).1 :=
          (congrArg W_sub.toSubmodule.subtype hg_sum).trans
            (map_sum W_sub.toSubmodule.subtype g Finset.univ)
        have h1 := congrArg (tensorWordEquiv hr2 t ht (G :: L)) hval
        rw [LinearEquiv.apply_symm_apply, map_sum] at h1
        exact h1
      rw [hv_eq]
      have himg : Finset.univ.image ν_of ⊆ pieriSet r w G := by
        intro ν hν; rcases Finset.mem_image.mp hν with ⟨j, _, rfl⟩; exact hν_pieri j
      symm
      rw [← Finset.sum_subset himg (fun ν _ hnot ↦ by
            have hnex : ¬ ∃ j : Fin n, ν_of j = ν := by
              rintro ⟨j, rfl⟩; exact hnot (Finset.mem_image_of_mem _ (Finset.mem_univ j))
            simp only [f, hnex, ↓reduceDIte]),
        Finset.sum_image (fun j₁ _ j₂ _ h ↦ hν_inj h)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hex : ∃ j' : Fin n, ν_of j' = ν_of j := ⟨j, rfl⟩
      simp only [f, hex, ↓reduceDIte]
      rw [hν_inj hex.choose_spec]
  · intro ν _
    by_cases hex : ∃ j : Fin n, ν_of j = ν
    · have hVeq : V ν = ofWordSoEvenSubmod (T_amb hex.choose) := by
        dsimp only [V]; split_ifs; rfl
      rw [hVeq, wtSpace_finrank_eq_of_submod (T_amb hex.choose) ν]
      let j := hex.choose
      have hν_eq : ν_of j = ν := hex.choose_spec
      have hfin_eq : Module.finrank ℂ (LinearMap.range ((T_amb j).toSubMod.wtProj ν)) =
          Module.finrank ℂ (LinearMap.range ((T_amb j).toSubMod.wtProj (ν_of j))) := by
        rw [hν_eq]
      rw [hfin_eq]
      let xj : (T_amb j).toSubMod.carrier := x_of j
      have hle_span : LinearMap.range ((T_amb j).toSubMod.wtProj (ν_of j)) ≤
          Submodule.span ℂ ({xj} : Set (T_amb j).toSubMod.carrier) := by
        rintro y ⟨z, rfl⟩
        have hy_wt : (T_amb j).toSubMod.wtProj (ν_of j) ((T_amb j).toSubMod.wtProj (ν_of j) z) =
            (T_amb j).toSubMod.wtProj (ν_of j) z :=
          congrArg (fun g : _ →ₗ[ℂ] _ ↦ g z) ((T_amb j).toSubMod.wtProj_idem (ν_of j))
        obtain ⟨c, hc⟩ := hx_span j _ hy_wt
        rw [hc]
        exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
      exact (Submodule.finrank_mono hle_span).trans (finrank_span_singleton (hx_ne j)).le
    · have hVeq : V ν = ⊥ := by dsimp only [V]; split_ifs; rfl
      rw [hVeq, bot_inf_eq, finrank_bot]
      exact Nat.zero_le 1
  · intro ν _ hfin0
    by_cases hex : ∃ j : Fin n, ν_of j = ν
    · exfalso
      have hVeq : V ν = ofWordSoEvenSubmod (T_amb hex.choose) := by
        dsimp only [V]; split_ifs; rfl
      rw [hVeq, wtSpace_finrank_eq_of_submod (T_amb hex.choose) ν] at hfin0
      have hν_eq : ν_of hex.choose = ν := hex.choose_spec
      have hfin0' : Module.finrank ℂ
          (LinearMap.range ((T_amb hex.choose).toSubMod.wtProj (ν_of hex.choose))) = 0 := by
        rwa [hν_eq]
      have hb := Submodule.finrank_eq_zero.mp hfin0'
      let xj : (T_amb hex.choose).toSubMod.carrier := x_of hex.choose
      have hmem : xj ∈ LinearMap.range ((T_amb hex.choose).toSubMod.wtProj
          (ν_of hex.choose)) := ⟨xj, hx_wt hex.choose⟩
      rw [hb, Submodule.mem_bot] at hmem
      exact hx_ne hex.choose hmem
    · dsimp only [V]; split_ifs; rfl
  · intro ν _ μ hfin
    by_cases hex : ∃ j : Fin n, ν_of j = ν
    · have hVeq : V ν = ofWordSoEvenSubmod (T_amb hex.choose) := by
        dsimp only [V]; split_ifs; rfl
      rw [hVeq, wtSpace_finrank_eq_of_submod (T_amb hex.choose) μ] at hfin
      have hne : LinearMap.range ((T_amb hex.choose).toSubMod.wtProj μ) ≠ ⊥ :=
        fun hb ↦ hfin (by rw [hb, finrank_bot])
      obtain ⟨y, ⟨z, rfl⟩, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hy_wt : (T_amb hex.choose).toSubMod.wtProj μ
          ((T_amb hex.choose).toSubMod.wtProj μ z) =
          (T_amb hex.choose).toSubMod.wtProj μ z :=
        congrArg (fun g : _ →ₗ[ℂ] _ ↦ g z) ((T_amb hex.choose).toSubMod.wtProj_idem μ)
      obtain ⟨c, hc⟩ := hx_le hex.choose μ _ hy_wt hy_ne
      refine ⟨c, ?_⟩
      rw [← hex.choose_spec, hc, sub_sub_cancel]
    · have hVeq : V ν = ⊥ := by dsimp only [V]; split_ifs; rfl
      rw [hVeq, bot_inf_eq, finrank_bot] at hfin
      exact (hfin rfl).elim

/-- **Rational Pieri splitting theorem**: given a `WordIdemFamily` `F` for a dominant weight `w`
on `S = Set.Ioc 0 b` ($0 < b < 1$), a minuscule generator `G`, and a finite tuple of central
operators `ops` separating all distinct weights in `pieriSet r w G` on `S`, the tensor product
`G ⊗ F` splits rationally across all of `S` into pairwise orthogonal `WordIdemFamily` summands
on `G :: F.word` indexed by `ν ∈ pieriSet r w G`, summing to `kroneckerMap id (F.proj t)`. -/
theorem pieriSplit {r : ℕ} (hr : 4 ≤ r) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {L : List (MinusculeRep r)} {w : SoEvenWt r} {hw : soEvenDominant r w}
    (F : WordIdemFamily hr (Set.Ioc 0 b) L w hw) (G : MinusculeRep r)
    {m : ℕ} (ops : Fin m → WordCentralOp r)
    (hsep : ∀ ν₁ ∈ pieriSet r w G, ∀ ν₂ ∈ pieriSet r w G, ν₁ ≠ ν₂ →
      ∀ t ∈ Set.Ioc 0 b, ∃ j : Fin m, (ops j).ev ν₁ t ≠ (ops j).ev ν₂ t) :
    ∃ fam : ∀ (ν : SoEvenWt r) (hν : ν ∈ pieriSet r w G),
        WordIdemFamily hr (Set.Ioc 0 b) (G :: L) ν (mem_pieriSet_iff.mp hν).1,
      (∀ t ∈ Set.Ioc 0 b, ∀ ν₁ (h₁ : ν₁ ∈ pieriSet r w G) ν₂ (h₂ : ν₂ ∈ pieriSet r w G),
        ν₁ ≠ ν₂ → (fam ν₁ h₁).proj t ∘ₗ (fam ν₂ h₂).proj t = 0) ∧
      (∀ t ∈ Set.Ioc 0 b,
        ∑ ν ∈ (pieriSet r w G).attach, (fam ν.1 ν.2).proj t =
          kroneckerMap (LinearMap.id : (G.idx → ℂ) →ₗ[ℂ] _) (F.proj t)) := by
  classical
  let S : Set ℝ := Set.Ioc 0 b
  let l : List (SoEvenWt r) := (pieriSet r w G).toList
  let op : Fin m → ℝ → (TensorWordIdx (G :: L) → ℂ) →ₗ[ℂ] (TensorWordIdx (G :: L) → ℂ) :=
    fun j ↦ (ops j).op (G :: L)
  let ev : SoEvenWt r → Fin m → ℝ → ℂ := fun ν j ↦ (ops j).ev ν
  let K : ℝ → (TensorWordIdx (G :: L) → ℂ) →ₗ[ℂ] (TensorWordIdx (G :: L) → ℂ) :=
    fun t ↦ kroneckerMap (LinearMap.id : (G.idx → ℂ) →ₗ[ℂ] _) (F.proj t)
  let Q : SoEvenWt r → ℝ → (TensorWordIdx (G :: L) → ℂ) →ₗ[ℂ] (TensorWordIdx (G :: L) → ℂ) :=
    fun ν t ↦ jointProjList op ev ν l t ∘ₗ K t
  have hK_rat : IsRationalPiFamily S K :=
    isRationalPiFamily_kronecker (isRationalPiFamily_const S LinearMap.id) F.isRational
  have hQ_rat : ∀ ν ∈ pieriSet r w G, IsRationalPiFamily S (Q ν) := fun ν hν ↦
    isRationalPiFamily_comp
      (isRationalPiFamily_jointProjList (fun j ↦ (ops j).isLaurent_op (G :: L))
        (fun u j ↦ (ops j).isLaurent_ev u) ν l
        (fun u hu hune t htS ↦ hsep ν hν u (Finset.mem_toList.mp hu) hune.symm t htS))
      hK_rat
  have hK_comm_wt : ∀ t ∈ S, ∀ μ : SoEvenWt r,
      tensorWordWtProj (G :: L) μ ∘ₗ K t = K t ∘ₗ tensorWordWtProj (G :: L) μ := by
    intro t htS μ
    have ht : qDiff t ≠ 0 := qDiff_ne_zero_of_Ioo htS.1 (lt_of_le_of_lt htS.2 hb1)
    have hKeq : K t = toWordMap (L₁ := (G :: L)) (L₂ := (G :: L))
        (𝟙 (G.toSoEvenMod (by omega) t ht) ⊗ₘ F.toEndHom htS ht) := by
      rw [toWordMap_id_tensorHom, F.toWordMap_toEndHom htS ht]
    rw [hKeq]; exact toWordMap_comm_wtProj _ μ
  have hK_comm_E : ∀ t ∈ S, ∀ i : Fin r,
      tensorWordOpEExt (G :: L) t i ∘ₗ K t = K t ∘ₗ tensorWordOpEExt (G :: L) t i := by
    intro t htS i
    have ht : qDiff t ≠ 0 := qDiff_ne_zero_of_Ioo htS.1 (lt_of_le_of_lt htS.2 hb1)
    have hKeq : K t = toWordMap (L₁ := (G :: L)) (L₂ := (G :: L))
        (𝟙 (G.toSoEvenMod (by omega) t ht) ⊗ₘ F.toEndHom htS ht) := by
      rw [toWordMap_id_tensorHom, F.toWordMap_toEndHom htS ht]
    rw [hKeq]; exact toWordMap_comm_opE _ i
  have hK_comm_F : ∀ t ∈ S, ∀ i : Fin r,
      tensorWordOpFExt (G :: L) t i ∘ₗ K t = K t ∘ₗ tensorWordOpFExt (G :: L) t i := by
    intro t htS i
    have ht : qDiff t ≠ 0 := qDiff_ne_zero_of_Ioo htS.1 (lt_of_le_of_lt htS.2 hb1)
    have hKeq : K t = toWordMap (L₁ := (G :: L)) (L₂ := (G :: L))
        (𝟙 (G.toSoEvenMod (by omega) t ht) ⊗ₘ F.toEndHom htS ht) := by
      rw [toWordMap_id_tensorHom, F.toWordMap_toEndHom htS ht]
    rw [hKeq]; exact toWordMap_comm_opF _ i
  have hQ_comm_wt : ∀ ν, ∀ t ∈ S, ∀ μ : SoEvenWt r,
      tensorWordWtProj (G :: L) μ ∘ₗ Q ν t = Q ν t ∘ₗ tensorWordWtProj (G :: L) μ := by
    intro ν t htS μ
    have ht : qDiff t ≠ 0 := qDiff_ne_zero_of_Ioo htS.1 (lt_of_le_of_lt htS.2 hb1)
    rw [← LinearMap.comp_assoc,
      jointProjList_comm op ev ν l t (tensorWordWtProj (G :: L) μ)
        (fun j ↦ (ops j).comm_wtProj (by omega) (G :: L) ht μ),
      LinearMap.comp_assoc, hK_comm_wt t htS μ, ← LinearMap.comp_assoc]
  have hQ_comm_E : ∀ ν, ∀ t ∈ S, ∀ i : Fin r,
      tensorWordOpEExt (G :: L) t i ∘ₗ Q ν t = Q ν t ∘ₗ tensorWordOpEExt (G :: L) t i := by
    intro ν t htS i
    have ht : qDiff t ≠ 0 := qDiff_ne_zero_of_Ioo htS.1 (lt_of_le_of_lt htS.2 hb1)
    rw [← LinearMap.comp_assoc,
      jointProjList_comm op ev ν l t (tensorWordOpEExt (G :: L) t i)
        (fun j ↦ (ops j).comm_opE (by omega) (G :: L) ht i),
      LinearMap.comp_assoc, hK_comm_E t htS i, ← LinearMap.comp_assoc]
  have hQ_comm_F : ∀ ν, ∀ t ∈ S, ∀ i : Fin r,
      tensorWordOpFExt (G :: L) t i ∘ₗ Q ν t = Q ν t ∘ₗ tensorWordOpFExt (G :: L) t i := by
    intro ν t htS i
    have ht : qDiff t ≠ 0 := qDiff_ne_zero_of_Ioo htS.1 (lt_of_le_of_lt htS.2 hb1)
    rw [← LinearMap.comp_assoc,
      jointProjList_comm op ev ν l t (tensorWordOpFExt (G :: L) t i)
        (fun j ↦ (ops j).comm_opF (by omega) (G :: L) ht i),
      LinearMap.comp_assoc, hK_comm_F t htS i, ← LinearMap.comp_assoc]
  let bL := SoEvenMod.wtSuppSmallTBound (Finset.univ.image (tensorWordWt L))
  let bGL := SoEvenMod.wtSuppSmallTBound (Finset.univ.image (tensorWordWt (G :: L)))
  let δ : ℝ := min b (min bL bGL)
  have hδ_pos : 0 < δ :=
    lt_min hb0 (lt_min (SoEvenMod.wtSuppSmallTBound_pos _) (SoEvenMod.wtSuppSmallTBound_pos _))
  have hδ_sub : Set.Ioo 0 δ ⊆ S := fun t ht ↦
    ⟨ht.1, le_trans ht.2.le (min_le_left _ _)⟩
  have hsmall_props : ∀ t ∈ Set.Ioo 0 δ,
      (∀ ν ∈ pieriSet r w G, Q ν t ∘ₗ Q ν t = Q ν t) ∧
      (∀ ν₁ ∈ pieriSet r w G, ∀ ν₂ ∈ pieriSet r w G, ν₁ ≠ ν₂ → Q ν₁ t ∘ₗ Q ν₂ t = 0) ∧
      (∑ ν ∈ pieriSet r w G, Q ν t = K t) ∧
      (∀ ν ∈ pieriSet r w G, twistWordExt (G :: L) t ∘ₗ Q ν t = twistVal r ν t • Q ν t) ∧
      (∀ ν ∈ pieriSet r w G, ∀ H : MinusculeRep r,
        centralWordExt (G :: L) H t ∘ₗ Q ν t = centralChar r H ν t • Q ν t) ∧
      (∀ ν ∈ pieriSet r w G,
        Module.finrank ℂ (LinearMap.range (Q ν t) ⊓ LinearMap.range (tensorWordWtProj (G :: L) ν) :
          Submodule ℂ (TensorWordIdx (G :: L) → ℂ)) ≤ 1) ∧
      (∀ ν ∈ pieriSet r w G,
        Module.finrank ℂ (LinearMap.range (Q ν t) ⊓ LinearMap.range (tensorWordWtProj (G :: L) ν) :
          Submodule ℂ (TensorWordIdx (G :: L) → ℂ)) = 0 → LinearMap.range (Q ν t) = ⊥) ∧
      (∀ ν ∈ pieriSet r w G, ∀ μ : SoEvenWt r,
        Module.finrank ℂ (LinearMap.range (Q ν t) ⊓ LinearMap.range (tensorWordWtProj (G :: L) μ) :
          Submodule ℂ (TensorWordIdx (G :: L) → ℂ)) ≠ 0 →
        ∃ c : Fin r → ℕ, ν - μ = degWt r c) := by
    intro t ht_ioo
    have htS : t ∈ S := hδ_sub ht_ioo
    have ht : qDiff t ≠ 0 := qDiff_ne_zero_of_Ioo htS.1 (lt_of_le_of_lt htS.2 hb1)
    have hsm_L : t < SoEvenMod.wtSuppSmallTBound (tensorWordMod (by omega) t ht L).wtSupp := by
      rw [tensorWordMod_wtSupp]
      exact lt_of_lt_of_le ht_ioo.2 ((min_le_right _ _).trans (min_le_left _ _))
    have hsm_GL :
        t < SoEvenMod.wtSuppSmallTBound (tensorWordMod (by omega) t ht (G :: L)).wtSupp := by
      rw [tensorWordMod_wtSupp]
      exact lt_of_lt_of_le ht_ioo.2 ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨V, hV_sub, hV_op, hV_span, hV_top_le, hV_bot, hV_supp⟩ :=
      small_t_pieri_submod_decomp hr G w hw htS.1 ht hsm_L hsm_GL
        (LinearMap.range (F.proj t)) (F.isWordSubmodAt htS) (F.wtSpace_finrank t htS)
        (by rintro _ ⟨u, rfl⟩; exact congrArg (fun g : _ →ₗ[ℂ] _ ↦ g u) (F.twist_eq t htS))
    have hK_range : tensorMinSub G (LinearMap.range (F.proj t)) = LinearMap.range (K t) :=
      tensorMinSub_range_kronecker G (F.proj t) (F.idem t htS)
    have hK_idem : K t ∘ₗ K t = K t := by
      rw [kroneckerMap_comp, LinearMap.comp_id, F.idem t htS]
    have hK_fix : ∀ v ∈ tensorMinSub G (LinearMap.range (F.proj t)), K t v = v := by
      intro v hv
      rw [hK_range] at hv
      rcases hv with ⟨u, rfl⟩
      exact congrArg (fun g : _ →ₗ[ℂ] _ ↦ g u) hK_idem
    have hQ_same : ∀ ν ∈ pieriSet r w G, ∀ v ∈ V ν, Q ν t v = v := by
      intro ν hν v hv
      have hKv : K t v = v := hK_fix v (hV_sub ν hv)
      rw [LinearMap.comp_apply, hKv]
      exact jointProjList_apply_same op ev ν l t v
        (fun j ↦ hV_op ν hν (ops j) v hv)
        (fun u hu hune ↦ hsep ν hν u (Finset.mem_toList.mp hu) hune.symm t htS)
    have hQ_other : ∀ ν₁ ∈ pieriSet r w G, ∀ ν₂ ∈ pieriSet r w G, ν₁ ≠ ν₂ →
        ∀ v ∈ V ν₂, Q ν₁ t v = 0 := by
      intro ν₁ _ ν₂ hν₂ hne v hv
      have hKv : K t v = v := hK_fix v (hV_sub ν₂ hv)
      rw [LinearMap.comp_apply, hKv]
      exact jointProjList_apply_other op ev ν₁ l t ν₂ (Finset.mem_toList.mpr hν₂) hne.symm v
        (fun j ↦ hV_op ν₂ hν₂ (ops j) v hv)
    have hQ_mem : ∀ ν ∈ pieriSet r w G, ∀ x, Q ν t x ∈ V ν := by
      intro ν hν x
      have hKx : K t x ∈ tensorMinSub G (LinearMap.range (F.proj t)) := by
        rw [hK_range]; exact ⟨x, rfl⟩
      obtain ⟨f, hf_mem, hf_sum⟩ := hV_span (K t x) hKx
      have hQx : Q ν t x = f ν := by
        change jointProjList op ev ν l t (K t x) = f ν
        rw [hf_sum, map_sum, Finset.sum_eq_single ν]
        · exact jointProjList_apply_same op ev ν l t (f ν)
            (fun j ↦ hV_op ν hν (ops j) (f ν) (hf_mem ν hν))
            (fun u hu hune ↦ hsep ν hν u (Finset.mem_toList.mp hu) hune.symm t htS)
        · intro u hu hune
          exact jointProjList_apply_other op ev ν l t u (Finset.mem_toList.mpr hu) hune (f u)
            (fun j ↦ hV_op u hu (ops j) (f u) (hf_mem u hu))
        · intro hnot; exact (hnot hν).elim
      rw [hQx]; exact hf_mem ν hν
    have hQ_range_eq : ∀ ν ∈ pieriSet r w G, LinearMap.range (Q ν t) = V ν := by
      intro ν hν; ext v
      constructor
      · rintro ⟨x, rfl⟩; exact hQ_mem ν hν x
      · intro hv; exact ⟨v, hQ_same ν hν v hv⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ν hν; apply LinearMap.ext; intro x
      rw [LinearMap.comp_apply]; exact hQ_same ν hν _ (hQ_mem ν hν x)
    · intro ν₁ h₁ ν₂ h₂ hne; apply LinearMap.ext; intro x
      rw [LinearMap.comp_apply, LinearMap.zero_apply]
      exact hQ_other ν₁ h₁ ν₂ h₂ hne _ (hQ_mem ν₂ h₂ x)
    · apply LinearMap.ext; intro x
      rw [LinearMap.sum_apply]
      have hKx : K t x ∈ tensorMinSub G (LinearMap.range (F.proj t)) := by
        rw [hK_range]; exact ⟨x, rfl⟩
      obtain ⟨f, hf_mem, hf_sum⟩ := hV_span (K t x) hKx
      rw [hf_sum]
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      change jointProjList op ev ν l t (K t x) = f ν
      rw [hf_sum, map_sum, Finset.sum_eq_single ν]
      · exact jointProjList_apply_same op ev ν l t (f ν)
          (fun j ↦ hV_op ν hν (ops j) (f ν) (hf_mem ν hν))
          (fun u hu hune ↦ hsep ν hν u (Finset.mem_toList.mp hu) hune.symm t htS)
      · intro u hu hune
        exact jointProjList_apply_other op ev ν l t u (Finset.mem_toList.mpr hu) hune (f u)
          (fun j ↦ hV_op u hu (ops j) (f u) (hf_mem u hu))
      · intro hnot; exact (hnot hν).elim
    · intro ν hν; apply LinearMap.ext; intro x
      rw [LinearMap.comp_apply, LinearMap.smul_apply]
      have h := hV_op ν hν .twist (Q ν t x) (hQ_mem ν hν x)
      dsimp only [WordCentralOp.op, WordCentralOp.ev] at h
      exact h
    · intro ν hν H; apply LinearMap.ext; intro x
      rw [LinearMap.comp_apply, LinearMap.smul_apply]
      have h := hV_op ν hν (.central H) (Q ν t x) (hQ_mem ν hν x)
      dsimp only [WordCentralOp.op, WordCentralOp.ev] at h
      exact h
    · intro ν hν; rw [hQ_range_eq ν hν]; exact hV_top_le ν hν
    · intro ν hν; rw [hQ_range_eq ν hν]; exact hV_bot ν hν
    · intro ν hν μ; rw [hQ_range_eq ν hν]; exact hV_supp ν hν μ
  have hQ_idem : ∀ ν ∈ pieriSet r w G, ∀ t ∈ S, Q ν t ∘ₗ Q ν t = Q ν t := fun ν hν ↦
    isRationalPiFamily_eq_of_eq_on_Ioo
      (isRationalPiFamily_comp (hQ_rat ν hν) (hQ_rat ν hν)) (hQ_rat ν hν) hδ_pos hδ_sub
      (fun t ht ↦ (hsmall_props t ht).1 ν hν)
  have hQ_orth : ∀ ν₁ ∈ pieriSet r w G, ∀ ν₂ ∈ pieriSet r w G, ν₁ ≠ ν₂ →
      ∀ t ∈ S, Q ν₁ t ∘ₗ Q ν₂ t = 0 := fun ν₁ h₁ ν₂ h₂ hne ↦
    isRationalPiFamily_eq_of_eq_on_Ioo
      (isRationalPiFamily_comp (hQ_rat ν₁ h₁) (hQ_rat ν₂ h₂))
      (isRationalPiFamily_const S 0) hδ_pos hδ_sub
      (fun t ht ↦ (hsmall_props t ht).2.1 ν₁ h₁ ν₂ h₂ hne)
  have hQ_sum : ∀ t ∈ S, ∑ ν ∈ pieriSet r w G, Q ν t = K t :=
    isRationalPiFamily_eq_of_eq_on_Ioo
      (isRationalPiFamily_sum (pieriSet r w G) Q hQ_rat) hK_rat hδ_pos hδ_sub
      (fun t ht ↦ (hsmall_props t ht).2.2.1)
  have hQ_twist : ∀ ν ∈ pieriSet r w G, ∀ t ∈ S,
      twistWordExt (G :: L) t ∘ₗ Q ν t = twistVal r ν t • Q ν t := fun ν hν ↦
    isRationalPiFamily_eq_of_eq_on_Ioo
      (isRationalPiFamily_comp ((isLaurentPiFamily_twistWordExt (G :: L)).toRational S)
        (hQ_rat ν hν))
      (isRationalPiFamily_smul ((isLaurentQZeta_twistVal r ν).toRational S) (hQ_rat ν hν))
      hδ_pos hδ_sub (fun t ht ↦ (hsmall_props t ht).2.2.2.1 ν hν)
  have hQ_central : ∀ ν ∈ pieriSet r w G, ∀ H : MinusculeRep r, ∀ t ∈ S,
      centralWordExt (G :: L) H t ∘ₗ Q ν t = centralChar r H ν t • Q ν t := fun ν hν H ↦
    isRationalPiFamily_eq_of_eq_on_Ioo
      (isRationalPiFamily_comp ((isLaurentPiFamily_centralWordExt (G :: L) H).toRational S)
        (hQ_rat ν hν))
      (isRationalPiFamily_smul ((isLaurentQZeta_centralChar r H ν).toRational S) (hQ_rat ν hν))
      hδ_pos hδ_sub (fun t ht ↦ (hsmall_props t ht).2.2.2.2.1 ν hν H)
  let t₀ : ℝ := δ / 2
  have ht₀_ioo : t₀ ∈ Set.Ioo 0 δ := ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩
  have ht₀_S : t₀ ∈ S := hδ_sub ht₀_ioo
  let d : SoEvenWt r → SoEvenWt r → ℕ := fun ν μ ↦
    Module.finrank ℂ (LinearMap.range (Q ν t₀) ⊓ LinearMap.range (tensorWordWtProj (G :: L) μ) :
      Submodule ℂ (TensorWordIdx (G :: L) → ℂ))
  have hd_const : ∀ ν ∈ pieriSet r w G, ∀ t ∈ S, ∀ μ : SoEvenWt r,
      Module.finrank ℂ (LinearMap.range (Q ν t) ⊓ LinearMap.range (tensorWordWtProj (G :: L) μ) :
        Submodule ℂ (TensorWordIdx (G :: L) → ℂ)) = d ν μ := fun ν hν t htS μ ↦
    finrank_range_const_on_Ioc (G :: L) (hQ_rat ν hν) (hQ_idem ν hν) μ
      (fun s hs ↦ hQ_comm_wt ν s hs μ) htS ht₀_S
  have hd_mult : ∀ ν (hν : ν ∈ pieriSet r w G) (μ : SoEvenWt r),
      d ν μ = d ν ν * classicalChar r hr ν (mem_pieriSet_iff.mp hν).1 μ := by
    intro ν hν μ
    have hle1 : d ν ν ≤ 1 := (hsmall_props t₀ ht₀_ioo).2.2.2.2.2.1 ν hν
    by_cases h0 : d ν ν = 0
    · have hbot : LinearMap.range (Q ν t₀) = ⊥ :=
        (hsmall_props t₀ ht₀_ioo).2.2.2.2.2.2.1 ν hν h0
      rw [h0, zero_mul]
      dsimp only [d]
      rw [hbot, bot_inf_eq, finrank_bot]
    · have h1 : d ν ν = 1 := by omega
      rw [h1, one_mul]
      let seq : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
      have hseq_pos : ∀ n, 0 < seq n := fun n ↦ div_pos hδ_pos (by positivity)
      have hseq_S : ∀ n, seq n ∈ S := fun n ↦ by
        refine hδ_sub ⟨hseq_pos n, ?_⟩
        exact div_lt_self hδ_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
        simpa [seq] using tendsto_const_nhds.div_atTop h1
      have hU_sub : ∀ n, isWordSubmodAt (G :: L) (seq n) (LinearMap.range (Q ν (seq n))) := fun n ↦
        ⟨fun u _ ↦ by
            rintro ⟨v, rfl⟩
            exact ⟨tensorWordWtProj (G :: L) u v,
              (congrArg (fun g : _ →ₗ[ℂ] _ ↦ g v) (hQ_comm_wt ν (seq n) (hseq_S n) u)).symm⟩,
          fun i _ ↦ by
            rintro ⟨v, rfl⟩
            exact ⟨tensorWordOpEExt (G :: L) (seq n) i v,
              (congrArg (fun g : _ →ₗ[ℂ] _ ↦ g v) (hQ_comm_E ν (seq n) (hseq_S n) i)).symm⟩,
          fun i _ ↦ by
            rintro ⟨v, rfl⟩
            exact ⟨tensorWordOpFExt (G :: L) (seq n) i v,
              (congrArg (fun g : _ →ₗ[ℂ] _ ↦ g v) (hQ_comm_F ν (seq n) (hseq_S n) i)).symm⟩⟩
      have hU_tw : ∀ n, ∀ v ∈ LinearMap.range (Q ν (seq n)),
          twistWordExt (G :: L) (seq n) v = twistVal r ν (seq n) • v := by
        intro n v hv; rcases hv with ⟨u, rfl⟩
        exact congrArg (fun g : _ →ₗ[ℂ] _ ↦ g u) (hQ_twist ν hν (seq n) (hseq_S n))
      exact limit_submod_char_eq hr (G :: L) ν (mem_pieriSet_iff.mp hν).1 seq hseq_pos hseq_tend
        (fun n ↦ LinearMap.range (Q ν (seq n))) hU_sub hU_tw (d ν)
        (fun n u ↦ hd_const ν hν (seq n) (hseq_S n) u) h1
        (fun u hu ↦ (hsmall_props t₀ ht₀_ioo).2.2.2.2.2.2.2 ν hν u hu) μ
  have hd_sum : ∀ μ : SoEvenWt r,
      ∑ ν ∈ pieriSet r w G, d ν μ =
        ∑ ν ∈ (pieriSet r w G).attach,
          classicalChar r hr ν.1 (mem_pieriSet_iff.mp ν.2).1 μ := by
    intro μ
    have hK_idem : K t₀ ∘ₗ K t₀ = K t₀ := by
      rw [kroneckerMap_comp, LinearMap.comp_id, F.idem t₀ ht₀_S]
    have htr_eq : (∑ ν ∈ pieriSet r w G, (d ν μ : ℂ)) =
        (Module.finrank ℂ (LinearMap.range (K t₀) ⊓ LinearMap.range (tensorWordWtProj (G :: L) μ) :
          Submodule ℂ (TensorWordIdx (G :: L) → ℂ)) : ℂ) := by
      rw [finrank_range_inf_eq_trace (tensorWordWtProj_idem (G :: L) μ) hK_idem
            (hK_comm_wt t₀ ht₀_S μ),
        ← hQ_sum t₀ ht₀_S]
      have hsum_tr : ∀ ν ∈ pieriSet r w G, (d ν μ : ℂ) =
          ∑ p : TensorWordIdx (G :: L), (tensorWordWtProj (G :: L) μ ∘ₗ Q ν t₀) (Pi.single p 1) p :=
        fun ν hν ↦ finrank_range_inf_eq_trace (tensorWordWtProj_idem (G :: L) μ)
          (hQ_idem ν hν t₀ ht₀_S) (hQ_comm_wt ν t₀ ht₀_S μ)
      rw [Finset.sum_congr rfl hsum_tr, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, Finset.sum_apply]
    have hnat_eq : ∑ ν ∈ pieriSet r w G, d ν μ =
        Module.finrank ℂ (LinearMap.range (K t₀) ⊓ LinearMap.range (tensorWordWtProj (G :: L) μ) :
          Submodule ℂ (TensorWordIdx (G :: L) → ℂ)) := by
      exact_mod_cast htr_eq
    rw [hnat_eq, ← tensorMinSub_range_kronecker G (F.proj t₀) (F.idem t₀ ht₀_S),
      tensorMinSub_wtSpace_finrank]
    have hFchar : ∀ p : G.idx, Module.finrank ℂ (LinearMap.range (F.proj t₀) ⊓
        LinearMap.range (tensorWordWtProj L (μ - G.wt p)) :
        Submodule ℂ (TensorWordIdx L → ℂ)) = classicalChar r hr w hw (μ - G.wt p) :=
      fun p ↦ F.wtSpace_finrank t₀ ht₀_S (μ - G.wt p)
    simp_rw [hFchar]
    exact classical_pieri_char hr w hw G μ
  have hd_top_one : ∀ ν ∈ pieriSet r w G, d ν ν = 1 := by
    intro ν₀ hν₀
    have hsum := hd_sum ν₀
    rw [← Finset.sum_attach (pieriSet r w G) (fun ν ↦ d ν ν₀)] at hsum
    have hle_each : ∀ ν ∈ (pieriSet r w G).attach,
        d ν.1 ν₀ ≤ classicalChar r hr ν.1 (mem_pieriSet_iff.mp ν.2).1 ν₀ := by
      intro ν _
      rw [hd_mult ν.1 ν.2 ν₀]
      calc d ν.1 ν.1 * classicalChar r hr ν.1 (mem_pieriSet_iff.mp ν.2).1 ν₀
          ≤ 1 * classicalChar r hr ν.1 (mem_pieriSet_iff.mp ν.2).1 ν₀ :=
            Nat.mul_le_mul_right _ ((hsmall_props t₀ ht₀_ioo).2.2.2.2.2.1 ν.1 ν.2)
        _ = classicalChar r hr ν.1 (mem_pieriSet_iff.mp ν.2).1 ν₀ := one_mul _
    have hall_eq := (Finset.sum_eq_sum_iff_of_le hle_each).mp hsum
    have heq0 := hall_eq ⟨ν₀, hν₀⟩ (Finset.mem_attach _ _)
    rw [classicalChar_self hr ν₀ (mem_pieriSet_iff.mp hν₀).1] at heq0
    exact heq0
  have hd_exact : ∀ ν (hν : ν ∈ pieriSet r w G) (μ : SoEvenWt r),
      d ν μ = classicalChar r hr ν (mem_pieriSet_iff.mp hν).1 μ := by
    intro ν hν μ
    rw [hd_mult ν hν μ, hd_top_one ν hν, one_mul]
  let fam : ∀ (ν : SoEvenWt r) (hν : ν ∈ pieriSet r w G),
      WordIdemFamily hr S (G :: L) ν (mem_pieriSet_iff.mp hν).1 := fun ν hν ↦
    { proj := Q ν
      isRational := hQ_rat ν hν
      idem := hQ_idem ν hν
      comm_wtProj := hQ_comm_wt ν
      comm_opE := hQ_comm_E ν
      comm_opF := hQ_comm_F ν
      twist_eq := hQ_twist ν hν
      central_eq := fun t htS H ↦ hQ_central ν hν H t htS
      wtSpace_finrank := fun t htS μ ↦ (hd_const ν hν t htS μ).trans (hd_exact ν hν μ) }
  refine ⟨fam, fun t htS ν₁ h₁ ν₂ h₂ hne ↦ hQ_orth ν₁ h₁ ν₂ h₂ hne t htS,
    fun t htS ↦ ?_⟩
  change ∑ ν ∈ (pieriSet r w G).attach, Q ν.1 t = K t
  rw [Finset.sum_attach (pieriSet r w G) (fun ν ↦ Q ν t)]
  exact hQ_sum t htS

end CategoryTheory


