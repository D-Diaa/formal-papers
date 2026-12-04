module

public import PaperLib.InformationTheory.Coding.ConvolutionalCode.RowReduced

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Convolutional Generalized Hamming Weights and MDS Convolutional Codes

Generalized Hamming weights (`convGenWeight`), free distance (`convFreeDist`), strict
monotonicity of generalized weights, the generalized convolutional Singleton bound
(`convGenSingletonBound`, `convSingletonBound`), and MDS convolutional codes (`IsConvMDS`)
including their ordered row-degree profile over an arbitrary field `F`.

## Main declarations

* `PaperLib.InformationTheory.polyVecSetSupport`, `PaperLib.InformationTheory.convGenWeight`,
  `PaperLib.InformationTheory.convFreeDist`,
  `PaperLib.InformationTheory.convGenWeight_one_eq_convFreeDist`,
  `PaperLib.InformationTheory.convGenWeight_strictMono`.
* `PaperLib.InformationTheory.convSingletonBound`,
  `PaperLib.InformationTheory.convGenSingletonBound`,
  `PaperLib.InformationTheory.convGenWeight_le_convGenSingletonBound`,
  `PaperLib.InformationTheory.convFreeDist_le_convSingletonBound`.
* `PaperLib.InformationTheory.IsConvMDS`,
  `PaperLib.InformationTheory.IsConvMDS.exists_isRowReduced_ordered`,
  `PaperLib.InformationTheory.IsConvMDS.exists_isRowReduced_of_dvd`.
-/

public section

noncomputable section

open Polynomial Matrix

namespace PaperLib.InformationTheory

/-! ### Generalized Hamming weights, Singleton bound, and convolutional MDS codes -/

section GeneralizedWeightsAndMDS

variable {F : Type*} [Field F]

/-- The support of a set `S` of polynomial vectors. -/
@[expose]
def polyVecSetSupport {R ι : Type*} [Semiring R] (S : Set (ι → R[X])) : Set (ι × ℕ) :=
  { p | ∃ c ∈ S, (c p.1).coeff p.2 ≠ 0 }

theorem polyVecSetSupport_def {R ι : Type*} [Semiring R] (S : Set (ι → R[X])) :
    polyVecSetSupport S = { p | ∃ c ∈ S, (c p.1).coeff p.2 ≠ 0 } := rfl

@[simp, grind =]
theorem mem_polyVecSetSupport {R ι : Type*} [Semiring R] {S : Set (ι → R[X])} {p : ι × ℕ} :
    p ∈ polyVecSetSupport S ↔ ∃ c ∈ S, (c p.1).coeff p.2 ≠ 0 := Iff.rfl

theorem polyVecSetSupport_eq_biUnion {R ι : Type*} [Semiring R] (S : Set (ι → R[X])) :
    polyVecSetSupport S = ⋃ c ∈ S, polyVecSupport c := by ext p; simp

@[simp] theorem polyVecSetSupport_empty {R ι : Type*} [Semiring R] :
    polyVecSetSupport (∅ : Set (ι → R[X])) = ∅ := by ext p; simp

@[simp] theorem polyVecSetSupport_singleton {R ι : Type*} [Semiring R] (c : ι → R[X]) :
    polyVecSetSupport ({c} : Set (ι → R[X])) = polyVecSupport c := by ext p; simp

theorem polyVecSetSupport_mono {R ι : Type*} [Semiring R] {S T : Set (ι → R[X])}
    (hST : S ⊆ T) : polyVecSetSupport S ⊆ polyVecSetSupport T :=
  fun _ ⟨c, hc, hne⟩ ↦ ⟨c, hST hc, hne⟩

theorem polyVecSupport_subset_polyVecSetSupport {R ι : Type*} [Semiring R]
    {S : Set (ι → R[X])} {c : ι → R[X]} (hc : c ∈ S) :
    polyVecSupport c ⊆ polyVecSetSupport S := fun _ hp ↦ ⟨c, hc, hp⟩

@[simp] theorem polyVecSetSupport_span_singleton {ι : Type*} (c : ι → F[X]) :
    polyVecSetSupport (Submodule.span F ({c} : Set (ι → F[X])) : Set (ι → F[X])) =
      polyVecSupport c := by
  ext ⟨ℓ, i⟩; simp only [SetLike.mem_coe, mem_polyVecSetSupport, Submodule.mem_span_singleton,
    mem_polyVecSupport_iff]
  exact ⟨fun ⟨_, ⟨a, rfl⟩, hai⟩ ↦
    right_ne_zero_of_mul (by simpa [Polynomial.smul_eq_C_mul] using hai),
    fun hci ↦ ⟨c, ⟨1, one_smul F c⟩, hci⟩⟩

/-- Every finite-dimensional `F`-subspace `D` of `ι → F[X]` (`[Finite ι]`) has finite support. -/
theorem polyVecSetSupport_finite {ι : Type*} [Finite ι]
    (D : Submodule F (ι → F[X])) [Module.Finite F D] :
    (polyVecSetSupport (D : Set (ι → F[X]))).Finite := by
  let b := Module.finBasis F D
  have hsub : polyVecSetSupport (D : Set (ι → F[X])) ⊆
      ⋃ j : Fin (Module.finrank F D), polyVecSupport (b j : ι → F[X]) := by
    rintro ⟨ℓ, i⟩ ⟨c, hc, hci⟩; have hsum := congrArg Subtype.val (b.sum_repr ⟨c, hc⟩).symm
    change c = ((∑ j : Fin (Module.finrank F D), b.repr ⟨c, hc⟩ j • b j : D) : ι → F[X]) at hsum
    rw [Submodule.coe_sum] at hsum; rw [hsum, Finset.sum_apply, finsetSum_coeff] at hci
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hci
    rw [SetLike.val_smul, Pi.smul_apply, Polynomial.smul_eq_C_mul, coeff_C_mul] at hj
    exact Set.mem_iUnion.mpr ⟨j, right_ne_zero_of_mul hj⟩
  exact (Set.finite_iUnion fun j ↦ polyVecSupport_finite (b j : ι → F[X])).subset hsub

/-- The `r`-th **convolutional generalized Hamming weight** `d_r(C)` of `C`. -/
@[expose]
def convGenWeight {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) (r : ℕ) : ℕ :=
  sInf { w : ℕ | ∃ D : Submodule F (Fin n → F[X]),
    D ≤ C.restrictScalars F ∧ Module.finrank F D = r ∧
      (polyVecSetSupport (D : Set (Fin n → F[X]))).ncard = w }

theorem convGenWeight_def {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) (r : ℕ) :
    convGenWeight C r = sInf { w : ℕ | ∃ D : Submodule F (Fin n → F[X]),
      D ≤ C.restrictScalars F ∧ Module.finrank F D = r ∧
        (polyVecSetSupport (D : Set (Fin n → F[X]))).ncard = w } := rfl

@[simp] theorem convGenWeight_zero {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) :
    convGenWeight C 0 = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨⊥, bot_le, by simp, by simp⟩)

theorem convGenWeight_le_ncard_polyVecSetSupport {n r : ℕ}
    {C : Submodule F[X] (Fin n → F[X])} {D : Submodule F (Fin n → F[X])}
    (hDC : D ≤ C.restrictScalars F) (hdim : Module.finrank F D = r) :
    convGenWeight C r ≤ (polyVecSetSupport (D : Set (Fin n → F[X]))).ncard :=
  Nat.sInf_le ⟨D, hDC, hdim, rfl⟩

/-- Any nonzero convolutional code contains an `r`-dimensional `F`-subspace for every `r : ℕ`. -/
theorem exists_submodule_finrank_eq_of_ne_bot {n : ℕ}
    {C : Submodule F[X] (Fin n → F[X])} (hC : C ≠ ⊥) (r : ℕ) :
    ∃ D : Submodule F (Fin n → F[X]), D ≤ C.restrictScalars F ∧ Module.finrank F D = r := by
  obtain ⟨c₀, hc₀C, hc₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  let f : (Fin r → F) →ₗ[F] (Fin n → F[X]) :=
    { toFun := fun a ↦ ∑ j : Fin r, (Polynomial.C (a j) * (Polynomial.X : F[X]) ^ j.1) • c₀
      map_add' := fun a₁ a₂ ↦ by
        simp only [Pi.add_apply, map_add, add_mul, add_smul, Finset.sum_add_distrib]
      map_smul' := fun s a ↦ by
        ext ℓ; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Polynomial.smul_eq_C_mul,
          Finset.sum_apply, Finset.mul_sum, map_mul, mul_assoc] }
  have hrange : LinearMap.range f ≤ C.restrictScalars F := by
    rintro _ ⟨a, rfl⟩
    change (∑ j : Fin r, (Polynomial.C (a j) * (Polynomial.X : F[X]) ^ j.1) • c₀) ∈ C
    exact C.sum_mem fun j _ ↦ C.smul_mem _ hc₀C
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]; intro a ha
    have hsum : (∑ j : Fin r, Polynomial.C (a j) * (Polynomial.X : F[X]) ^ j.1) • c₀ = 0 := by
      rw [Finset.sum_smul (R := F[X])]; exact ha
    have hpoly : ∑ j : Fin r, Polynomial.C (a j) * (Polynomial.X : F[X]) ^ j.1 = 0 := by
      obtain ⟨ℓ, hℓ⟩ := Function.ne_iff.mp hc₀
      exact eq_zero_of_ne_zero_of_mul_right_eq_zero hℓ (congr_fun hsum ℓ)
    ext m; have hcoeff := congrArg (fun p : F[X] ↦ p.coeff m.1) hpoly
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_eq_val, coeff_zero] at hcoeff
    simpa using hcoeff
  exact ⟨LinearMap.range f, hrange,
    by rw [(LinearEquiv.ofInjective f hinj).symm.finrank_eq, Module.finrank_fin_fun]⟩

theorem exists_submodule_ncard_polyVecSetSupport_eq {n : ℕ}
    {C : Submodule F[X] (Fin n → F[X])} (hC : C ≠ ⊥) (r : ℕ) :
    ∃ D : Submodule F (Fin n → F[X]), D ≤ C.restrictScalars F ∧ Module.finrank F D = r ∧
      (polyVecSetSupport (D : Set (Fin n → F[X]))).ncard = convGenWeight C r := by
  obtain ⟨D₀, hD₀C, hdim₀⟩ := exists_submodule_finrank_eq_of_ne_bot hC r
  let S := { w : ℕ | ∃ D : Submodule F (Fin n → F[X]),
    D ≤ C.restrictScalars F ∧ Module.finrank F D = r ∧
      (polyVecSetSupport (D : Set (Fin n → F[X]))).ncard = w }
  exact Nat.sInf_mem (⟨(polyVecSetSupport (D₀ : Set (Fin n → F[X]))).ncard,
    D₀, hD₀C, hdim₀, rfl⟩ : S.Nonempty)

theorem le_convGenWeight_iff {n r m : ℕ} {C : Submodule F[X] (Fin n → F[X])} (hC : C ≠ ⊥) :
    m ≤ convGenWeight C r ↔ ∀ D : Submodule F (Fin n → F[X]),
      D ≤ C.restrictScalars F → Module.finrank F D = r →
        m ≤ (polyVecSetSupport (D : Set (Fin n → F[X]))).ncard := by
  refine ⟨fun hm D hDC hdim ↦ hm.trans (convGenWeight_le_ncard_polyVecSetSupport hDC hdim),
    fun h ↦ ?_⟩
  obtain ⟨D, hDC, hdim, hsupp⟩ := exists_submodule_ncard_polyVecSetSupport_eq hC r
  exact hsupp ▸ h D hDC hdim

/-- The **free distance** `d_free(C)` of a convolutional code `C`. -/
@[expose]
def convFreeDist {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) : ℕ :=
  sInf { w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ (polyVecSupport c).ncard = w }

theorem convFreeDist_def {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) :
    convFreeDist C = sInf { w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ (polyVecSupport c).ncard = w } := rfl

@[simp] theorem convFreeDist_bot (n : ℕ) :
    convFreeDist (⊥ : Submodule F[X] (Fin n → F[X])) = 0 := by
  rw [convFreeDist_def]
  have hempty : { w : ℕ | ∃ c ∈ (⊥ : Submodule F[X] (Fin n → F[X])),
      c ≠ 0 ∧ (polyVecSupport c).ncard = w } = ∅ := by ext w; simp
  rw [hempty, Nat.sInf_empty]

theorem convFreeDist_le {n : ℕ} {C : Submodule F[X] (Fin n → F[X])} {c : Fin n → F[X]}
    (hc : c ∈ C) (hc0 : c ≠ 0) : convFreeDist C ≤ (polyVecSupport c).ncard :=
  Nat.sInf_le ⟨c, hc, hc0, rfl⟩

theorem convFreeDist_le_polyVecWeight {n : ℕ}
    {C : Submodule F[X] (Fin n → F[X])} {c : Fin n → F[X]} (hc : c ∈ C) (hc0 : c ≠ 0) :
    convFreeDist C ≤ polyVecWeight c := by rw [polyVecWeight_def]; exact convFreeDist_le hc hc0

theorem exists_mem_ncard_polyVecSupport_eq {n : ℕ}
    {C : Submodule F[X] (Fin n → F[X])} (hC : C ≠ ⊥) :
    ∃ c ∈ C, c ≠ 0 ∧ (polyVecSupport c).ncard = convFreeDist C := by
  obtain ⟨c₀, hc₀C, hc₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  let S := { w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ (polyVecSupport c).ncard = w }
  exact Nat.sInf_mem (⟨(polyVecSupport c₀).ncard, c₀, hc₀C, hc₀, rfl⟩ : S.Nonempty)

theorem convFreeDist_pos_iff {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) :
    0 < convFreeDist C ↔ C ≠ ⊥ := by
  constructor
  · intro h hbot; subst hbot; simp at h
  · intro hC; obtain ⟨c, _, hc0, hdist⟩ := exists_mem_ncard_polyVecSupport_eq hC
    rw [← hdist, Set.ncard_pos (polyVecSupport_finite c)]
    obtain ⟨ℓ, hℓ⟩ := Function.ne_iff.mp hc0
    obtain ⟨i, hi⟩ : ∃ i, (c ℓ).coeff i ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hℓ (by ext i; simpa using hnone i)
    exact ⟨(ℓ, i), hi⟩

/-- The first convolutional generalized Hamming weight equals the free distance:
`convGenWeight C 1 = convFreeDist C`. -/
theorem convGenWeight_one_eq_convFreeDist {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) :
    convGenWeight C 1 = convFreeDist C := by
  by_cases hC : C = ⊥
  · subst hC; rw [convFreeDist_bot, convGenWeight_def]
    have hempty : { w : ℕ | ∃ D : Submodule F (Fin n → F[X]),
        D ≤ (⊥ : Submodule F[X] (Fin n → F[X])).restrictScalars F ∧ Module.finrank F D = 1 ∧
          (polyVecSetSupport (D : Set (Fin n → F[X]))).ncard = w } = ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro D hDC hdim _; have hD : D = ⊥ := le_bot_iff.mp hDC; subst hD; simp at hdim
    rw [hempty, Nat.sInf_empty]
  · apply le_antisymm
    · obtain ⟨c, hcC, hc0, hdist⟩ := exists_mem_ncard_polyVecSupport_eq hC
      let D : Submodule F (Fin n → F[X]) := Submodule.span F ({c} : Set (Fin n → F[X]))
      have hDC : D ≤ C.restrictScalars F := by
        simpa [D, Submodule.span_singleton_le_iff_mem] using hcC
      calc convGenWeight C 1 ≤ (polyVecSetSupport (D : Set (Fin n → F[X]))).ncard :=
            convGenWeight_le_ncard_polyVecSetSupport hDC (finrank_span_singleton hc0)
        _ = (polyVecSupport c).ncard := by rw [polyVecSetSupport_span_singleton]
        _ = convFreeDist C := hdist
    · rw [le_convGenWeight_iff hC]; intro D hDC hdim
      have : Module.Finite F D := Module.finite_of_finrank_eq_succ hdim
      have : Module.Free F D := Module.Free.of_divisionRing F D
      have hnt : Nontrivial D := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank F D)
      obtain ⟨v, hv0⟩ := exists_ne (0 : D)
      have hv_val : (v : Fin n → F[X]) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
      calc convFreeDist C ≤ (polyVecSupport (v : Fin n → F[X])).ncard :=
            convFreeDist_le (hDC v.2) hv_val
        _ ≤ (polyVecSetSupport (D : Set (Fin n → F[X]))).ncard :=
            Set.ncard_le_ncard (polyVecSupport_subset_polyVecSetSupport v.2)
              (polyVecSetSupport_finite D)

/-- One-step strict monotonicity of convolutional generalized Hamming weights:
`convGenWeight C r < convGenWeight C (r + 1)` whenever `C ≠ ⊥`. -/
theorem convGenWeight_lt_succ {n : ℕ} {C : Submodule F[X] (Fin n → F[X])}
    (hC : C ≠ ⊥) (r : ℕ) : convGenWeight C r < convGenWeight C (r + 1) := by
  obtain ⟨D, hDC, hdim, hsupp⟩ := exists_submodule_ncard_polyVecSetSupport_eq hC (r + 1)
  have : Module.Finite F D := Module.finite_of_finrank_eq_succ hdim
  have : Module.Free F D := Module.Free.of_divisionRing F D
  have hnt : Nontrivial D := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank F D)
  obtain ⟨v, hv0⟩ := exists_ne (0 : D)
  have hv_val : (v : Fin n → F[X]) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  obtain ⟨ℓ₀, hℓ₀⟩ := Function.ne_iff.mp hv_val
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ((v : Fin n → F[X]) ℓ₀).coeff i₀ ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hℓ₀ (by ext i; simpa using hnone i)
  have hp₀_supp : (ℓ₀, i₀) ∈ polyVecSetSupport (D : Set (Fin n → F[X])) := ⟨v, v.2, hi₀⟩
  let φ : D →ₗ[F] F :=
    { toFun := fun w ↦ ((w : Fin n → F[X]) ℓ₀).coeff i₀
      map_add' := fun w₁ w₂ ↦ by simp, map_smul' := fun a w ↦ by simp [Polynomial.smul_eq_C_mul] }
  have hrange_top : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun a _ ↦
    ⟨(a / ((v : Fin n → F[X]) ℓ₀).coeff i₀) • v, by
      rw [map_smul]; exact div_mul_cancel₀ a hi₀⟩
  have hker_dim : Module.finrank F (LinearMap.ker φ) = r := by
    have hrn := φ.finrank_range_add_finrank_ker
    rw [hrange_top, finrank_top, Module.finrank_self, hdim] at hrn; omega
  let D' : Submodule F (Fin n → F[X]) := (LinearMap.ker φ).map D.subtype
  have hD'C : D' ≤ C.restrictScalars F := (Submodule.map_subtype_le D _).trans hDC
  have hD'dim : Module.finrank F D' = r := by rwa [Submodule.finrank_map_subtype_eq]
  have hsub : polyVecSetSupport (D' : Set (Fin n → F[X])) ⊆
      polyVecSetSupport (D : Set (Fin n → F[X])) \ {(ℓ₀, i₀)} := by
    rintro ⟨ℓ, i⟩ ⟨w, hw, hwi⟩; rcases Submodule.mem_map.mp hw with ⟨u, hu_ker, rfl⟩
    refine ⟨⟨u, u.2, hwi⟩, fun heq ↦ hwi ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact LinearMap.mem_ker.mp hu_ker
  have hlt : (polyVecSetSupport (D' : Set (Fin n → F[X]))).ncard <
      (polyVecSetSupport (D : Set (Fin n → F[X]))).ncard := by
    have hfin := polyVecSetSupport_finite D; have hle := Set.ncard_le_ncard hsub hfin.sdiff
    have hsdiff_card := Set.ncard_sdiff_singleton_of_mem hp₀_supp
    have hpos : 0 < (polyVecSetSupport (D : Set (Fin n → F[X]))).ncard :=
      (Set.ncard_pos hfin).mpr ⟨(ℓ₀, i₀), hp₀_supp⟩
    omega
  exact (convGenWeight_le_ncard_polyVecSetSupport hD'C hD'dim).trans_lt (hsupp ▸ hlt)

/-- Strict monotonicity of `convGenWeight C` across all `r : ℕ` when `C ≠ ⊥`. -/
theorem convGenWeight_strictMono {n : ℕ} {C : Submodule F[X] (Fin n → F[X])} (hC : C ≠ ⊥) :
    StrictMono (convGenWeight C) := strictMono_nat_of_lt_succ (convGenWeight_lt_succ hC)

/-- Strict monotonicity of `convGenWeight C` on `{r : ℕ | 1 ≤ r}` (`Set.Ici 1`)
when `C ≠ ⊥`. -/
theorem convGenWeight_strictMonoOn {n : ℕ} {C : Submodule F[X] (Fin n → F[X])} (hC : C ≠ ⊥) :
    StrictMonoOn (convGenWeight C) (Set.Ici 1) :=
  (convGenWeight_strictMono hC).strictMonoOn (Set.Ici 1)

theorem le_convGenWeight_self {n : ℕ} {C : Submodule F[X] (Fin n → F[X])} (hC : C ≠ ⊥) (r : ℕ) :
    r ≤ convGenWeight C r := by
  induction r with
  | zero => simp
  | succ r ih => have hlt := convGenWeight_lt_succ hC r; omega

/-- The **convolutional Singleton bound** `(n - k) * (δ / k + 1) + δ + 1` for a convolutional code
of length `n`, rank `k`, and internal degree `δ`. -/
@[expose]
def convSingletonBound (n k δ : ℕ) : ℕ := (n - k) * (δ / k + 1) + δ + 1

theorem convSingletonBound_def (n k δ : ℕ) :
    convSingletonBound n k δ = (n - k) * (δ / k + 1) + δ + 1 := rfl

/-- The `r`-th **generalized convolutional Singleton bound**
`(n - k) * ((δ + r - 1) / k + 1) + δ + r`. -/
@[expose]
def convGenSingletonBound (n k δ r : ℕ) : ℕ := (n - k) * ((δ + r - 1) / k + 1) + δ + r

theorem convGenSingletonBound_def (n k δ r : ℕ) :
    convGenSingletonBound n k δ r = (n - k) * ((δ + r - 1) / k + 1) + δ + r := rfl

@[simp] theorem convGenSingletonBound_one (n k δ : ℕ) :
    convGenSingletonBound n k δ 1 = convSingletonBound n k δ := by
  simp [convGenSingletonBound_def, convSingletonBound_def]

private lemma exists_submodule_ncard_polyVecSetSupport_le_of_finrank_ge {n r s m : ℕ}
    {C : Submodule F[X] (Fin n → F[X])} (hs_le : s ≤ n)
    (hfin : r + s ≤ Module.finrank F (boundedDegSubmodule C m)) :
    ∃ D : Submodule F (Fin n → F[X]), D ≤ C.restrictScalars F ∧ Module.finrank F D = r ∧
      (polyVecSetSupport (D : Set (Fin n → F[X]))).ncard ≤ s * m + (n - s) * (m + 1) := by
  classical
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq
    (by simpa using hs_le : s ≤ (Finset.univ : Finset (Fin n)).card)
  let φ : boundedDegSubmodule C m →ₗ[F] (S → F) :=
    { toFun := fun c ℓ ↦ (c.1 ℓ.1).coeff m
      map_add' := fun c₁ c₂ ↦ by ext ℓ; simp
      map_smul' := fun a c ↦ by ext ℓ; simp [Polynomial.smul_eq_C_mul] }
  have hker_ge : r ≤ Module.finrank F (LinearMap.ker φ) := by
    have hrn := φ.finrank_range_add_finrank_ker
    have hrange_le : Module.finrank F (LinearMap.range φ) ≤ s := by
      calc Module.finrank F (LinearMap.range φ) ≤ Module.finrank F (S → F) :=
            Submodule.finrank_le (LinearMap.range φ)
        _ = Fintype.card S := Module.finrank_fintype_fun_eq_card F
        _ = s := by simp [hScard]
    omega
  let K : Submodule F (Fin n → F[X]) := (LinearMap.ker φ).map (boundedDegSubmodule C m).subtype
  have hK_dim : r ≤ Module.finrank F K := by rwa [Submodule.finrank_map_subtype_eq]
  obtain ⟨t, htcard, htli⟩ := exists_finset_linearIndependent_of_le_finrank hK_dim
  let D₀ : Submodule F K := Submodule.span F (Set.range (Subtype.val : t → K))
  have hD₀_dim : Module.finrank F D₀ = r := by
    have hli := (linearIndependent_iff_card_eq_finrank_span (R := F)).mp htli
    rw [Set.finrank] at hli; simpa [D₀, htcard] using hli.symm
  let D : Submodule F (Fin n → F[X]) := D₀.map K.subtype
  have hDC : D ≤ C.restrictScalars F := by
    intro c hc; rcases Submodule.mem_map.mp hc with ⟨x, _, rfl⟩
    rcases Submodule.mem_map.mp x.2 with ⟨y, _, hyx⟩; change (K.subtype x : Fin n → F[X]) ∈ C
    have hcy : (K.subtype x : Fin n → F[X]) = y.1 := hyx.symm
    rw [hcy]; exact (mem_boundedDegSubmodule.mp y.2).1
  have hD_dim : Module.finrank F D = r := by rwa [Submodule.finrank_map_subtype_eq]
  refine ⟨D, hDC, hD_dim, ?_⟩
  let box : Finset (Fin n × ℕ) := S ×ˢ Finset.range m ∪ (Finset.univ \ S) ×ˢ Finset.range (m + 1)
  have hsub : polyVecSetSupport (D : Set (Fin n → F[X])) ⊆ (box : Set (Fin n × ℕ)) := by
    rintro ⟨ℓ, i⟩ ⟨c, hcD, hci⟩; rcases Submodule.mem_map.mp hcD with ⟨x, _, rfl⟩
    rcases Submodule.mem_map.mp x.2 with ⟨y, hyker, hyx⟩
    have hcy : (K.subtype x : Fin n → F[X]) = y.1 := hyx.symm
    have hi_le : i ≤ m := (le_natDegree_of_ne_zero (hcy ▸ hci)).trans
      ((mem_boundedDegSubmodule.mp y.2).2.trans' (natDegree_le_polyVecNatDegree y.1 ℓ))
    simp only [box, Finset.coe_union, Finset.coe_product, Finset.coe_range, Finset.coe_sdiff,
      Finset.coe_univ, Set.mem_union, Set.mem_prod, Finset.mem_coe, Set.mem_Iio, Set.mem_sdiff,
      Set.mem_univ, true_and]
    by_cases hℓS : ℓ ∈ S
    · left; refine ⟨hℓS, lt_of_le_of_ne hi_le fun him ↦ (hcy ▸ hci) ?_⟩
      subst him; exact congr_fun (LinearMap.mem_ker.mp hyker) ⟨ℓ, hℓS⟩
    · right; exact ⟨hℓS, Nat.lt_succ_of_le hi_le⟩
  calc (polyVecSetSupport (D : Set (Fin n → F[X]))).ncard
      ≤ (box : Set (Fin n × ℕ)).ncard := Set.ncard_le_ncard hsub box.finite_toSet
    _ = box.card := Set.ncard_coe_finset box
    _ ≤ (S ×ˢ Finset.range m).card + ((Finset.univ \ S) ×ˢ Finset.range (m + 1)).card :=
        Finset.card_union_le _ _
    _ = s * m + (n - s) * (m + 1) := by
        rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
          Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
          hScard]

/-- **Generalized convolutional Singleton bound**: for every `r ≥ 1`, every convolutional code
`C : Submodule F[X] (Fin n → F[X])` satisfies
`convGenWeight C r ≤ (n - k) * ((δ + r - 1) / k + 1) + δ + r` where `k = convRank C` and
`δ = convInternalDegree C`. -/
theorem convGenWeight_le_convGenSingletonBound {n r : ℕ}
    (C : Submodule F[X] (Fin n → F[X])) (hr : 1 ≤ r) :
    convGenWeight C r ≤ convGenSingletonBound n (convRank C) (convInternalDegree C) r := by
  by_cases hC : C = ⊥
  · subst hC
    have h0 : convGenWeight (⊥ : Submodule F[X] (Fin n → F[X])) r = 0 := by
      rw [convGenWeight_def]
      have hempty : { w : ℕ | ∃ D : Submodule F (Fin n → F[X]),
          D ≤ (⊥ : Submodule F[X] (Fin n → F[X])).restrictScalars F ∧ Module.finrank F D = r ∧
            (polyVecSetSupport (D : Set (Fin n → F[X]))).ncard = w } = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro D hDC hdim _
        have hD : D = ⊥ := le_bot_iff.mp hDC; subst hD; simp only [finrank_bot] at hdim; omega
      rw [hempty, Nat.sInf_empty]
    rw [h0]; exact Nat.zero_le _
  · obtain ⟨b, hspan, hb⟩ := exists_isRowReduced_basis C
    obtain ⟨k, hk_eq⟩ : ∃ k, convRank C = k := ⟨_, rfl⟩
    obtain ⟨δ, hδ_eq⟩ : ∃ δ, convInternalDegree C = δ := ⟨_, rfl⟩; rw [hk_eq, hδ_eq]
    have hk_pos : 0 < k := by
      by_contra hk0; have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
      apply hC; rw [← hspan, Submodule.span_eq_bot]; rintro _ ⟨i, rfl⟩
      have hi : i.1 < k := hk_eq ▸ i.isLt; omega
    have hk_le : k ≤ n := hk_eq ▸ convRank_le C
    set m : ℕ := (δ + r - 1) / k; set rem : ℕ := (δ + r - 1) % k
    have hdiv : k * m + rem = δ + r - 1 := Nat.div_add_mod (δ + r - 1) k
    have hrem : rem < k := Nat.mod_lt (δ + r - 1) hk_pos; set s : ℕ := k - 1 - rem
    have hs_le_n : s ≤ n := (by omega : s ≤ k).trans hk_le
    have hsum_deg : ∑ i : Fin (convRank C), polyVecNatDegree (b i) = δ :=
      (hb.sum_natDegree_eq_convInternalDegree hspan).trans hδ_eq
    have hfin_km : k * (m + 1) ≤ Module.finrank F (boundedDegSubmodule C m) + δ := by
      simpa [hk_eq, hsum_deg] using le_finrank_boundedDegSubmodule_add hb hspan m
    have hkm : k * (m + 1) = k * m + k := by ring
    have hfin_rs : r + s ≤ Module.finrank F (boundedDegSubmodule C m) := by omega
    obtain ⟨D, hDC, hdim, hsupp⟩ :=
      exists_submodule_ncard_polyVecSetSupport_le_of_finrank_ge hs_le_n hfin_rs
    rw [convGenSingletonBound_def]
    have hbound : s * m + (n - s) * (m + 1) = (n - k) * (m + 1) + δ + r := by
      have hn : n - s = (n - k) + (k - s) := by omega
      have h1 : s + (k - s) = k := by omega
      have h2 : k - s = rem + 1 := by omega
      calc s * m + (n - s) * (m + 1)
          = (n - k) * (m + 1) + ((s + (k - s)) * m + (k - s)) := by rw [hn]; ring
        _ = (n - k) * (m + 1) + (k * m + rem + 1) := by rw [h1, h2]; ring
        _ = (n - k) * (m + 1) + δ + r := by omega
    exact (convGenWeight_le_ncard_polyVecSetSupport hDC hdim).trans (hsupp.trans_eq hbound)

/-- **Convolutional Singleton bound**: every convolutional code `C : Submodule F[X] (Fin n → F[X])`
satisfies `convFreeDist C ≤ (n - k) * (δ / k + 1) + δ + 1` where `k = convRank C` and
`δ = convInternalDegree C`. -/
theorem convFreeDist_le_convSingletonBound {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) :
    convFreeDist C ≤ convSingletonBound n (convRank C) (convInternalDegree C) := by
  rw [← convGenWeight_one_eq_convFreeDist, ← convGenSingletonBound_one]
  exact convGenWeight_le_convGenSingletonBound C le_rfl

/-- A convolutional code `C : Submodule F[X] (Fin n → F[X])` is **Maximum Distance Separable**
(`IsConvMDS`) when `C ≠ ⊥` and its free distance achieves equality in the convolutional Singleton
bound: `convFreeDist C = convSingletonBound n (convRank C) (convInternalDegree C)`. -/
@[expose]
def IsConvMDS {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) : Prop :=
  C ≠ ⊥ ∧ convFreeDist C = convSingletonBound n (convRank C) (convInternalDegree C)

theorem isConvMDS_def {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) :
    IsConvMDS C ↔
      C ≠ ⊥ ∧ convFreeDist C = convSingletonBound n (convRank C) (convInternalDegree C) := Iff.rfl

theorem IsConvMDS.ne_bot {n : ℕ} {C : Submodule F[X] (Fin n → F[X])} (hC : IsConvMDS C) :
    C ≠ ⊥ := hC.1

theorem IsConvMDS.convFreeDist_eq {n : ℕ} {C : Submodule F[X] (Fin n → F[X])} (hC : IsConvMDS C) :
    convFreeDist C = convSingletonBound n (convRank C) (convInternalDegree C) := hC.2

theorem isConvMDS_iff_eq {n : ℕ} (C : Submodule F[X] (Fin n → F[X])) :
    IsConvMDS C ↔ convFreeDist C = convSingletonBound n (convRank C) (convInternalDegree C) := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩; rintro rfl; simp [convSingletonBound_def] at h

/-- **Row-degree profile of MDS convolutional codes**: every MDS convolutional code `C` of rank `k`
and internal degree `δ` admits an ordered row-reduced basis whose first `k - δ % k` rows have
degree `δ / k` and whose remaining `δ % k` rows have degree `δ / k + 1` (in particular, all `k`
rows have degree `δ / k` when `k ∣ δ`). -/
theorem IsConvMDS.exists_isRowReduced_ordered {n : ℕ}
    {C : Submodule F[X] (Fin n → F[X])} (hC : IsConvMDS C) :
    ∃ b : Fin (convRank C) → (Fin n → F[X]),
      Submodule.span F[X] (Set.range b) = C ∧ IsRowReduced b ∧
      Monotone (fun i ↦ polyVecNatDegree (b i)) ∧
      (∀ i : Fin (convRank C), polyVecNatDegree (b i) =
        if i.1 + convInternalDegree C % convRank C < convRank C
        then convInternalDegree C / convRank C
        else convInternalDegree C / convRank C + 1) := by
  obtain ⟨k, hk_eq⟩ : ∃ k, convRank C = k := ⟨_, rfl⟩
  obtain ⟨δ, hδ_eq⟩ : ∃ δ, convInternalDegree C = δ := ⟨_, rfl⟩
  obtain ⟨b₀, hspan₀, hb₀⟩ := exists_isRowReduced_basis C
  let b₁ : Fin k → (Fin n → F[X]) := b₀ ∘ finCongr hk_eq.symm
  have hspan₁ : Submodule.span F[X] (Set.range b₁) = C := by
    rw [Set.range_comp, (finCongr hk_eq.symm).range_eq_univ, Set.image_univ, hspan₀]
  have hb₁ : IsRowReduced b₁ := hb₀.comp_equiv (finCongr hk_eq.symm)
  let σ : Equiv.Perm (Fin k) := Tuple.sort (fun i ↦ polyVecNatDegree (b₁ i))
  let b : Fin k → (Fin n → F[X]) := b₁ ∘ σ
  have hspan : Submodule.span F[X] (Set.range b) = C := by
    rw [Set.range_comp, σ.range_eq_univ, Set.image_univ, hspan₁]
  have hb : IsRowReduced b := hb₁.comp_equiv σ
  have hmono : Monotone (fun i ↦ polyVecNatDegree (b i)) :=
    Tuple.monotone_sort (fun i ↦ polyVecNatDegree (b₁ i))
  let d : Fin k → ℕ := fun i ↦ polyVecNatDegree (b i)
  have hk_pos : 0 < k := by
    by_contra hk0; have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
    apply hC.ne_bot; rw [← hspan, Submodule.span_eq_bot]; rintro _ ⟨i, rfl⟩
    have hi : i.1 < k := i.isLt; omega
  let _ : NeZero k := ⟨hk_pos.ne'⟩; have hk_le : k ≤ n := hk_eq ▸ convRank_le C
  set q : ℕ := δ / k; set r : ℕ := δ % k; have hdiv : k * q + r = δ := Nat.div_add_mod δ k
  have hr_lt : r < k := Nat.mod_lt δ hk_pos
  have hsum_d : ∑ i : Fin k, d i = δ := (hb.sum_natDegree_eq_convInternalDegree hspan).trans hδ_eq
  have hmds : convFreeDist C = (n - k) * (q + 1) + δ + 1 := by
    have h1 := hC.convFreeDist_eq; rw [convSingletonBound_def, hk_eq, hδ_eq] at h1; exact h1
  have hq_le : ∀ i : Fin k, q ≤ d i := by
    suffices h0 : q ≤ d ⟨0, hk_pos⟩ from fun i ↦ h0.trans (hmono (Fin.zero_le i))
    by_contra hlt; have hle1 : d ⟨0, hk_pos⟩ + 1 ≤ q := Nat.lt_of_not_ge hlt
    let c₀ := b ⟨0, hk_pos⟩
    have hsupp_sub : polyVecSupport c₀ ⊆
        (((Finset.univ : Finset (Fin n)) ×ˢ Finset.range (d ⟨0, hk_pos⟩ + 1) :
          Finset (Fin n × ℕ)) : Set (Fin n × ℕ)) := fun ⟨ℓ, j⟩ hℓj ↦ by
      simp only [Finset.coe_product, Finset.coe_univ, Finset.coe_range, Set.mem_prod,
        Set.mem_univ, Set.mem_Iio, true_and]
      exact Nat.lt_succ_of_le
        ((le_natDegree_of_ne_zero hℓj).trans (natDegree_le_polyVecNatDegree c₀ ℓ))
    have hwt : (polyVecSupport c₀).ncard ≤ n * q :=
      ((Set.ncard_le_ncard hsupp_sub (Finset.finite_toSet _)).trans_eq
        (Set.ncard_coe_finset _)).trans (by simpa using Nat.mul_le_mul_left n hle1)
    have hfree_le : convFreeDist C ≤ n * q :=
      (convFreeDist_le (hspan ▸ Submodule.subset_span ⟨⟨0, hk_pos⟩, rfl⟩)
        (hb.ne_zero ⟨0, hk_pos⟩)).trans hwt
    have hn_split : n * q = (n - k) * q + k * q := by rw [← add_mul, Nat.sub_add_cancel hk_le]
    have hnk : (n - k) * q ≤ (n - k) * (q + 1) := Nat.mul_le_mul_left _ (Nat.le_succ q); omega
  have hd_le : ∀ i : Fin k, d i ≤ q + 1 := by
    let last : Fin k := ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩
    suffices hlast : d last ≤ q + 1 from fun i ↦ (hmono (show i ≤ last by
      change i.1 ≤ k - 1; omega)).trans hlast
    by_contra hlt; have h2 : q + 2 ≤ d last := Nat.lt_of_not_ge hlt
    have hr_pos : 1 ≤ r := by
      by_contra hr0; have hr0' : r = 0 := Nat.eq_zero_of_not_pos hr0
      have hge : k * q + 2 ≤ δ := by
        rw [← hsum_d, ← Finset.add_sum_erase Finset.univ d (Finset.mem_univ last)]
        have hrest : (k - 1) * q ≤ ∑ i ∈ Finset.univ.erase last, d i :=
          (by simp [Finset.card_erase_of_mem (Finset.mem_univ last), mul_comm] :
            (k - 1) * q = ∑ _ ∈ Finset.univ.erase last, q) ▸
            Finset.sum_le_sum fun i _ ↦ hq_le i
        have hkq : k * q + 2 = (q + 2) + (k - 1) * q := by zify [hk_pos]; ring
        omega
      rw [← hdiv, hr0', add_zero] at hge; omega
    let ind : Fin k → ℕ := fun i ↦ if d i ≤ q then 1 else 0
    have hsum_ind : ∑ i : Fin k, ind i = Module.finrank F (boundedDegSubmodule C q) := by
      rw [finrank_boundedDegSubmodule_eq hb hspan q]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hqi := hq_le i; dsimp only [ind, d] at hqi ⊢; split_ifs <;> omega
    have hsum_rem : ∑ i : Fin k, (d i - q) = r := by
      have h1 : ∑ i : Fin k, (q + (d i - q)) = δ :=
        (Finset.sum_congr rfl fun i _ ↦ Nat.add_sub_cancel' (hq_le i)).trans hsum_d
      rw [Finset.sum_add_distrib] at h1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1; omega
    have hk1_le : k + 1 ≤ ∑ i : Fin k, (ind i + (d i - q)) := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ind i + (d i - q)) (Finset.mem_univ last)]
      have hrest : k - 1 ≤ ∑ i ∈ Finset.univ.erase last, (ind i + (d i - q)) :=
        (by simp [Finset.card_erase_of_mem (Finset.mem_univ last)] :
          k - 1 = ∑ _ ∈ Finset.univ.erase last, 1) ▸
          Finset.sum_le_sum fun i _ ↦ by simp only [ind]; split_ifs <;> omega
      have hlast_ge : 2 ≤ ind last + (d last - q) := by simp only [ind]; split_ifs <;> omega
      omega
    rw [Finset.sum_add_distrib, hsum_ind, hsum_rem] at hk1_le
    set s : ℕ := k - r
    obtain ⟨D, hDC, hdim, hsupp⟩ :=
      exists_submodule_ncard_polyVecSetSupport_le_of_finrank_ge (by omega : s ≤ n)
        (by omega : 1 + s ≤ Module.finrank F (boundedDegSubmodule C q))
    have hfree_le : convFreeDist C ≤ s * q + (n - s) * (q + 1) := by
      rw [← convGenWeight_one_eq_convFreeDist]
      exact (convGenWeight_le_ncard_polyVecSetSupport hDC hdim).trans hsupp
    have hbound : s * q + (n - s) * (q + 1) = (n - k) * (q + 1) + δ := by
      have hn : n - s = (n - k) + r := by omega
      have hsr : s + r = k := by omega
      calc s * q + (n - s) * (q + 1)
          = (n - k) * (q + 1) + ((s + r) * q + r) := by rw [hn]; ring
        _ = (n - k) * (q + 1) + δ := by rw [hsr, hdiv]
    rw [hbound] at hfree_le; omega
  let e : Fin k → ℕ := fun i ↦ d i - q
  have he1 : ∀ i : Fin k, e i ≤ 1 := fun i ↦ by have := hd_le i; dsimp only [e]; omega
  have he_mono : Monotone e := fun i j hij ↦ Nat.sub_le_sub_right (hmono hij) q
  have he_sum : ∑ i : Fin k, e i = r := by
    have h1 : ∑ i : Fin k, (q + e i) = δ :=
      (Finset.sum_congr rfl fun i _ ↦ Nat.add_sub_cancel' (hq_le i)).trans hsum_d
    rw [Finset.sum_add_distrib] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1; omega
  have hprof : ∀ i : Fin k, d i = if i.1 + r < k then q else q + 1 := by
    intro i; have hdi : d i = q + e i := (Nat.add_sub_cancel' (hq_le i)).symm; rw [hdi]
    split_ifs with hir
    · have hei0 : e i = 0 := by
        by_contra hei; have hei1 : e i = 1 := by have := he1 i; omega
        have hge : k - i.1 ≤ ∑ j : Fin k, e j := by
          calc k - i.1 = ∑ _ ∈ Finset.Ici i, 1 := by simp [Fin.card_Ici]
            _ ≤ ∑ j ∈ Finset.Ici i, e j := Finset.sum_le_sum fun j hj ↦ by
                have hej := he_mono (Finset.mem_Ici.mp hj); omega
            _ ≤ ∑ j : Fin k, e j := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        omega
      omega
    · have hei1 : e i = 1 := by
        by_contra hei; have hei0 : e i = 0 := by have := he1 i; omega
        have hzero1 : ∑ j ∈ Finset.Iic i, e j = 0 := Finset.sum_eq_zero fun j hj ↦ by
          have hej := he_mono (Finset.mem_Iic.mp hj); omega
        have hle2 : ∑ j ∈ Finset.univ \ Finset.Iic i, e j ≤
            (Finset.univ \ Finset.Iic i).card :=
          (Finset.sum_le_sum fun j _ ↦ he1 j).trans (by simp)
        have hsplit := Finset.sum_sdiff (Finset.subset_univ (Finset.Iic i)) (f := e)
        have hcard : (Finset.univ \ Finset.Iic i).card = k - (i.1 + 1) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Fin.card_Iic]
        omega
      omega
  rcases hk_eq with rfl; rcases hδ_eq with rfl; exact ⟨b, hspan, hb, hmono, hprof⟩

/-- Specialization of `IsConvMDS.exists_isRowReduced_ordered` when
`convRank C ∣ convInternalDegree C`: all `convRank C` rows of the row-reduced basis have equal
degree `convInternalDegree C / convRank C`. -/
theorem IsConvMDS.exists_isRowReduced_of_dvd {n : ℕ} {C : Submodule F[X] (Fin n → F[X])}
    (hC : IsConvMDS C) (hdvd : convRank C ∣ convInternalDegree C) :
    ∃ b : Fin (convRank C) → (Fin n → F[X]), Submodule.span F[X] (Set.range b) = C ∧
      IsRowReduced b ∧
      ∀ i : Fin (convRank C), polyVecNatDegree (b i) = convInternalDegree C / convRank C := by
  obtain ⟨b, hspan, hb, _, hdeg⟩ := hC.exists_isRowReduced_ordered
  have hmod : convInternalDegree C % convRank C = 0 := Nat.mod_eq_zero_of_dvd hdvd
  exact ⟨b, hspan, hb, fun i ↦ by simpa [hmod] using hdeg i⟩

end GeneralizedWeightsAndMDS

/-! ### Benchmark witnesses and sharpness counterexamples -/

section Witnesses

private lemma card_support_mul_ge (p q : ℚ[X]) (hp : p ≠ 0) (hq2 : 2 ≤ q.support.card) :
    2 ≤ (p * q).support.card := by
  have hq : q ≠ 0 := fun h ↦ by simp [h] at hq2
  have hSne := support_nonempty.mpr hp; have hTne := support_nonempty.mpr hq
  let k₀ := p.support.min' hSne; let l₀ := q.support.min' hTne
  have hk₀ : p.coeff k₀ ≠ 0 := mem_support_iff.mp (Finset.min'_mem p.support hSne)
  have hl₀ : q.coeff l₀ ≠ 0 := mem_support_iff.mp (Finset.min'_mem q.support hTne)
  have hlow : (p * q).coeff (k₀ + l₀) ≠ 0 := by
    rw [coeff_mul, Finset.sum_eq_single (k₀, l₀)]
    · exact mul_ne_zero hk₀ hl₀
    · rintro ⟨a, b⟩ hab hne; rw [Finset.mem_antidiagonal] at hab
      by_cases hak : a < k₀
      · simp [not_not.mp fun h ↦ not_le_of_gt hak (Finset.min'_le p.support a
          (mem_support_iff.mpr h))]
      · have hbl : b < l₀ := by
          rcases eq_or_lt_of_le (le_of_not_gt hak) with rfl | hlt
          · exact lt_of_le_of_ne (by omega) fun h ↦ hne (Prod.ext rfl h)
          · omega
        simp [not_not.mp fun h ↦ not_le_of_gt hbl (Finset.min'_le q.support b
          (mem_support_iff.mpr h))]
    · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (rfl : k₀ + l₀ = k₀ + l₀)) hmem
  let m₁ := p.natDegree; let m₂ := q.natDegree
  have hhigh : (p * q).coeff (m₁ + m₂) ≠ 0 := by
    rw [coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr hq)
  have hk₀_le : k₀ ≤ m₁ := le_natDegree_of_ne_zero hk₀
  have hl₀_lt : l₀ < m₂ := lt_of_le_of_ne (le_natDegree_of_ne_zero hl₀) fun heq ↦ by
    have hsub : q.support ⊆ {m₂} := fun j hj ↦ by
      have h1 : m₂ ≤ j := heq ▸ Finset.min'_le q.support j hj
      have h2 : j ≤ m₂ := le_natDegree_of_ne_zero (mem_support_iff.mp hj)
      simp [show j = m₂ by omega]
    have hcard1 := (Finset.card_le_card hsub).trans (Finset.card_singleton m₂).le; omega
  exact (Finset.card_pair (by omega : k₀ + l₀ ≠ m₁ + m₂)).symm.trans_le
    (Finset.card_le_card fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact mem_support_iff.mpr hlow
      · rw [Finset.mem_singleton.mp hx]; exact mem_support_iff.mpr hhigh)

private lemma convFreeDist_ge_of_one_row {G : Matrix (Fin 1) (Fin 2) ℚ[X]}
    (hG : IsConvGenMatrix (Submodule.span ℚ[X] (Set.range G.row)) G)
    {w₀ w₁ : ℕ} (hw₀ : ∀ u : ℚ[X], u ≠ 0 → w₀ ≤ (u * G.row 0 0).support.card)
    (hw₁ : ∀ u : ℚ[X], u ≠ 0 → w₁ ≤ (u * G.row 0 1).support.card) :
    w₀ + w₁ ≤ convFreeDist (Submodule.span ℚ[X] (Set.range G.row)) := by
  let C := Submodule.span ℚ[X] (Set.range G.row)
  have hCne : C ≠ ⊥ := fun h ↦ hG.1.ne_zero 0 (by simpa [C, h] using hG.row_mem 0)
  rw [← convGenWeight_one_eq_convFreeDist, le_convGenWeight_iff hCne]
  intro D hDC hdim
  have : Module.Finite ℚ D := Module.finite_of_finrank_eq_succ hdim
  have : Module.Free ℚ D := Module.Free.of_divisionRing ℚ D
  have hnt : Nontrivial D := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℚ D)
  obtain ⟨v, hv0⟩ := exists_ne (0 : D)
  have hv_val : (v : Fin 2 → ℚ[X]) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  obtain ⟨u, hu⟩ := (hG.mem_iff_exists_vecMul (v : Fin 2 → ℚ[X])).mp (hDC v.2)
  have hv0_eq : (v : Fin 2 → ℚ[X]) 0 = u 0 * G.row 0 0 := by
    simpa [Matrix.vecMul_apply, dotProduct, Fin.sum_univ_one] using (congr_fun hu 0).symm
  have hv1_eq : (v : Fin 2 → ℚ[X]) 1 = u 0 * G.row 0 1 := by
    simpa [Matrix.vecMul_apply, dotProduct, Fin.sum_univ_one] using (congr_fun hu 1).symm
  have hu0 : u 0 ≠ 0 := fun h0 ↦ hv_val (by ext ℓ; fin_cases ℓ <;> simp [hv0_eq, hv1_eq, h0])
  have hwt_v : w₀ + w₁ ≤ polyVecWeight (v : Fin 2 → ℚ[X]) := by
    rw [polyVecWeight_eq_sum_card_support, Fin.sum_univ_two, hv0_eq, hv1_eq]
    exact Nat.add_le_add (hw₀ (u 0) hu0) (hw₁ (u 0) hu0)
  rw [polyVecWeight_def] at hwt_v
  exact hwt_v.trans (Set.ncard_le_ncard (polyVecSupport_subset_polyVecSetSupport v.2)
    (polyVecSetSupport_finite D))

private lemma rateHalf_setup (a₀ a₁ b₀ b₁ u v : ℚ) (hb₁ : b₁ ≠ 0)
    (huv : a₀ * u + b₀ * v = 1 ∧ a₁ * u + b₁ * v = 0) :
    let row0 : Fin 2 → ℚ[X] := ![Polynomial.C a₀ + Polynomial.C a₁ * X,
      Polynomial.C b₀ + Polynomial.C b₁ * X]
    let G : Matrix (Fin 1) (Fin 2) ℚ[X] := Matrix.of fun _ ↦ row0
    let C : Submodule ℚ[X] (Fin 2 → ℚ[X]) := Submodule.span ℚ[X] (Set.range G.row)
    IsConvGenMatrix C G ∧ IsRowReduced G.row ∧ IsNoncatastrophic C ∧
      convInternalDegree C = 1 ∧ convMemory C = 1 := by
  intro row0 G C
  have hli : LinearIndependent ℚ[X] G.row := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    have h1 : c 0 * (Polynomial.C b₀ + Polynomial.C b₁ * X) = 0 := by
      simpa [G, row0] using congr_fun hc 1
    exact (mul_eq_zero.mp h1).resolve_right fun hp ↦ hb₁ (by
      simpa [coeff_C] using congrArg (fun p : ℚ[X] ↦ p.coeff 1) hp)
  have hG : IsConvGenMatrix C G := ⟨hli, rfl⟩
  have hdeg0 : polyVecNatDegree row0 = 1 := by
    rw [polyVecNatDegree_def]
    have h0 : (row0 0).natDegree ≤ 1 := (natDegree_add_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    have h1 : (row0 1).natDegree = 1 := by
      have hcb : (Polynomial.C b₀ + Polynomial.C b₁ * X).coeff 1 = b₁ := by simp [coeff_C]
      exact le_antisymm ((natDegree_add_le _ _).trans
        (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le)))
        (le_natDegree_of_ne_zero (by simpa [row0, hcb] using hb₁))
    refine le_antisymm (Finset.sup_le fun ℓ _ ↦ ?_)
      (h1 ▸ Finset.le_sup (f := fun ℓ ↦ (row0 ℓ).natDegree) (Finset.mem_univ (1 : Fin 2)))
    rcases ℓ with ⟨_ | _ | _, hlt⟩
    · exact h0
    · exact h1.le
    · omega
  have hlc0 : leadingCoeffVec row0 = ![a₁, b₁] := by
    ext ℓ; fin_cases ℓ <;> simp [leadingCoeffVec_def, polyVecCoeff_apply, hdeg0, row0, coeff_C]
  have hrr : IsRowReduced G.row := ⟨hli, by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    have hrow : G.row 0 = row0 := rfl; have h1 := congr_fun hc 1
    simp only [Fin.sum_univ_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, hrow, hlc0,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right hb₁⟩
  have hnc : IsNoncatastrophic C := by
    let H : Matrix (Fin 2) (Fin 1) ℚ[X] :=
      Matrix.of fun i _ ↦ (![Polynomial.C u, Polynomial.C v] : Fin 2 → ℚ[X]) i
    refine isNoncatastrophic_of_rightInv hG (H := H) ?_
    ext i j; fin_cases i; fin_cases j
    have huv1 : Polynomial.C a₀ * Polynomial.C u + Polynomial.C b₀ * Polynomial.C v = 1 := by
      rw [← map_mul, ← map_mul, ← map_add, huv.1, map_one]
    have huv2 : Polynomial.C a₁ * Polynomial.C u + Polynomial.C b₁ * Polynomial.C v = 0 := by
      rw [← map_mul, ← map_mul, ← map_add, huv.2, map_zero]
    have hmul_eq : (Polynomial.C a₀ + Polynomial.C a₁ * X) * Polynomial.C u +
        (Polynomial.C b₀ + Polynomial.C b₁ * X) * Polynomial.C v =
        (Polynomial.C a₀ * Polynomial.C u + Polynomial.C b₀ * Polynomial.C v) +
          X * (Polynomial.C a₁ * Polynomial.C u + Polynomial.C b₁ * Polynomial.C v) := by ring
    simp only [G, H, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, row0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq]
    rw [hmul_eq, huv1, huv2, mul_zero, add_zero]
  have hrow : G.row 0 = row0 := rfl; refine ⟨hG, hrr, hnc, ?_, ?_⟩
  · rw [← hrr.sum_natDegree_eq_convInternalDegree (C := C) rfl]; simp [hrow, hdeg0]
  · rw [← hrr.sup_natDegree_eq_convMemory (C := C) rfl]; simp [hrow, hdeg0]

/-- Benchmark witness: over `ℚ`, the rate-`1 / 2` convolutional code generated by `![1, 1 + X]`
is row-reduced and noncatastrophic, has `convInternalDegree = 1`, `convMemory = 1`, and
`convFreeDist = 3`, and is not MDS (`3 < 4`). -/
private theorem exists_isRowReduced_noncatastrophic_witness :
    ∃ (C : Submodule ℚ[X] (Fin 2 → ℚ[X])) (G : Matrix (Fin 1) (Fin 2) ℚ[X]),
      IsConvGenMatrix C G ∧ IsRowReduced G.row ∧ IsNoncatastrophic C ∧
        convInternalDegree C = 1 ∧ convMemory C = 1 ∧
        convFreeDist C = 3 ∧ ¬ IsConvMDS C := by
  obtain ⟨hG, hrr, hnc, hdelta, hmem⟩ :=
    rateHalf_setup 1 0 1 1 1 0 (by norm_num) ⟨by norm_num, by norm_num⟩
  set G : Matrix (Fin 1) (Fin 2) ℚ[X] :=
    Matrix.of fun _ ↦ ![Polynomial.C 1 + Polynomial.C 0 * X, Polynomial.C 1 + Polynomial.C 1 * X]
  set C : Submodule ℚ[X] (Fin 2 → ℚ[X]) := Submodule.span ℚ[X] (Set.range G.row)
  have hs0 : (1 : ℚ[X]).support = {0} := by ext k; cases k <;> simp [coeff_one]
  have hs1 : (1 + (X : ℚ[X])).support = {0, 1} := by
    ext k; rcases k with _ | _ | k <;> simp [coeff_one, coeff_X]
  have hwt0 : polyVecWeight (G.row 0) = 3 := by
    rw [polyVecWeight_eq_sum_card_support, Fin.sum_univ_two]
    have h0 : G.row 0 0 = 1 := by simp [G]
    have h1 : G.row 0 1 = 1 + (X : ℚ[X]) := by simp [G]
    rw [h0, h1, hs0, hs1, Finset.card_singleton, Finset.card_pair (by decide)]
  have hdist : convFreeDist C = 3 := by
    apply le_antisymm
    · rw [← hwt0, polyVecWeight_def]; exact convFreeDist_le (hG.row_mem 0) (hG.1.ne_zero 0)
    · change 1 + 2 ≤ convFreeDist (Submodule.span ℚ[X] (Set.range G.row))
      refine convFreeDist_ge_of_one_row hG (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · simpa [G] using Finset.card_pos.mpr (support_nonempty.mpr hu)
      · simpa [G] using card_support_mul_ge u (1 + X) hu (by rw [hs1, Finset.card_pair (by decide)])
  refine ⟨C, G, hG, hrr, hnc, hdelta, hmem, hdist, fun hmds ↦ ?_⟩
  have heq := hmds.convFreeDist_eq; rw [hdist, hG.convRank_eq, hdelta] at heq
  simp [convSingletonBound_def] at heq

/-- Benchmark MDS witness: over `ℚ`, the rate-`1 / 2` convolutional code generated by
`![1 + X, 1 + 2 * X]` is MDS (`convRank = 1`, `convInternalDegree = 1`, `convFreeDist = 4 =
convSingletonBound 2 1 1`) and noncatastrophic. -/
private theorem exists_isConvMDS_witness :
    ∃ C : Submodule ℚ[X] (Fin 2 → ℚ[X]),
      IsConvMDS C ∧ IsNoncatastrophic C ∧ convRank C = 1 ∧
        convInternalDegree C = 1 ∧ convFreeDist C = 4 := by
  obtain ⟨hG, _, hnc, hdelta, _⟩ :=
    rateHalf_setup 1 1 1 2 2 (-1) (by norm_num) ⟨by norm_num, by norm_num⟩
  set G : Matrix (Fin 1) (Fin 2) ℚ[X] :=
    Matrix.of fun _ ↦ ![Polynomial.C 1 + Polynomial.C 1 * X, Polynomial.C 1 + Polynomial.C 2 * X]
  set C : Submodule ℚ[X] (Fin 2 → ℚ[X]) := Submodule.span ℚ[X] (Set.range G.row)
  have hs1 : (1 + (X : ℚ[X])).support = {0, 1} := by
    ext k; rcases k with _ | _ | k <;> simp [coeff_one, coeff_X]
  have hs2 : (1 + 2 * (X : ℚ[X])).support = {0, 1} := by
    ext k; rcases k with _ | _ | k <;> simp [coeff_one, coeff_X]
  have hwt0 : polyVecWeight (G.row 0) = 4 := by
    rw [polyVecWeight_eq_sum_card_support, Fin.sum_univ_two]
    have h0 : G.row 0 0 = 1 + (X : ℚ[X]) := by simp [G]
    have h1 : G.row 0 1 = 1 + 2 * (X : ℚ[X]) := by simp [G, map_ofNat]
    rw [h0, h1, hs1, hs2, Finset.card_pair (by decide)]
  have hCne : C ≠ ⊥ := fun h ↦ hG.1.ne_zero 0 (by simpa [C, h] using hG.row_mem 0)
  have hdist : convFreeDist C = 4 := by
    apply le_antisymm
    · rw [← hwt0, polyVecWeight_def]; exact convFreeDist_le (hG.row_mem 0) (hG.1.ne_zero 0)
    · change 2 + 2 ≤ convFreeDist (Submodule.span ℚ[X] (Set.range G.row))
      refine convFreeDist_ge_of_one_row hG (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · simpa [G] using card_support_mul_ge u (1 + X) hu (by rw [hs1, Finset.card_pair (by decide)])
      · simpa [G, map_ofNat] using
          card_support_mul_ge u (1 + 2 * X) hu (by rw [hs2, Finset.card_pair (by decide)])
  refine ⟨C, ⟨hCne, ?_⟩, hnc, hG.convRank_eq, hdelta, hdist⟩
  rw [hdist, hG.convRank_eq, hdelta]; simp [convSingletonBound_def]

/-- Non-tautology witness for `IsNoncatastrophic`: `span ℚ[X] {![X, X]}` is nonzero yet
catastrophic. -/
private theorem exists_ne_bot_not_isNoncatastrophic_witness :
    ∃ C : Submodule ℚ[X] (Fin 2 → ℚ[X]), C ≠ ⊥ ∧ ¬ IsNoncatastrophic C := by
  let g : Fin 2 → ℚ[X] := ![X, X]
  let C : Submodule ℚ[X] (Fin 2 → ℚ[X]) := Submodule.span ℚ[X] {g}
  have hgC : g ∈ C := Submodule.subset_span (Set.mem_singleton g)
  have hg0 : g ≠ 0 := fun h ↦ X_ne_zero (congr_fun h 0)
  refine ⟨C, fun h ↦ hg0 (by simpa [h] using hgC), fun hnc ↦ ?_⟩
  have h11 : (![1, 1] : Fin 2 → ℚ[X]) ∈ C :=
    hnc X ![1, 1] X_ne_zero (by rwa [show (X : ℚ[X]) • (![1, 1] : Fin 2 → ℚ[X]) = g from by
      ext ℓ; fin_cases ℓ <;> simp [g]])
  rw [Submodule.mem_span_singleton] at h11; obtain ⟨q, hq⟩ := h11
  have h0 := congrArg (fun p : ℚ[X] ↦ p.coeff 0) (congr_fun hq 0); simp [g] at h0

end Witnesses

end PaperLib.InformationTheory
