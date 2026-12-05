module

public import PaperLib.RingTheory.Gorenstein.Linkage
public import Mathlib.RingTheory.Regular.RegularSequence

import PaperLib.RingTheory.Ideal.Colon
import PaperLib.RingTheory.Regular.Transformation
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Peskine–Szpiro Mapping Cone Linkage and Linkage Equivalence Classes

Over any commutative ring `R`, this module develops:
- the explicit length-3 Koszul complex (`koszulD1`, `koszulD2Matrix`, `koszulD2`, `koszulD3`) and
  its exactness under weak regularity of `[f₁, f₂, f₃]`;
- the chain-homotopy colon formula (`mul_le_of_chainMap`, `colon_le_of_chainMap`,
  `colon_eq_of_chainMap`);
- the Peskine–Szpiro mapping cone linkage theorem (`exact_dualCone_of_chainMap`,
  `isLinkedMod_of_chainMap`) via an elementary three-step Rees cocycle vanishing argument;
- the basis-injection trimming theorem (`exact_trimmedDualCone`) and matrix-differential wrappers
  (`isLinkedMod_of_matrixChainMap`, `exact_trimmedDualCone_of_matrixChainMap`);
- linkage equivalence classes and licci ideals (`DirectlyLinked`, `InLinkageClass`,
  `IsCompleteIntersectionIdeal`, `InCompleteIntersectionLinkageClass`) with `RingEquiv` invariance
  and nontrivial polynomial witnesses.
-/

@[expose] public section

open Matrix
open scoped BigOperators Pointwise

namespace Ideal

section Koszul3

variable {R : Type*} [CommRing R]

/-- The degree-1 differential `(Fin 3 → R) →ₗ[R] R` of the length-3 Koszul complex on
`[f₁, f₂, f₃]`, sending `v ↦ v 0 * f₁ + v 1 * f₂ + v 2 * f₃`. -/
def koszulD1 (f₁ f₂ f₃ : R) : (Fin 3 → R) →ₗ[R] R where
  toFun v := v 0 * f₁ + v 1 * f₂ + v 2 * f₃
  map_add' _ _ := by simp only [Pi.add_apply]; ring
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp, grind =] theorem koszulD1_apply (f₁ f₂ f₃ : R) (v : Fin 3 → R) :
    koszulD1 f₁ f₂ f₃ v = v 0 * f₁ + v 1 * f₂ + v 2 * f₃ := rfl

/-- The `3 × 3` matrix `[[-f₂, -f₃, 0], [f₁, 0, -f₃], [0, f₁, f₂]]` of the degree-2 differential
of the length-3 Koszul complex on `[f₁, f₂, f₃]`. -/
def koszulD2Matrix (f₁ f₂ f₃ : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -f₂ | 0, 1 => -f₃ | 0, 2 => 0 | 1, 0 => f₁ | 1, 1 => 0 | 1, 2 => -f₃
    | 2, 0 => 0   | 2, 1 => f₁  | 2, 2 => f₂

theorem koszulD2Matrix_def (f₁ f₂ f₃ : R) : koszulD2Matrix f₁ f₂ f₃ = Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -f₂ | 0, 1 => -f₃ | 0, 2 => 0 | 1, 0 => f₁ | 1, 1 => 0 | 1, 2 => -f₃
    | 2, 0 => 0   | 2, 1 => f₁  | 2, 2 => f₂ := rfl

/-- The degree-2 differential `(Fin 3 → R) →ₗ[R] (Fin 3 → R)` of the length-3 Koszul complex on
`[f₁, f₂, f₃]`, given by left multiplication by `koszulD2Matrix f₁ f₂ f₃`. -/
def koszulD2 (f₁ f₂ f₃ : R) : (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  Matrix.mulVecLin (koszulD2Matrix f₁ f₂ f₃)

theorem koszulD2_def (f₁ f₂ f₃ : R) :
    koszulD2 f₁ f₂ f₃ = Matrix.mulVecLin (koszulD2Matrix f₁ f₂ f₃) := rfl

@[simp, grind =] theorem koszulD2_apply_zero (f₁ f₂ f₃ : R) (v : Fin 3 → R) :
    koszulD2 f₁ f₂ f₃ v 0 = -(f₂ * v 0) - f₃ * v 1 := by
  simp [koszulD2, koszulD2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

@[simp, grind =] theorem koszulD2_apply_one (f₁ f₂ f₃ : R) (v : Fin 3 → R) :
    koszulD2 f₁ f₂ f₃ v 1 = f₁ * v 0 - f₃ * v 2 := by
  simp [koszulD2, koszulD2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

@[simp, grind =] theorem koszulD2_apply_two (f₁ f₂ f₃ : R) (v : Fin 3 → R) :
    koszulD2 f₁ f₂ f₃ v 2 = f₁ * v 1 + f₂ * v 2 := by
  simp [koszulD2, koszulD2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The degree-3 differential `R →ₗ[R] (Fin 3 → R)` of the length-3 Koszul complex on
`[f₁, f₂, f₃]`, sending `r ↦ ![r * f₃, -(r * f₂), r * f₁]`. -/
def koszulD3 (f₁ f₂ f₃ : R) : R →ₗ[R] (Fin 3 → R) where
  toFun r := ![r * f₃, -(r * f₂), r * f₁]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem koszulD3_apply_zero (f₁ f₂ f₃ r : R) :
    koszulD3 f₁ f₂ f₃ r 0 = r * f₃ := rfl

@[simp, grind =] theorem koszulD3_apply_one (f₁ f₂ f₃ r : R) :
    koszulD3 f₁ f₂ f₃ r 1 = -(r * f₂) := rfl

@[simp, grind =] theorem koszulD3_apply_two (f₁ f₂ f₃ r : R) :
    koszulD3 f₁ f₂ f₃ r 2 = r * f₁ := rfl

/-- Complex condition `koszulD1 ∘ₗ koszulD2 = 0`. -/
@[simp] theorem koszulD1_comp_koszulD2 (f₁ f₂ f₃ : R) :
    koszulD1 f₁ f₂ f₃ ∘ₗ koszulD2 f₁ f₂ f₃ = 0 := LinearMap.ext fun v ↦ by
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, koszulD1_apply,
    koszulD2_apply_zero, koszulD2_apply_one, koszulD2_apply_two]; ring

/-- Complex condition `koszulD2 ∘ₗ koszulD3 = 0`. -/
@[simp] theorem koszulD2_comp_koszulD3 (f₁ f₂ f₃ : R) :
    koszulD2 f₁ f₂ f₃ ∘ₗ koszulD3 f₁ f₂ f₃ = 0 := LinearMap.ext fun r ↦ by
  ext i; fin_cases i <;> simp <;> ring

/-- The range of `koszulD1 f₁ f₂ f₃` equals `Ideal.ofList [f₁, f₂, f₃]`. -/
theorem range_koszulD1 (f₁ f₂ f₃ : R) :
    LinearMap.range (koszulD1 f₁ f₂ f₃) = Ideal.ofList [f₁, f₂, f₃] := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · rw [Ideal.ofList, Ideal.span_le]; intro x hx
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨![1, 0, 0], by simp⟩
    · exact ⟨![0, 1, 0], by simp⟩
    · exact ⟨![0, 0, 1], by simp⟩

private lemma isWeaklyRegular_three_unfold {f₁ f₂ f₃ : R}
    (hreg : RingTheory.Sequence.IsWeaklyRegular R [f₁, f₂, f₃]) :
    (∀ z : R, f₁ * z = 0 → z = 0) ∧
    (∀ z : R, (∃ a : R, f₂ * z = a * f₁) → ∃ b : R, z = b * f₁) ∧
    (∀ z : R, (∃ a b : R, f₃ * z = a * f₁ + b * f₂) → ∃ c d : R, z = c * f₁ + d * f₂) := by
  have hs0 : (Ideal.ofList ([] : List R) • ⊤ : Submodule R R) = (⊥ : Ideal R) := by
    rw [Ideal.ofList_nil, Submodule.bot_smul]
  have hs1 : (Ideal.ofList [f₁] • ⊤ : Submodule R R) = Ideal.span {f₁} := by
    rw [Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top]
  have hs2 : (Ideal.ofList [f₁, f₂] • ⊤ : Submodule R R) = Ideal.ofList [f₁, f₂] := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have hq0 : IsSMulRegular (R ⧸ (⊥ : Ideal R)) f₁ := hs0 ▸ hreg.regular_mod_prev 0 (by simp)
  have hq1 : IsSMulRegular (R ⧸ Ideal.span {f₁}) f₂ := hs1 ▸ hreg.regular_mod_prev 1 (by simp)
  have hq2 : IsSMulRegular (R ⧸ Ideal.ofList [f₁, f₂]) f₃ := hs2 ▸ hreg.regular_mod_prev 2 (by simp)
  refine ⟨fun z hz ↦ by simpa using (Ideal.isSMulRegular_quotient_iff.mp hq0) z (by simpa using hz),
    fun z ⟨a, ha⟩ ↦ ?_, fun z ⟨a, b, hab⟩ ↦ ?_⟩
  · obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ((Ideal.isSMulRegular_quotient_iff.mp hq1) z
      (by rw [ha, Ideal.mem_span_singleton]; exact ⟨a, mul_comm _ _⟩))
    exact ⟨b, hb.trans (mul_comm _ _)⟩
  · have hzmem := (Ideal.isSMulRegular_quotient_iff.mp hq2) z (by
      rw [hab]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ a (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ b (Ideal.subset_span (by simp))))
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, Submodule.mem_sup] at hzmem
    obtain ⟨_, hx, _, hy, hxy⟩ := hzmem
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hy
    exact ⟨c, d, by rw [← hxy]; ring⟩

/-- Under weak regularity of `[f₁, f₂, f₃]`, `koszulD3 f₁ f₂ f₃` is injective. -/
theorem ker_koszulD3_of_isWeaklyRegular {f₁ f₂ f₃ : R}
    (hreg : RingTheory.Sequence.IsWeaklyRegular R [f₁, f₂, f₃]) :
    LinearMap.ker (koszulD3 f₁ f₂ f₃) = ⊥ := by
  obtain ⟨hr1, -, -⟩ := isWeaklyRegular_three_unfold hreg
  rw [Submodule.eq_bot_iff]; intro r hr
  exact hr1 r (by rw [mul_comm]; exact congr_fun (LinearMap.mem_ker.mp hr) 2)

/-- Under weak regularity of `[f₁, f₂, f₃]`,
`ker (koszulD2 f₁ f₂ f₃) = range (koszulD3 f₁ f₂ f₃)`. -/
theorem ker_koszulD2_of_isWeaklyRegular {f₁ f₂ f₃ : R}
    (hreg : RingTheory.Sequence.IsWeaklyRegular R [f₁, f₂, f₃]) :
    LinearMap.ker (koszulD2 f₁ f₂ f₃) = LinearMap.range (koszulD3 f₁ f₂ f₃) := by
  obtain ⟨hr1, hr2, -⟩ := isWeaklyRegular_three_unfold hreg
  refine le_antisymm ?_ (LinearMap.range_le_ker_iff.mpr (koszulD2_comp_koszulD3 f₁ f₂ f₃))
  intro v hv
  have h1 : f₁ * v 0 - f₃ * v 2 = 0 := by simpa using congr_fun (LinearMap.mem_ker.mp hv) 1
  have h2 : f₁ * v 1 + f₂ * v 2 = 0 := by simpa using congr_fun (LinearMap.mem_ker.mp hv) 2
  obtain ⟨r, hr⟩ := hr2 (v 2) ⟨-v 1, by linear_combination h2⟩
  refine ⟨r, ?_⟩; ext i; fin_cases i
  · change r * f₃ = v 0
    linear_combination hr1 _ (show f₁ * (r * f₃ - v 0) = 0 by linear_combination -h1 - f₃ * hr)
  · change -(r * f₂) = v 1
    linear_combination -(hr1 _ (show f₁ * (v 1 + r * f₂) = 0 by linear_combination h2 - f₂ * hr))
  · exact hr.symm

/-- Under weak regularity of `[f₁, f₂, f₃]`,
`ker (koszulD1 f₁ f₂ f₃) = range (koszulD2 f₁ f₂ f₃)`. -/
theorem ker_koszulD1_of_isWeaklyRegular {f₁ f₂ f₃ : R}
    (hreg : RingTheory.Sequence.IsWeaklyRegular R [f₁, f₂, f₃]) :
    LinearMap.ker (koszulD1 f₁ f₂ f₃) = LinearMap.range (koszulD2 f₁ f₂ f₃) := by
  obtain ⟨hr1, hr2, hr3⟩ := isWeaklyRegular_three_unfold hreg
  refine le_antisymm ?_ (LinearMap.range_le_ker_iff.mpr (koszulD1_comp_koszulD2 f₁ f₂ f₃))
  intro v hv
  have hsum : v 0 * f₁ + v 1 * f₂ + v 2 * f₃ = 0 := LinearMap.mem_ker.mp hv
  obtain ⟨b, c, hbc⟩ := hr3 (v 2) ⟨-v 0, -v 1, by linear_combination hsum⟩
  have h12 : f₂ * (v 1 + c * f₃) = -(v 0 + b * f₃) * f₁ := by linear_combination hsum - f₃ * hbc
  obtain ⟨a, ha⟩ := hr2 (v 1 + c * f₃) ⟨-(v 0 + b * f₃), h12⟩
  refine ⟨![a, b, c], ?_⟩; ext i; fin_cases i
  · change koszulD2 f₁ f₂ f₃ ![a, b, c] 0 = v 0; rw [koszulD2_apply_zero]
    change -(f₂ * a) - f₃ * b = v 0
    linear_combination hr1 _ (show f₁ * (-(f₂ * a) - f₃ * b - v 0) = 0 by
      linear_combination -h12 + f₂ * ha)
  · change koszulD2 f₁ f₂ f₃ ![a, b, c] 1 = v 1; rw [koszulD2_apply_one]
    change f₁ * a - f₃ * c = v 1; linear_combination -ha
  · change koszulD2 f₁ f₂ f₃ ![a, b, c] 2 = v 2; rw [koszulD2_apply_two]
    change f₁ * b + f₂ * c = v 2; linear_combination -hbc

end Koszul3

section ChainHomotopyColon

variable {R : Type*} [CommRing R]

private lemma lift_pi_of_range_le {ι : Type*} [Finite ι]
    {N M : Type*} [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
    {g : (ι → R) →ₗ[R] M} {h : N →ₗ[R] M} (hle : LinearMap.range g ≤ LinearMap.range h) :
    ∃ s : (ι → R) →ₗ[R] N, h ∘ₗ s = g := by
  classical
  have := Fintype.ofFinite ι
  choose y hy using fun i : ι ↦ hle ⟨Pi.single i 1, rfl⟩
  refine ⟨LinearMap.lsum R (fun _ : ι ↦ R) R (fun i ↦ LinearMap.toSpanSingleton R N (y i)), ?_⟩
  ext i; simp [hy]

private lemma smul_mem_ideal_of_koszulD3 {f₁ f₂ f₃ : R} (s : (Fin 3 → R) →ₗ[R] R) :
    s (koszulD3 f₁ f₂ f₃ 1) ∈ Ideal.ofList [f₁, f₂, f₃] := by
  have hv : koszulD3 f₁ f₂ f₃ 1 =
      f₃ • Pi.single 0 1 + (-f₂) • Pi.single 1 1 + f₁ • Pi.single 2 1 := by
    ext i; fin_cases i <;> simp
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_right _ _ (Submodule.neg_mem _ (Ideal.subset_span (by simp)))))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

/-- **Automatic product containment**: given a comparison chain map `(α₁, α₂, α₃)` from the
length-3 Koszul complex on `[f₁, f₂, f₃]` into an exact length-3 free complex `(d₃, d₂, d₁)` with
`range d₁ = J`, the ideal `K = Ideal.ofList [f₁, f₂, f₃] ⊔ Ideal.span (Set.range (α₃ 1))`
satisfies `K * J ≤ Ideal.ofList [f₁, f₂, f₃]`. -/
theorem mul_le_of_chainMap {n₁ n₂ n₃ : ℕ}
    {d₁ : (Fin n₁ → R) →ₗ[R] R} {d₂ : (Fin n₂ → R) →ₗ[R] (Fin n₁ → R)}
    {d₃ : (Fin n₃ → R) →ₗ[R] (Fin n₂ → R)}
    (hd₃ : LinearMap.ker d₃ = ⊥) (hd₂ : LinearMap.ker d₂ = LinearMap.range d₃)
    (hd₁ : LinearMap.ker d₁ = LinearMap.range d₂)
    {f₁ f₂ f₃ : R} {α₂ : (Fin 3 → R) →ₗ[R] (Fin n₂ → R)} {α₃ : R →ₗ[R] (Fin n₃ → R)}
    (hα₃ : d₃ ∘ₗ α₃ = α₂ ∘ₗ koszulD3 f₁ f₂ f₃) :
    (Ideal.ofList [f₁, f₂, f₃] ⊔ Ideal.span (Set.range (α₃ 1))) * LinearMap.range d₁ ≤
      Ideal.ofList [f₁, f₂, f₃] := by
  set L : Ideal R := Ideal.ofList [f₁, f₂, f₃]
  rw [Ideal.mul_le]; intro r hr j hj
  rw [Submodule.mem_sup] at hr; obtain ⟨l, hl, t, ht, rfl⟩ := hr
  rw [add_mul]; refine Ideal.add_mem _ (Ideal.mul_mem_right j L hl) ?_
  have hspan : Ideal.span (Set.range (α₃ 1)) ≤ L.colon (Set.singleton j) := by
    rw [Ideal.span_le]; rintro _ ⟨k, rfl⟩
    change α₃ 1 k ∈ L.colon (Set.singleton j)
    rw [Submodule.mem_colon]; intro x hx; rw [Set.mem_singleton_iff.mp hx]; simp only [smul_eq_mul]
    obtain ⟨w, hw⟩ := hj
    let h₀ : R →ₗ[R] (Fin n₁ → R) := LinearMap.toSpanSingleton R (Fin n₁ → R) w
    have hh₀ : d₁ ∘ₗ h₀ = j • LinearMap.id := by ext; simp [h₀, hw]
    obtain ⟨h₁, hh₁⟩ := lift_pi_of_range_le (g := j • LinearMap.id - h₀ ∘ₗ d₁) (h := d₂) (by
      rw [← hd₁]; rintro _ ⟨x, rfl⟩
      have h0 : d₁ (h₀ (d₁ x)) = j • d₁ x := LinearMap.congr_fun hh₀ (d₁ x)
      simp [LinearMap.mem_ker, h0])
    obtain ⟨h₂, hh₂⟩ := lift_pi_of_range_le (g := j • LinearMap.id - h₁ ∘ₗ d₂) (h := d₃) (by
      rw [← hd₂]; rintro _ ⟨x, rfl⟩
      have hd₁₂ : d₁ (d₂ x) = 0 := by rw [← LinearMap.mem_ker, hd₁]; exact ⟨x, rfl⟩
      have h1 : d₂ (h₁ (d₂ x)) = j • d₂ x := by simpa [hd₁₂] using LinearMap.congr_fun hh₁ (d₂ x)
      simp [LinearMap.mem_ker, h1])
    have h₂d₃ : h₂ ∘ₗ d₃ = j • LinearMap.id := LinearMap.ext fun x ↦ by
      have hd₂₃ : d₂ (d₃ x) = 0 := by rw [← LinearMap.mem_ker, hd₂]; exact ⟨x, rfl⟩
      have hsub : d₃ (h₂ (d₃ x)) = j • d₃ x := by simpa [hd₂₃] using LinearMap.congr_fun hh₂ (d₃ x)
      have hker : h₂ (d₃ x) - j • x ∈ LinearMap.ker d₃ := by
        rw [LinearMap.mem_ker, map_sub, map_smul, hsub, sub_self]
      rw [hd₃, Submodule.mem_bot] at hker; exact sub_eq_zero.mp hker
    have h1 : h₂ (d₃ (α₃ 1)) = j • α₃ 1 := LinearMap.congr_fun h₂d₃ (α₃ 1)
    rw [show d₃ (α₃ 1) = α₂ (koszulD3 f₁ f₂ f₃ 1) from LinearMap.congr_fun hα₃ 1] at h1
    have hmul : α₃ 1 k * j = (LinearMap.proj k ∘ₗ h₂ ∘ₗ α₂) (koszulD3 f₁ f₂ f₃ 1) := by
      have h3 := congr_fun h1 k; simp only [Pi.smul_apply, smul_eq_mul] at h3
      rw [mul_comm]; exact h3.symm
    rw [hmul]; exact smul_mem_ideal_of_koszulD3 (LinearMap.proj k ∘ₗ h₂ ∘ₗ α₂)
  simpa [smul_eq_mul, mul_comm] using Submodule.mem_colon.mp (hspan ht) j rfl

/-- **Chain-homotopy colon upper bound**: if `[f₁, f₂, f₃]` is weakly regular on `R` and
`(α₁, α₂, α₃)` is a comparison chain map from the length-3 Koszul complex to a free complex
`(d₃, d₂, d₁)` with `d₁ ∘ₗ d₂ = 0`, `d₂ ∘ₗ d₃ = 0`, and `d₁ ∘ₗ α₁ = koszulD1 f₁ f₂ f₃`, then
`(Ideal.ofList [f₁, f₂, f₃]).colon (LinearMap.range d₁) ≤
Ideal.ofList [f₁, f₂, f₃] ⊔ Ideal.span (Set.range (α₃ 1))`. -/
theorem colon_le_of_chainMap {n₁ n₂ n₃ : ℕ}
    {d₁ : (Fin n₁ → R) →ₗ[R] R} {d₂ : (Fin n₂ → R) →ₗ[R] (Fin n₁ → R)}
    {d₃ : (Fin n₃ → R) →ₗ[R] (Fin n₂ → R)}
    (hd₁₂ : d₁ ∘ₗ d₂ = 0) (hd₂₃ : d₂ ∘ₗ d₃ = 0)
    {f₁ f₂ f₃ : R} (hreg : RingTheory.Sequence.IsWeaklyRegular R [f₁, f₂, f₃])
    {α₁ : (Fin 3 → R) →ₗ[R] (Fin n₁ → R)} {α₂ : (Fin 3 → R) →ₗ[R] (Fin n₂ → R)}
    {α₃ : R →ₗ[R] (Fin n₃ → R)}
    (hα₁ : d₁ ∘ₗ α₁ = koszulD1 f₁ f₂ f₃) (hα₂ : d₂ ∘ₗ α₂ = α₁ ∘ₗ koszulD2 f₁ f₂ f₃)
    (hα₃ : d₃ ∘ₗ α₃ = α₂ ∘ₗ koszulD3 f₁ f₂ f₃) :
    (Ideal.ofList [f₁, f₂, f₃]).colon (LinearMap.range d₁ : Set R) ≤
      Ideal.ofList [f₁, f₂, f₃] ⊔ Ideal.span (Set.range (α₃ 1)) := by
  set δ₁ := koszulD1 f₁ f₂ f₃; set δ₂ := koszulD2 f₁ f₂ f₃; set δ₃ := koszulD3 f₁ f₂ f₃
  have hker₃ : LinearMap.ker δ₃ = ⊥ := ker_koszulD3_of_isWeaklyRegular hreg
  have hker₂ : LinearMap.ker δ₂ = LinearMap.range δ₃ := ker_koszulD2_of_isWeaklyRegular hreg
  have hker₁ : LinearMap.ker δ₁ = LinearMap.range δ₂ := ker_koszulD1_of_isWeaklyRegular hreg
  intro r hr
  obtain ⟨β₁, hβ₁⟩ := lift_pi_of_range_le (g := r • d₁) (h := δ₁) (by
    rw [range_koszulD1]; rintro _ ⟨x, rfl⟩; exact Ideal.mem_colon_set_iff.mp hr (d₁ x) ⟨x, rfl⟩)
  obtain ⟨β₂, hβ₂⟩ := lift_pi_of_range_le (g := β₁ ∘ₗ d₂) (h := δ₂) (by
    rw [← hker₁]; rintro _ ⟨x, rfl⟩
    have h2 : d₁ (d₂ x) = 0 := LinearMap.congr_fun hd₁₂ x
    simpa [h2] using LinearMap.congr_fun hβ₁ (d₂ x))
  obtain ⟨β₃, hβ₃⟩ := lift_pi_of_range_le (g := β₂ ∘ₗ d₃) (h := δ₃) (by
    rw [← hker₂]; rintro _ ⟨x, rfl⟩
    have h2 : d₂ (d₃ x) = 0 := LinearMap.congr_fun hd₂₃ x
    simpa [h2] using LinearMap.congr_fun hβ₂ (d₃ x))
  obtain ⟨s₁, hs₁⟩ := lift_pi_of_range_le (g := β₁ ∘ₗ α₁ - r • LinearMap.id) (h := δ₂) (by
    rw [← hker₁]; rintro _ ⟨x, rfl⟩
    have h1 : δ₁ (β₁ (α₁ x)) = r • d₁ (α₁ x) := LinearMap.congr_fun hβ₁ (α₁ x)
    have h2 : d₁ (α₁ x) = δ₁ x := LinearMap.congr_fun hα₁ x
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_sub, map_smul, h1, h2, sub_self])
  obtain ⟨s₂, hs₂⟩ := lift_pi_of_range_le
      (g := β₂ ∘ₗ α₂ - r • LinearMap.id - s₁ ∘ₗ δ₂) (h := δ₃) (by
    rw [← hker₂]; rintro _ ⟨x, rfl⟩
    have h1 : δ₂ (β₂ (α₂ x)) = β₁ (d₂ (α₂ x)) := LinearMap.congr_fun hβ₂ (α₂ x)
    have h2 : d₂ (α₂ x) = α₁ (δ₂ x) := LinearMap.congr_fun hα₂ x
    have h3 : δ₂ (s₁ (δ₂ x)) = β₁ (α₁ (δ₂ x)) - r • δ₂ x := LinearMap.congr_fun hs₁ (δ₂ x)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_sub, map_smul,
      h1, h2, h3]; abel)
  have hker_eq : (β₃ (α₃ 1) - r - s₂ (δ₃ 1)) ∈ LinearMap.ker δ₃ := by
    have h1 : δ₃ (β₃ (α₃ 1)) = β₂ (d₃ (α₃ 1)) := LinearMap.congr_fun hβ₃ (α₃ 1)
    have h2 : d₃ (α₃ 1) = α₂ (δ₃ 1) := LinearMap.congr_fun hα₃ 1
    have h4 : δ₂ (δ₃ 1) = 0 := LinearMap.congr_fun (koszulD2_comp_koszulD3 f₁ f₂ f₃) 1
    have h3 : δ₃ (s₂ (δ₃ 1)) = β₂ (α₂ (δ₃ 1)) - r • δ₃ 1 := by
      simpa [h4] using LinearMap.congr_fun hs₂ (δ₃ 1)
    have hδr : δ₃ r = r • δ₃ 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [LinearMap.mem_ker, map_sub, map_sub, h1, h2, h3, hδr]; abel
  rw [hker₃, Submodule.mem_bot] at hker_eq
  rw [show r = β₃ (α₃ 1) + -(s₂ (δ₃ 1)) by linear_combination -hker_eq]
  refine Ideal.add_mem _ (Ideal.mem_sup_right ?_)
    (Submodule.neg_mem _ (Ideal.mem_sup_left (smul_mem_ideal_of_koszulD3 s₂)))
  have hv : α₃ 1 = ∑ k : Fin n₃, (α₃ 1 k) • Pi.single k (1 : R) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hdecomp : β₃ (α₃ 1) = ∑ k : Fin n₃, (α₃ 1 k) * β₃ (Pi.single k 1) := by
    conv_lhs => rw [hv, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
  rw [hdecomp]
  exact Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨k, rfl⟩)

/-- **Exact chain-homotopy colon formula**: under weak regularity of `[f₁, f₂, f₃]` and a
comparison chain map `(α₁, α₂, α₃)` into an exact length-3 free resolution `(d₃, d₂, d₁)` of
`J = LinearMap.range d₁`, the colon `(Ideal.ofList [f₁, f₂, f₃]).colon J` equals
`Ideal.ofList [f₁, f₂, f₃] ⊔ Ideal.span (Set.range (α₃ 1))`. -/
theorem colon_eq_of_chainMap {n₁ n₂ n₃ : ℕ}
    {d₁ : (Fin n₁ → R) →ₗ[R] R} {d₂ : (Fin n₂ → R) →ₗ[R] (Fin n₁ → R)}
    {d₃ : (Fin n₃ → R) →ₗ[R] (Fin n₂ → R)}
    (hd₃ : LinearMap.ker d₃ = ⊥) (hd₂ : LinearMap.ker d₂ = LinearMap.range d₃)
    (hd₁ : LinearMap.ker d₁ = LinearMap.range d₂)
    {f₁ f₂ f₃ : R} (hreg : RingTheory.Sequence.IsWeaklyRegular R [f₁, f₂, f₃])
    {α₁ : (Fin 3 → R) →ₗ[R] (Fin n₁ → R)} {α₂ : (Fin 3 → R) →ₗ[R] (Fin n₂ → R)}
    {α₃ : R →ₗ[R] (Fin n₃ → R)}
    (hα₁ : d₁ ∘ₗ α₁ = koszulD1 f₁ f₂ f₃) (hα₂ : d₂ ∘ₗ α₂ = α₁ ∘ₗ koszulD2 f₁ f₂ f₃)
    (hα₃ : d₃ ∘ₗ α₃ = α₂ ∘ₗ koszulD3 f₁ f₂ f₃) :
    (Ideal.ofList [f₁, f₂, f₃]).colon (LinearMap.range d₁ : Set R) =
      Ideal.ofList [f₁, f₂, f₃] ⊔ Ideal.span (Set.range (α₃ 1)) :=
  le_antisymm
    (colon_le_of_chainMap (LinearMap.range_le_ker_iff.mp hd₁.ge)
      (LinearMap.range_le_ker_iff.mp hd₂.ge) hreg hα₁ hα₂ hα₃)
    (Ideal.le_colon_set_iff.mpr (mul_le_of_chainMap hd₃ hd₂ hd₁ hα₃))

end ChainHomotopyColon

section MappingConeLinkage

variable {R : Type*} [CommRing R]

/-! ### Block-Sum Linear Map Combinators and Elementary Rees Cocycle Vanishing -/

private def sumElimLin {A : Type*} [AddCommGroup A] [Module R A] {ι₁ ι₂ : Type*}
    (f : A →ₗ[R] (ι₁ → R)) (g : A →ₗ[R] (ι₂ → R)) : A →ₗ[R] (ι₁ ⊕ ι₂ → R) where
  toFun a := Sum.elim (f a) (g a)
  map_add' _ _ := by ext t; cases t <;> simp
  map_smul' _ _ := by ext t; cases t <;> simp

private def sumCompLin {ι₁ ι₂ : Type*} {B : Type*} [AddCommGroup B] [Module R B]
    (f : (ι₁ → R) →ₗ[R] B) (g : (ι₂ → R) →ₗ[R] B) : (ι₁ ⊕ ι₂ → R) →ₗ[R] B where
  toFun w := f (w ∘ Sum.inl) + g (w ∘ Sum.inr)
  map_add' w₁ w₂ := by
    change f ((w₁ ∘ Sum.inl) + (w₂ ∘ Sum.inl)) + g ((w₁ ∘ Sum.inr) + (w₂ ∘ Sum.inr)) = _
    rw [map_add, map_add]; abel
  map_smul' s w := by
    change f (s • (w ∘ Sum.inl)) + g (s • (w ∘ Sum.inr)) = _
    rw [map_smul, map_smul, smul_add]; rfl

private lemma rees_cocycle_0 {M A B : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {u₁ : B →ₗ[R] A} {f : R} (hf : IsSMulRegular M f)
    (hkill : ∀ a : A, f • a ∈ LinearMap.range u₁)
    (ψ : A →ₗ[R] M) (hψ : ψ ∘ₗ u₁ = 0) : ψ = 0 := LinearMap.ext fun a ↦ by
  obtain ⟨b, hb⟩ := hkill a
  have h1 : f • ψ a = 0 := by rw [← map_smul, ← hb]; exact LinearMap.congr_fun hψ b
  exact hf (h1.trans (smul_zero f).symm)

private lemma divide_smul_lin {M A : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup A] [Module R A] {f : R} (hf : IsSMulRegular M f)
    (T : A →ₗ[R] M) (hdiv : ∀ a : A, T a ∈ (f • (⊤ : Submodule R M))) :
    ∃ φ : A →ₗ[R] M, f • φ = T := by
  have hex : ∀ a : A, ∃ m : M, f • m = T a := fun a ↦ by
    obtain ⟨m, -, hm⟩ := (Submodule.mem_smul_pointwise_iff_exists (T a) f ⊤).mp (hdiv a)
    exact ⟨m, hm⟩
  choose φ hφ using hex
  refine ⟨{ toFun := φ
            map_add' := fun a₁ a₂ ↦ hf (by
              change f • φ (a₁ + a₂) = f • (φ a₁ + φ a₂); rw [smul_add, hφ, hφ, hφ, map_add])
            map_smul' := fun r a ↦ hf (by
              simp only [RingHom.id_apply]; change f • φ (r • a) = f • (r • φ a)
              rw [smul_comm, hφ, hφ, map_smul]) },
    LinearMap.ext fun a ↦ hφ a⟩

private lemma rees_cocycle_1 {M A B C : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {u₁ : B →ₗ[R] A} {u₂ : C →ₗ[R] B} {f₁ f₂ : R}
    (hf₁ : IsSMulRegular M f₁) (hf₂ : IsSMulRegular (QuotSMulTop f₁ M) f₂)
    (hex₁ : LinearMap.ker u₁ = LinearMap.range u₂)
    (hkill₁ : ∀ a : A, f₁ • a ∈ LinearMap.range u₁)
    (hkill₂ : ∀ a : A, f₂ • a ∈ LinearMap.range u₁)
    (ψ : B →ₗ[R] M) (hψ : ψ ∘ₗ u₂ = 0) : ∃ φ : A →ₗ[R] M, ψ = φ ∘ₗ u₁ := by
  have hwd : ∀ a : A, ∀ b₁ b₂ : B, u₁ b₁ = f₁ • a → u₁ b₂ = f₁ • a → ψ b₁ = ψ b₂ := by
    intro a b₁ b₂ hb₁ hb₂
    have hker : b₁ - b₂ ∈ LinearMap.ker u₁ := by rw [LinearMap.mem_ker, map_sub, hb₁, hb₂, sub_self]
    rw [hex₁] at hker; obtain ⟨c, hc⟩ := hker
    have h0 : ψ (b₁ - b₂) = 0 := by rw [← hc]; exact LinearMap.congr_fun hψ c
    exact sub_eq_zero.mp (by rwa [map_sub] at h0)
  choose lift₁ hlift₁ using hkill₁
  let Φ : A →ₗ[R] M :=
    { toFun := fun a ↦ ψ (lift₁ a)
      map_add' := fun a₁ a₂ ↦ by
        rw [← map_add]; exact hwd (a₁ + a₂) _ (lift₁ a₁ + lift₁ a₂) (hlift₁ (a₁ + a₂))
          (by rw [map_add, hlift₁, hlift₁, smul_add])
      map_smul' := fun r a ↦ by
        simp only [RingHom.id_apply]; rw [← map_smul]
        exact hwd (r • a) _ (r • lift₁ a) (hlift₁ (r • a)) (by rw [map_smul, hlift₁, smul_comm]) }
  have hΦu₁ : Φ ∘ₗ u₁ = f₁ • ψ := LinearMap.ext fun b ↦ by
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← map_smul]; exact hwd (u₁ b) _ (f₁ • b) (hlift₁ (u₁ b)) (map_smul u₁ f₁ b)
  let π : M →ₗ[R] QuotSMulTop f₁ M := Submodule.mkQ _
  have hπΦ0 : π ∘ₗ Φ = 0 := rees_cocycle_0 hf₂ hkill₂ (π ∘ₗ Φ) <| LinearMap.ext fun b ↦ by
    have h1 : Φ (u₁ b) = f₁ • ψ b := LinearMap.congr_fun hΦu₁ b
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, h1]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.smul_mem_pointwise_smul (ψ b) f₁ ⊤ trivial)
  obtain ⟨φ, hφ⟩ := divide_smul_lin hf₁ Φ fun a ↦
    (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun hπΦ0 a)
  exact ⟨φ, LinearMap.ext fun b ↦ hf₁
    ((LinearMap.congr_fun hΦu₁ b).symm.trans (LinearMap.congr_fun hφ (u₁ b)).symm)⟩

private lemma rees_cocycle_2 {M : Type*} [AddCommGroup M] [Module R M]
    {ιA ιB ιC : Type*} [Finite ιA] [Finite ιB] [Finite ιC]
    {D : Type*} [AddCommGroup D] [Module R D]
    {u₁ : (ιB → R) →ₗ[R] (ιA → R)} {u₂ : (ιC → R) →ₗ[R] (ιB → R)} {u₃ : D →ₗ[R] (ιC → R)}
    {f₁ f₂ f₃ : R} (hf₁ : IsSMulRegular M f₁) (hf₂ : IsSMulRegular (QuotSMulTop f₁ M) f₂)
    (hf₃ : IsSMulRegular (QuotSMulTop f₂ (QuotSMulTop f₁ M)) f₃)
    (hex₁ : LinearMap.ker u₁ = LinearMap.range u₂) (hex₂ : LinearMap.ker u₂ = LinearMap.range u₃)
    (hkill₁ : ∀ a : ιA → R, f₁ • a ∈ LinearMap.range u₁)
    (hkill₂ : ∀ a : ιA → R, f₂ • a ∈ LinearMap.range u₁)
    (hkill₃ : ∀ a : ιA → R, f₃ • a ∈ LinearMap.range u₁)
    (ψ : (ιC → R) →ₗ[R] M) (hψ : ψ ∘ₗ u₃ = 0) : ∃ φ : (ιB → R) →ₗ[R] M, ψ = φ ∘ₗ u₂ := by
  obtain ⟨s₀, hs₀⟩ := lift_pi_of_range_le (g := f₁ • (LinearMap.id : (ιA → R) →ₗ[R] (ιA → R)))
    (h := u₁) (by rintro _ ⟨a, rfl⟩; exact hkill₁ a)
  obtain ⟨s₁, hs₁⟩ := lift_pi_of_range_le (g := f₁ • LinearMap.id - s₀ ∘ₗ u₁) (h := u₂) (by
    rw [← hex₁]; rintro _ ⟨b, rfl⟩
    have h1 : u₁ (s₀ (u₁ b)) = f₁ • u₁ b := LinearMap.congr_fun hs₀ (u₁ b)
    simp [LinearMap.mem_ker, h1])
  obtain ⟨s₂, hs₂⟩ := lift_pi_of_range_le (g := f₁ • LinearMap.id - s₁ ∘ₗ u₂) (h := u₃) (by
    rw [← hex₂]; rintro _ ⟨c, rfl⟩
    have hu₁₂ : u₁ (u₂ c) = 0 := by rw [← LinearMap.mem_ker, hex₁]; exact ⟨c, rfl⟩
    have h1 : u₂ (s₁ (u₂ c)) = f₁ • u₂ c := by simpa [hu₁₂] using LinearMap.congr_fun hs₁ (u₂ c)
    simp [LinearMap.mem_ker, h1])
  let θ : (ιB → R) →ₗ[R] M := ψ ∘ₗ s₁
  have hθu₂ : θ ∘ₗ u₂ = f₁ • ψ := LinearMap.ext fun c ↦ by
    have h1 : u₃ (s₂ c) = f₁ • c - s₁ (u₂ c) := LinearMap.congr_fun hs₂ c
    have h2 : ψ (u₃ (s₂ c)) = 0 := LinearMap.congr_fun hψ (s₂ c)
    have h3 : s₁ (u₂ c) = f₁ • c - u₃ (s₂ c) := by rw [h1]; abel
    simp only [θ, LinearMap.comp_apply, LinearMap.smul_apply, h3, map_sub, map_smul, h2, sub_zero]
  let π : M →ₗ[R] QuotSMulTop f₁ M := Submodule.mkQ _
  obtain ⟨ηbar, hηbar⟩ := rees_cocycle_1 hf₂ hf₃ hex₁ hkill₂ hkill₃ (π ∘ₗ θ) <|
    LinearMap.ext fun c ↦ by
      have h1 : θ (u₂ c) = f₁ • ψ c := LinearMap.congr_fun hθu₂ c
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, h1]
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        (Submodule.smul_mem_pointwise_smul (ψ c) f₁ ⊤ trivial)
  obtain ⟨η, hη⟩ := lift_pi_of_range_le (g := ηbar) (h := π)
    (by rw [LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)]; exact le_top)
  obtain ⟨φ, hφ⟩ := divide_smul_lin hf₁ (θ - η ∘ₗ u₁) fun b ↦ by
    refine (Submodule.Quotient.mk_eq_zero _).mp ?_
    change π (θ b - (η ∘ₗ u₁) b) = 0; rw [map_sub]
    have h1 : π (θ b) = ηbar (u₁ b) := LinearMap.congr_fun hηbar b
    have h2 : π (η (u₁ b)) = ηbar (u₁ b) := LinearMap.congr_fun hη (u₁ b)
    change π (θ b) - π (η (u₁ b)) = 0; rw [h1, h2, sub_self]
  refine ⟨φ, LinearMap.ext fun c ↦ hf₁ ?_⟩
  have hu₁₂ : u₁ (u₂ c) = 0 := by rw [← LinearMap.mem_ker, hex₁]; exact ⟨c, rfl⟩
  have h1 : θ (u₂ c) = f₁ • ψ c := LinearMap.congr_fun hθu₂ c
  have h2 : f₁ • φ (u₂ c) = θ (u₂ c) - η (u₁ (u₂ c)) := LinearMap.congr_fun hφ (u₂ c)
  rw [hu₁₂, map_zero, sub_zero, h1] at h2; exact h2.symm

/-! ### Dual Linear Maps and Reduced Dual Mapping Cone -/

/-- The coordinate-transpose dual linear map `(κ → R) →ₗ[R] (ι → R)` of
`T : (ι → R) →ₗ[R] (κ → R)`, defined by `(dualPi T y) i = ∑ j, T (Pi.single i 1) j * y j`. -/
def dualPi {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (T : (ι → R) →ₗ[R] (κ → R)) : (κ → R) →ₗ[R] (ι → R) where
  toFun y i := ∑ j : κ, T (Pi.single i 1) j * y j
  map_add' _ _ := by ext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem dualPi_apply {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (T : (ι → R) →ₗ[R] (κ → R)) (y : κ → R) (i : ι) :
    dualPi T y i = ∑ j : κ, T (Pi.single i 1) j * y j := rfl

private lemma dotProduct_dualPi {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (T : (ι → R) →ₗ[R] (κ → R)) (x : ι → R) (y : κ → R) :
    ∑ i : ι, x i * dualPi T y i = ∑ j : κ, T x j * y j := by
  have hx : x = ∑ i : ι, x i • Pi.single i (1 : R) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, dualPi_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private def dotLin {ι : Type*} [Fintype ι] (v : ι → R) : (ι → R) →ₗ[R] R where
  toFun x := ∑ i : ι, x i * v i
  map_add' _ _ := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotLin_eq_iff {ι : Type*} [Fintype ι] {v w : ι → R} :
    dotLin v = dotLin w ↔ v = w := by
  classical
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by rw [h]⟩
  simpa [dotLin, Pi.single_apply] using LinearMap.congr_fun h (Pi.single i 1)

private lemma dotLin_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → R) :
    dotLin v = 0 ↔ v = 0 := by
  have h0 : (0 : (ι → R) →ₗ[R] R) = dotLin 0 := LinearMap.ext fun x ↦ by simp [dotLin]
  rw [h0, dotLin_eq_iff]

private lemma exists_dotLin_eq {ι : Type*} [Fintype ι] (φ : (ι → R) →ₗ[R] R) :
    ∃ v : ι → R, dotLin v = φ := by
  classical
  exact ⟨fun i ↦ φ (Pi.single i 1), by ext i; simp [dotLin, Pi.single_apply]⟩

/-- The degree-1 differential `(Fin 3 ⊕ Fin n₃ → R) →ₗ[R] R` of the reduced dual mapping cone
of a comparison chain map `(α₁, α₂, α₃)`. -/
def dualConeD1 {n₃ : ℕ} (f₁ f₂ f₃ : R) (α₃ : R →ₗ[R] (Fin n₃ → R)) :
    (Fin 3 ⊕ Fin n₃ → R) →ₗ[R] R where
  toFun z := z (Sum.inl 0) * f₃ - z (Sum.inl 1) * f₂ + z (Sum.inl 2) * f₁ -
    ∑ k : Fin n₃, α₃ 1 k * z (Sum.inr k)
  map_add' _ _ := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  map_smul' r z := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum : ∑ k : Fin n₃, α₃ 1 k * (r * z (Sum.inr k)) =
        r * ∑ k : Fin n₃, α₃ 1 k * z (Sum.inr k) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; ring

@[simp, grind =] theorem dualConeD1_apply {n₃ : ℕ} (f₁ f₂ f₃ : R) (α₃ : R →ₗ[R] (Fin n₃ → R))
    (z : Fin 3 ⊕ Fin n₃ → R) :
    dualConeD1 f₁ f₂ f₃ α₃ z = z (Sum.inl 0) * f₃ - z (Sum.inl 1) * f₂ + z (Sum.inl 2) * f₁ -
      ∑ k : Fin n₃, α₃ 1 k * z (Sum.inr k) := rfl

/-- The degree-2 differential `(Fin 3 ⊕ Fin n₂ → R) →ₗ[R] (Fin 3 ⊕ Fin n₃ → R)` of the reduced
dual mapping cone, with block form `[[ -δ₂ᵀ, α₂ᵀ ], [ 0, d₃ᵀ ]]`. -/
def dualConeD2 {n₂ n₃ : ℕ} (f₁ f₂ f₃ : R)
    (d₃ : (Fin n₃ → R) →ₗ[R] (Fin n₂ → R)) (α₂ : (Fin 3 → R) →ₗ[R] (Fin n₂ → R)) :
    (Fin 3 ⊕ Fin n₂ → R) →ₗ[R] (Fin 3 ⊕ Fin n₃ → R) where
  toFun w := Sum.elim
    (fun k ↦ -dualPi (koszulD2 f₁ f₂ f₃) (w ∘ Sum.inl) k + dualPi α₂ (w ∘ Sum.inr) k)
    (fun k ↦ dualPi d₃ (w ∘ Sum.inr) k)
  map_add' w₁ w₂ := by
    ext t; cases t with
    | inl k =>
      change -dualPi (koszulD2 f₁ f₂ f₃) ((w₁ ∘ Sum.inl) + (w₂ ∘ Sum.inl)) k +
        dualPi α₂ ((w₁ ∘ Sum.inr) + (w₂ ∘ Sum.inr)) k = _
      simp only [map_add, Pi.add_apply, Sum.elim_inl]; ring
    | inr k =>
      change dualPi d₃ ((w₁ ∘ Sum.inr) + (w₂ ∘ Sum.inr)) k = _
      simp only [map_add, Pi.add_apply, Sum.elim_inr]
  map_smul' s w := by
    ext t; cases t with
    | inl k =>
      change -dualPi (koszulD2 f₁ f₂ f₃) (s • (w ∘ Sum.inl)) k +
        dualPi α₂ (s • (w ∘ Sum.inr)) k = _
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Sum.elim_inl]; ring
    | inr k =>
      change dualPi d₃ (s • (w ∘ Sum.inr)) k = _
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Sum.elim_inr]

@[simp, grind =] theorem dualConeD2_apply_inl {n₂ n₃ : ℕ} (f₁ f₂ f₃ : R)
    (d₃ : (Fin n₃ → R) →ₗ[R] (Fin n₂ → R)) (α₂ : (Fin 3 → R) →ₗ[R] (Fin n₂ → R))
    (w : Fin 3 ⊕ Fin n₂ → R) (k : Fin 3) :
    dualConeD2 f₁ f₂ f₃ d₃ α₂ w (Sum.inl k) =
      -dualPi (koszulD2 f₁ f₂ f₃) (w ∘ Sum.inl) k + dualPi α₂ (w ∘ Sum.inr) k := rfl

@[simp, grind =] theorem dualConeD2_apply_inr {n₂ n₃ : ℕ} (f₁ f₂ f₃ : R)
    (d₃ : (Fin n₃ → R) →ₗ[R] (Fin n₂ → R)) (α₂ : (Fin 3 → R) →ₗ[R] (Fin n₂ → R))
    (w : Fin 3 ⊕ Fin n₂ → R) (k : Fin n₃) :
    dualConeD2 f₁ f₂ f₃ d₃ α₂ w (Sum.inr k) = dualPi d₃ (w ∘ Sum.inr) k := rfl

/-- The degree-3 differential `(Fin n₁ → R) →ₗ[R] (Fin 3 ⊕ Fin n₂ → R)` of the reduced dual
mapping cone, with block form `[ α₁ᵀ ; d₂ᵀ ]`. -/
def dualConeD3 {n₁ n₂ : ℕ}
    (d₂ : (Fin n₂ → R) →ₗ[R] (Fin n₁ → R)) (α₁ : (Fin 3 → R) →ₗ[R] (Fin n₁ → R)) :
    (Fin n₁ → R) →ₗ[R] (Fin 3 ⊕ Fin n₂ → R) where
  toFun v := Sum.elim (dualPi α₁ v) (dualPi d₂ v)
  map_add' _ _ := by ext t; cases t <;> simp
  map_smul' _ _ := by ext t; cases t <;> simp

@[simp, grind =] theorem dualConeD3_apply_inl {n₁ n₂ : ℕ}
    (d₂ : (Fin n₂ → R) →ₗ[R] (Fin n₁ → R)) (α₁ : (Fin 3 → R) →ₗ[R] (Fin n₁ → R))
    (v : Fin n₁ → R) (k : Fin 3) : dualConeD3 d₂ α₁ v (Sum.inl k) = dualPi α₁ v k := rfl

@[simp, grind =] theorem dualConeD3_apply_inr {n₁ n₂ : ℕ}
    (d₂ : (Fin n₂ → R) →ₗ[R] (Fin n₁ → R)) (α₁ : (Fin 3 → R) →ₗ[R] (Fin n₁ → R))
    (v : Fin n₁ → R) (k : Fin n₂) : dualConeD3 d₂ α₁ v (Sum.inr k) = dualPi d₂ v k := rfl

/-- The range of `dualConeD1 f₁ f₂ f₃ α₃` equals
`Ideal.ofList [f₁, f₂, f₃] ⊔ Ideal.span (Set.range (α₃ 1))`. -/
theorem range_dualConeD1 {n₃ : ℕ} (f₁ f₂ f₃ : R) (α₃ : R →ₗ[R] (Fin n₃ → R)) :
    LinearMap.range (dualConeD1 f₁ f₂ f₃ α₃) =
      Ideal.ofList [f₁, f₂, f₃] ⊔ Ideal.span (Set.range (α₃ 1)) := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨z, rfl⟩
    refine Ideal.sub_mem _ (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right ?_)
    · exact Ideal.add_mem _ (Ideal.sub_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · exact Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · rw [Ideal.ofList, Ideal.span_le]; intro x hx
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨Pi.single (Sum.inl 2) 1, by simp [dualConeD1]⟩
    · exact ⟨Pi.single (Sum.inl 1) (-1), by simp [dualConeD1]⟩
    · exact ⟨Pi.single (Sum.inl 0) 1, by simp [dualConeD1]⟩
  · rw [Ideal.span_le]; rintro _ ⟨k, rfl⟩
    exact ⟨Pi.single (Sum.inr k) (-1), by simp [dualConeD1, Pi.single_apply]⟩

private lemma exact_mappingCone {n₁ n₂ n₃ : ℕ}
    {d₁ : (Fin n₁ → R) →ₗ[R] R} {d₂ : (Fin n₂ → R) →ₗ[R] (Fin n₁ → R)}
    {d₃ : (Fin n₃ → R) →ₗ[R] (Fin n₂ → R)}
    (hd₃ : LinearMap.ker d₃ = ⊥) (hd₂ : LinearMap.ker d₂ = LinearMap.range d₃)
    (hd₁ : LinearMap.ker d₁ = LinearMap.range d₂)
    {f₁ f₂ f₃ : R} (hreg : RingTheory.Sequence.IsWeaklyRegular R [f₁, f₂, f₃])
    {α₁ : (Fin 3 → R) →ₗ[R] (Fin n₁ → R)} {α₂ : (Fin 3 → R) →ₗ[R] (Fin n₂ → R)}
    {α₃ : R →ₗ[R] (Fin n₃ → R)}
    (hα₁ : d₁ ∘ₗ α₁ = koszulD1 f₁ f₂ f₃) (hα₂ : d₂ ∘ₗ α₂ = α₁ ∘ₗ koszulD2 f₁ f₂ f₃)
    (hα₃ : d₃ ∘ₗ α₃ = α₂ ∘ₗ koszulD3 f₁ f₂ f₃) :
    let u₃ := sumElimLin (koszulD3 f₁ f₂ f₃) (-α₃)
    let u₂ := sumElimLin (sumCompLin (-koszulD2 f₁ f₂ f₃) 0) (sumCompLin α₂ d₃)
    let u₁ := sumCompLin α₁ d₂
    LinearMap.ker u₁ = LinearMap.range u₂ ∧ LinearMap.ker u₂ = LinearMap.range u₃ ∧
      ∀ g ∈ Ideal.ofList [f₁, f₂, f₃], ∀ a : Fin n₁ → R, g • a ∈ LinearMap.range u₁ := by
  intro u₃ u₂ u₁
  set δ₁ := koszulD1 f₁ f₂ f₃; set δ₂ := koszulD2 f₁ f₂ f₃; set δ₃ := koszulD3 f₁ f₂ f₃
  have hker₂ : LinearMap.ker δ₂ = LinearMap.range δ₃ := ker_koszulD2_of_isWeaklyRegular hreg
  have hker₁ : LinearMap.ker δ₁ = LinearMap.range δ₂ := ker_koszulD1_of_isWeaklyRegular hreg
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_, ?_⟩
  · intro w hw
    have h0 : α₁ (w ∘ Sum.inl) + d₂ (w ∘ Sum.inr) = 0 := LinearMap.mem_ker.mp hw
    have hd₁0 : δ₁ (w ∘ Sum.inl) = 0 := by
      have h1 : d₁ (α₁ (w ∘ Sum.inl) + d₂ (w ∘ Sum.inr)) = 0 := by rw [h0, map_zero]
      have hd₁₂ : d₁ (d₂ (w ∘ Sum.inr)) = 0 := by rw [← LinearMap.mem_ker, hd₁]; exact ⟨_, rfl⟩
      rw [map_add, hd₁₂, add_zero] at h1
      exact (LinearMap.congr_fun hα₁ (w ∘ Sum.inl)).symm.trans h1
    obtain ⟨y, hy⟩ := (show w ∘ Sum.inl ∈ LinearMap.range δ₂ by rwa [← hker₁])
    have hker₂' : w ∘ Sum.inr + α₂ y ∈ LinearMap.ker d₂ := by
      have h2 : d₂ (α₂ y) = α₁ (δ₂ y) := LinearMap.congr_fun hα₂ y
      rw [LinearMap.mem_ker, map_add, h2, hy, add_comm, h0]
    rw [hd₂] at hker₂'; obtain ⟨x, hx⟩ := hker₂'
    refine ⟨Sum.elim (-y) x, ?_⟩; ext t; cases t with
    | inl k =>
      change -(δ₂ (-y) k) + 0 = w (Sum.inl k); rw [add_zero, map_neg, Pi.neg_apply, neg_neg]
      exact congr_fun hy k
    | inr k => change α₂ (-y) k + d₃ x k = w (Sum.inr k); rw [map_neg, hx]; simp
  · rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    change α₁ (-δ₂ (z ∘ Sum.inl) + 0) + d₂ (α₂ (z ∘ Sum.inl) + d₃ (z ∘ Sum.inr)) = 0
    have hd₂₃ : d₂ (d₃ (z ∘ Sum.inr)) = 0 := by rw [← LinearMap.mem_ker, hd₂]; exact ⟨_, rfl⟩
    have h2 : d₂ (α₂ (z ∘ Sum.inl)) = α₁ (δ₂ (z ∘ Sum.inl)) := LinearMap.congr_fun hα₂ (z ∘ Sum.inl)
    rw [add_zero, map_neg, map_add, hd₂₃, add_zero, h2, neg_add_cancel]
  · intro z hz
    have h0 := LinearMap.mem_ker.mp hz
    have hl : δ₂ (z ∘ Sum.inl) = 0 := by
      ext k; have hk : -(δ₂ (z ∘ Sum.inl) k) + 0 = 0 := congr_fun h0 (Sum.inl k)
      rw [add_zero] at hk; exact neg_eq_zero.mp hk
    obtain ⟨r, hr⟩ := (show z ∘ Sum.inl ∈ LinearMap.range δ₃ by rwa [← hker₂])
    have hr' : z ∘ Sum.inr + α₃ r ∈ LinearMap.ker d₃ := by
      have h3 : d₃ (α₃ r) = α₂ (δ₃ r) := LinearMap.congr_fun hα₃ r
      rw [LinearMap.mem_ker, map_add, h3, hr]
      ext k; change d₃ (z ∘ Sum.inr) k + α₂ (z ∘ Sum.inl) k = 0
      rw [add_comm]; exact congr_fun h0 (Sum.inr k)
    rw [hd₃, Submodule.mem_bot] at hr'
    refine ⟨r, ?_⟩; ext t; cases t with
    | inl k => exact congr_fun hr k
    | inr k =>
      change -(α₃ r k) = z (Sum.inr k)
      have hk : z (Sum.inr k) + α₃ r k = 0 := congr_fun hr' k; linear_combination -hk
  · rintro _ ⟨r, rfl⟩
    rw [LinearMap.mem_ker]; ext t; cases t with
    | inl k =>
      change -(δ₂ (δ₃ r) k) + 0 = 0
      rw [show δ₂ (δ₃ r) = 0 from LinearMap.congr_fun (koszulD2_comp_koszulD3 f₁ f₂ f₃) r]; simp
    | inr k =>
      change α₂ (δ₃ r) k + d₃ (-α₃ r) k = 0
      have h3 : d₃ (α₃ r) = α₂ (δ₃ r) := LinearMap.congr_fun hα₃ r
      rw [map_neg, Pi.neg_apply, h3]; ring
  · intro g hg a
    obtain ⟨b, hb⟩ : d₁ (g • a) ∈ LinearMap.range δ₁ := by
      rw [range_koszulD1, map_smul, smul_eq_mul]; exact Ideal.mul_mem_right _ _ hg
    have hker : g • a - α₁ b ∈ LinearMap.ker d₁ := by
      rw [LinearMap.mem_ker, map_sub, show d₁ (α₁ b) = δ₁ b from LinearMap.congr_fun hα₁ b,
        hb, sub_self]
    rw [hd₁] at hker; obtain ⟨c, hc⟩ := hker
    refine ⟨Sum.elim b c, ?_⟩; change α₁ b + d₂ c = g • a; rw [hc]; abel

/-- **Exactness of the reduced dual mapping cone**: given a weakly regular sequence `[f₁, f₂, f₃]`
on `R`, an exact length-3 free complex `(d₃, d₂, d₁)`, and a comparison chain map `(α₁, α₂, α₃)`
from the Koszul complex on `[f₁, f₂, f₃]`, the reduced dual mapping cone
`(dualConeD3 d₂ α₁, dualConeD2 f₁ f₂ f₃ d₃ α₂, dualConeD1 f₁ f₂ f₃ α₃)` is exact. -/
theorem exact_dualCone_of_chainMap {n₁ n₂ n₃ : ℕ}
    {d₁ : (Fin n₁ → R) →ₗ[R] R} {d₂ : (Fin n₂ → R) →ₗ[R] (Fin n₁ → R)}
    {d₃ : (Fin n₃ → R) →ₗ[R] (Fin n₂ → R)}
    (hd₃ : LinearMap.ker d₃ = ⊥) (hd₂ : LinearMap.ker d₂ = LinearMap.range d₃)
    (hd₁ : LinearMap.ker d₁ = LinearMap.range d₂)
    {f₁ f₂ f₃ : R} (hreg : RingTheory.Sequence.IsWeaklyRegular R [f₁, f₂, f₃])
    {α₁ : (Fin 3 → R) →ₗ[R] (Fin n₁ → R)} {α₂ : (Fin 3 → R) →ₗ[R] (Fin n₂ → R)}
    {α₃ : R →ₗ[R] (Fin n₃ → R)}
    (hα₁ : d₁ ∘ₗ α₁ = koszulD1 f₁ f₂ f₃) (hα₂ : d₂ ∘ₗ α₂ = α₁ ∘ₗ koszulD2 f₁ f₂ f₃)
    (hα₃ : d₃ ∘ₗ α₃ = α₂ ∘ₗ koszulD3 f₁ f₂ f₃) :
    LinearMap.ker (dualConeD3 d₂ α₁) = ⊥ ∧
    LinearMap.ker (dualConeD2 f₁ f₂ f₃ d₃ α₂) = LinearMap.range (dualConeD3 d₂ α₁) ∧
    LinearMap.ker (dualConeD1 f₁ f₂ f₃ α₃) = LinearMap.range (dualConeD2 f₁ f₂ f₃ d₃ α₂) := by
  let u₃ := sumElimLin (koszulD3 f₁ f₂ f₃) (-α₃)
  let u₂ := sumElimLin (sumCompLin (-koszulD2 f₁ f₂ f₃) 0) (sumCompLin α₂ d₃)
  let u₁ := sumCompLin α₁ d₂
  obtain ⟨hex₁, hex₂, hkill_gen⟩ := exact_mappingCone hd₃ hd₂ hd₁ hreg hα₁ hα₂ hα₃
  have hkill₁ := hkill_gen f₁ (Ideal.subset_span (by simp))
  have hkill₂ := hkill_gen f₂ (Ideal.subset_span (by simp))
  have hkill₃ := hkill_gen f₃ (Ideal.subset_span (by simp))
  have hreg12 := (RingTheory.Sequence.isWeaklyRegular_cons_iff R f₁ [f₂, f₃]).mp hreg
  have hreg23 := (RingTheory.Sequence.isWeaklyRegular_cons_iff (QuotSMulTop f₁ R) f₂ [f₃]).mp
    hreg12.2
  have hf₁ : IsSMulRegular R f₁ := hreg12.1
  have hf₂ : IsSMulRegular (QuotSMulTop f₁ R) f₂ := hreg23.1
  have hf₃ : IsSMulRegular (QuotSMulTop f₂ (QuotSMulTop f₁ R)) f₃ :=
    (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ f₃).mp hreg23.2
  have hdu₁ : ∀ v : Fin n₁ → R, dotLin v ∘ₗ u₁ = dotLin (dualConeD3 d₂ α₁ v) := fun v ↦
    LinearMap.ext fun w ↦ by
      simp only [LinearMap.comp_apply, dotLin, LinearMap.coe_mk, AddHom.coe_mk,
        Fintype.sum_sum_type, dualConeD3_apply_inl, dualConeD3_apply_inr]
      change ∑ k : Fin n₁, (α₁ (w ∘ Sum.inl) k + d₂ (w ∘ Sum.inr) k) * v k = _
      simp only [add_mul, Finset.sum_add_distrib]
      rw [← dotProduct_dualPi α₁ (w ∘ Sum.inl) v, ← dotProduct_dualPi d₂ (w ∘ Sum.inr) v]; rfl
  have hdu₂ : ∀ w : Fin 3 ⊕ Fin n₂ → R,
      dotLin w ∘ₗ u₂ = dotLin (dualConeD2 f₁ f₂ f₃ d₃ α₂ w) := fun w ↦ LinearMap.ext fun z ↦ by
    simp only [LinearMap.comp_apply, dotLin, LinearMap.coe_mk, AddHom.coe_mk,
      Fintype.sum_sum_type, dualConeD2_apply_inl, dualConeD2_apply_inr]
    have h1 := dotProduct_dualPi (koszulD2 f₁ f₂ f₃) (z ∘ Sum.inl) (w ∘ Sum.inl)
    have h2 := dotProduct_dualPi α₂ (z ∘ Sum.inl) (w ∘ Sum.inr)
    have h3 := dotProduct_dualPi d₃ (z ∘ Sum.inr) (w ∘ Sum.inr)
    change ∑ k : Fin 3, (-koszulD2 f₁ f₂ f₃ (z ∘ Sum.inl) k + 0) * (w ∘ Sum.inl) k +
        ∑ k : Fin n₂, (α₂ (z ∘ Sum.inl) k + d₃ (z ∘ Sum.inr) k) * (w ∘ Sum.inr) k = _
    simp only [add_zero, neg_mul, Finset.sum_neg_distrib, add_mul, Finset.sum_add_distrib]
    rw [← h1, ← h2, ← h3]
    simp only [Function.comp_apply, mul_add, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]; ring
  have hdu₃ : ∀ z : Fin 3 ⊕ Fin n₃ → R, (dotLin z ∘ₗ u₃) 1 = dualConeD1 f₁ f₂ f₃ α₃ z := fun z ↦ by
    simp only [LinearMap.comp_apply, dotLin, LinearMap.coe_mk, AddHom.coe_mk,
      Fintype.sum_sum_type, dualConeD1_apply]
    change ∑ k : Fin 3, koszulD3 f₁ f₂ f₃ 1 k * z (Sum.inl k) +
        ∑ k : Fin n₃, (-α₃ 1 k) * z (Sum.inr k) = _
    rw [Fin.sum_univ_three]
    simp only [koszulD3_apply_zero, koszulD3_apply_one, koszulD3_apply_two, one_mul,
      neg_mul, Finset.sum_neg_distrib]; ring
  have hc₂₃ : dualConeD2 f₁ f₂ f₃ d₃ α₂ ∘ₗ dualConeD3 d₂ α₁ = 0 := LinearMap.ext fun v ↦
    (dotLin_eq_zero_iff _).mp <| by
      rw [LinearMap.comp_apply, ← hdu₂, ← hdu₁, LinearMap.comp_assoc,
        LinearMap.range_le_ker_iff.mp hex₁.ge, LinearMap.comp_zero]
  have hc₁₂ : dualConeD1 f₁ f₂ f₃ α₃ ∘ₗ dualConeD2 f₁ f₂ f₃ d₃ α₂ = 0 := LinearMap.ext fun w ↦ by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]; rw [← hdu₃, LinearMap.comp_apply]
    have h2 : dotLin (dualConeD2 f₁ f₂ f₃ d₃ α₂ w) (u₃ 1) = dotLin w (u₂ (u₃ 1)) :=
      (LinearMap.congr_fun (hdu₂ w) (u₃ 1)).symm
    have hu₂₃ : u₂ (u₃ 1) = 0 := by rw [← LinearMap.mem_ker, hex₂]; exact ⟨1, rfl⟩
    rw [h2, hu₂₃, map_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [Submodule.eq_bot_iff]; intro v hv
    exact (dotLin_eq_zero_iff v).mp (rees_cocycle_0 hf₁ hkill₁ (dotLin v) (by
      rw [hdu₁, LinearMap.mem_ker.mp hv]; exact (dotLin_eq_zero_iff 0).mpr rfl))
  · refine le_antisymm ?_ (LinearMap.range_le_ker_iff.mpr hc₂₃)
    intro w hw
    obtain ⟨φ, hφ⟩ := rees_cocycle_1 hf₁ hf₂ hex₁ hkill₁ hkill₂ (dotLin w) (by
      rw [hdu₂, LinearMap.mem_ker.mp hw]; exact (dotLin_eq_zero_iff 0).mpr rfl)
    obtain ⟨v, rfl⟩ := exists_dotLin_eq φ
    exact ⟨v, dotLin_eq_iff.mp ((hdu₁ v).symm.trans hφ.symm)⟩
  · refine le_antisymm ?_ (LinearMap.range_le_ker_iff.mpr hc₁₂)
    intro z hz
    have h0 : dotLin z ∘ₗ u₃ = 0 := LinearMap.ext fun r ↦ by
      rw [LinearMap.comp_apply, LinearMap.zero_apply, ← mul_one r, ← smul_eq_mul, map_smul,
        map_smul, smul_eq_mul]
      change r * (dotLin z ∘ₗ u₃) 1 = 0
      rw [(hdu₃ z).trans (LinearMap.mem_ker.mp hz), mul_zero]
    obtain ⟨φ, hφ⟩ := rees_cocycle_2 hf₁ hf₂ hf₃ hex₁ hex₂ hkill₁ hkill₂ hkill₃ (dotLin z) h0
    obtain ⟨w, rfl⟩ := exists_dotLin_eq φ
    exact ⟨w, dotLin_eq_iff.mp ((hdu₂ w).symm.trans hφ.symm)⟩

/-- **Peskine–Szpiro Mapping Cone Linkage Theorem**: over any commutative ring `R`, given an exact
length-3 free complex `(d₃, d₂, d₁)` with `J = LinearMap.range d₁`, a weakly regular sequence
`[f₁, f₂, f₃]` on `R`, and a comparison chain map `(α₁, α₂, α₃)` from the Koszul complex on
`[f₁, f₂, f₃]`, the ideals `J` and `K = Ideal.ofList [f₁, f₂, f₃] ⊔ Ideal.span (Set.range (α₃ 1))`
are algebraically linked modulo `Ideal.ofList [f₁, f₂, f₃]`. -/
theorem isLinkedMod_of_chainMap {n₁ n₂ n₃ : ℕ}
    {d₁ : (Fin n₁ → R) →ₗ[R] R} {d₂ : (Fin n₂ → R) →ₗ[R] (Fin n₁ → R)}
    {d₃ : (Fin n₃ → R) →ₗ[R] (Fin n₂ → R)}
    (hd₃ : LinearMap.ker d₃ = ⊥) (hd₂ : LinearMap.ker d₂ = LinearMap.range d₃)
    (hd₁ : LinearMap.ker d₁ = LinearMap.range d₂)
    {f₁ f₂ f₃ : R} (hreg : RingTheory.Sequence.IsWeaklyRegular R [f₁, f₂, f₃])
    {α₁ : (Fin 3 → R) →ₗ[R] (Fin n₁ → R)} {α₂ : (Fin 3 → R) →ₗ[R] (Fin n₂ → R)}
    {α₃ : R →ₗ[R] (Fin n₃ → R)}
    (hα₁ : d₁ ∘ₗ α₁ = koszulD1 f₁ f₂ f₃) (hα₂ : d₂ ∘ₗ α₂ = α₁ ∘ₗ koszulD2 f₁ f₂ f₃)
    (hα₃ : d₃ ∘ₗ α₃ = α₂ ∘ₗ koszulD3 f₁ f₂ f₃) :
    (Ideal.ofList [f₁, f₂, f₃]).IsLinkedMod
      (LinearMap.range d₁)
      (Ideal.ofList [f₁, f₂, f₃] ⊔ Ideal.span (Set.range (α₃ 1))) := by
  set L : Ideal R := Ideal.ofList [f₁, f₂, f₃]
  set J : Ideal R := LinearMap.range d₁
  set K : Ideal R := L ⊔ Ideal.span (Set.range (α₃ 1))
  have hLJ : L ≤ J := by
    change Ideal.ofList [f₁, f₂, f₃] ≤ LinearMap.range d₁
    rw [← range_koszulD1 f₁ f₂ f₃, ← hα₁]; exact LinearMap.range_comp_le_range _ _
  have hK_eq : L.colon (J : Set R) = K := colon_eq_of_chainMap hd₃ hd₂ hd₁ hreg hα₁ hα₂ hα₃
  let flip3 : (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
    { toFun := fun v ↦ ![v 2, -v 1, v 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  let γ₁ : (Fin 3 → R) →ₗ[R] (Fin 3 ⊕ Fin n₃ → R) := sumElimLin flip3 0
  let γ₂ : (Fin 3 → R) →ₗ[R] (Fin 3 ⊕ Fin n₂ → R) := sumElimLin flip3 0
  let γ₃ : R →ₗ[R] (Fin n₁ → R) :=
    LinearMap.toSpanSingleton R (Fin n₁ → R) (fun i ↦ d₁ (Pi.single i 1))
  have hγ₁ : dualConeD1 f₁ f₂ f₃ α₃ ∘ₗ γ₁ = koszulD1 f₁ f₂ f₃ := LinearMap.ext fun v ↦ by
    change v 2 * f₃ - (-v 1) * f₂ + v 0 * f₁ - ∑ k : Fin n₃, α₃ 1 k * 0 =
      v 0 * f₁ + v 1 * f₂ + v 2 * f₃
    simp only [mul_zero, Finset.sum_const_zero, sub_zero]; ring
  have hγ₂ : dualConeD2 f₁ f₂ f₃ d₃ α₂ ∘ₗ γ₂ = γ₁ ∘ₗ koszulD2 f₁ f₂ f₃ :=
    LinearMap.ext fun v ↦ funext fun t ↦ by
      cases t with
      | inl i =>
        simp only [LinearMap.comp_apply, dualConeD2_apply_inl, γ₂, γ₁, sumElimLin, flip3,
          LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, LinearMap.zero_apply]
        have hzero : (Sum.elim ![v 2, -v 1, v 0] (0 : Fin n₂ → R)) ∘ Sum.inr = 0 := rfl
        have hinl : (Sum.elim ![v 2, -v 1, v 0] (0 : Fin n₂ → R)) ∘ Sum.inl = ![v 2, -v 1, v 0] :=
          rfl
        rw [hzero, map_zero, Pi.zero_apply, add_zero, hinl]
        fin_cases i <;>
          simp [dualPi, Fin.sum_univ_three, koszulD2, koszulD2Matrix, Matrix.mulVec, dotProduct,
            Pi.single_apply, mul_comm, add_comm]
      | inr k =>
        simp only [LinearMap.comp_apply, dualConeD2_apply_inr, γ₂, γ₁, sumElimLin, flip3,
          LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, LinearMap.zero_apply, Pi.zero_apply]
        have hzero : (Sum.elim ![v 2, -v 1, v 0] (0 : Fin n₂ → R)) ∘ Sum.inr = 0 := rfl
        rw [hzero, map_zero, Pi.zero_apply]
  have hdual_d₁ : ∀ {m : ℕ} (T : (Fin m → R) →ₗ[R] (Fin n₁ → R)) (i : Fin m),
      dualPi T (fun j ↦ d₁ (Pi.single j 1)) i = d₁ (T (Pi.single i 1)) := fun T i ↦ by
    simp only [dualPi_apply]
    have hdecomp : T (Pi.single i 1) = ∑ j : Fin n₁, T (Pi.single i 1) j • Pi.single j (1 : R) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hdecomp, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
  have hγ₃ : dualConeD3 d₂ α₁ ∘ₗ γ₃ = γ₂ ∘ₗ koszulD3 f₁ f₂ f₃ :=
    LinearMap.ext fun r ↦ funext fun t ↦ by
      cases t with
      | inl i =>
        simp only [LinearMap.comp_apply, dualConeD3_apply_inl, γ₃, γ₂, sumElimLin, flip3,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.toSpanSingleton_apply, Sum.elim_inl]
        rw [map_smul, Pi.smul_apply, smul_eq_mul, hdual_d₁ α₁ i,
          show d₁ (α₁ (Pi.single i 1)) = koszulD1 f₁ f₂ f₃ (Pi.single i 1) from
            LinearMap.congr_fun hα₁ (Pi.single i 1)]
        fin_cases i
        · change r * (1 * f₁ + 0 * f₂ + 0 * f₃) = r * f₁; ring
        · change r * (0 * f₁ + 1 * f₂ + 0 * f₃) = -(-(r * f₂)); ring
        · change r * (0 * f₁ + 0 * f₂ + 1 * f₃) = r * f₃; ring
      | inr k =>
        simp only [LinearMap.comp_apply, dualConeD3_apply_inr, γ₃, γ₂, sumElimLin, flip3,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.toSpanSingleton_apply, Sum.elim_inr,
          LinearMap.zero_apply, Pi.zero_apply]
        rw [map_smul, Pi.smul_apply, smul_eq_mul, hdual_d₁ d₂ k,
          (show d₁ (d₂ (Pi.single k 1)) = 0 by rw [← LinearMap.mem_ker, hd₁]; exact ⟨_, rfl⟩),
          mul_zero]
  have hex := exact_dualCone_of_chainMap hd₃ hd₂ hd₁ hreg hα₁ hα₂ hα₃
  let e₃ := LinearEquiv.funCongrLeft R R (finSumFinEquiv (m := 3) (n := n₃))
  let e₂ := LinearEquiv.funCongrLeft R R (finSumFinEquiv (m := 3) (n := n₂))
  let c₁ := dualConeD1 f₁ f₂ f₃ α₃ ∘ₗ e₃.toLinearMap
  let c₂ := e₃.symm.toLinearMap ∘ₗ dualConeD2 f₁ f₂ f₃ d₃ α₂ ∘ₗ e₂.toLinearMap
  let c₃ := e₂.symm.toLinearMap ∘ₗ dualConeD3 d₂ α₁
  have hc₁₂ : c₁ ∘ₗ c₂ = 0 := LinearMap.ext fun x ↦ by
    simpa [c₁, c₂] using LinearMap.congr_fun (LinearMap.range_le_ker_iff.mp hex.2.2.ge) (e₂ x)
  have hc₂₃ : c₂ ∘ₗ c₃ = 0 := LinearMap.ext fun x ↦ by
    have h0 := LinearMap.congr_fun (LinearMap.range_le_ker_iff.mp hex.2.1.ge) x
    simp [c₂, c₃, show dualConeD2 f₁ f₂ f₃ d₃ α₂ (dualConeD3 d₂ α₁ x) = 0 from h0]
  have hrc₁ : LinearMap.range c₁ = K := by
    rw [show c₁ = dualConeD1 f₁ f₂ f₃ α₃ ∘ₗ e₃.toLinearMap from rfl,
      LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, range_dualConeD1]
  have hcolK_le : L.colon (K : Set R) ≤ L ⊔ Ideal.span (Set.range (γ₃ 1)) := by
    rw [← hrc₁]
    exact colon_le_of_chainMap hc₁₂ hc₂₃ hreg (α₁ := e₃.symm.toLinearMap ∘ₗ γ₁)
      (α₂ := e₂.symm.toLinearMap ∘ₗ γ₂) (α₃ := γ₃)
      (LinearMap.ext fun x ↦ by simpa [c₁] using LinearMap.congr_fun hγ₁ x)
      (LinearMap.ext fun x ↦ by simpa [c₂] using congrArg e₃.symm (LinearMap.congr_fun hγ₂ x))
      (LinearMap.ext fun x ↦ by simpa [c₃] using congrArg e₂.symm (LinearMap.congr_fun hγ₃ x))
  have hspan_γ₃ : Ideal.span (Set.range (γ₃ 1)) ≤ J := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact ⟨Pi.single i 1, by simp [γ₃]⟩
  have hJ_eq : J = L.colon (K : Set R) :=
    le_antisymm
      (Ideal.le_colon_set_iff.mpr
        ((Ideal.mul_comm J K).trans_le (Ideal.le_colon_set_iff.mp hK_eq.ge)))
      (hcolK_le.trans (sup_le hLJ hspan_γ₃))
  exact ⟨hLJ, le_sup_left, hK_eq.symm, hJ_eq⟩

end MappingConeLinkage

section TrimmedDualCone

variable {R : Type*} [CommRing R]

/-- The degree-1 differential `(Fin 3 ⊕ Fin n₃ → R) →ₗ[R] R` of the trimmed dual mapping cone
(identical to `dualConeD1 f₁ f₂ f₃ α₃`). -/
def trimmedDualConeD1 {n₃ : ℕ} (f₁ f₂ f₃ : R) (α₃ : R →ₗ[R] (Fin n₃ → R)) :
    (Fin 3 ⊕ Fin n₃ → R) →ₗ[R] R := dualConeD1 f₁ f₂ f₃ α₃

@[simp, grind =] theorem trimmedDualConeD1_apply {n₃ : ℕ} (f₁ f₂ f₃ : R) (α₃ : R →ₗ[R] (Fin n₃ → R))
    (z : Fin 3 ⊕ Fin n₃ → R) :
    trimmedDualConeD1 f₁ f₂ f₃ α₃ z =
      z (Sum.inl 0) * f₃ - z (Sum.inl 1) * f₂ + z (Sum.inl 2) * f₁ -
        ∑ k : Fin n₃, α₃ 1 k * z (Sum.inr k) := rfl

/-- The degree-2 differential `(Fin n₂ → R) →ₗ[R] (Fin 3 ⊕ Fin n₃ → R)` of the trimmed dual
mapping cone, sending `y ↦ Sum.elim (dualPi α₂ y) (dualPi d₃ y)`. -/
def trimmedDualConeD2 {n₂ n₃ : ℕ}
    (d₃ : (Fin n₃ → R) →ₗ[R] (Fin n₂ → R)) (α₂ : (Fin 3 → R) →ₗ[R] (Fin n₂ → R)) :
    (Fin n₂ → R) →ₗ[R] (Fin 3 ⊕ Fin n₃ → R) where
  toFun y := Sum.elim (dualPi α₂ y) (dualPi d₃ y)
  map_add' _ _ := by ext t; cases t <;> simp
  map_smul' _ _ := by ext t; cases t <;> simp

@[simp, grind =] theorem trimmedDualConeD2_apply_inl {n₂ n₃ : ℕ}
    (d₃ : (Fin n₃ → R) →ₗ[R] (Fin n₂ → R)) (α₂ : (Fin 3 → R) →ₗ[R] (Fin n₂ → R))
    (y : Fin n₂ → R) (k : Fin 3) : trimmedDualConeD2 d₃ α₂ y (Sum.inl k) = dualPi α₂ y k := rfl

@[simp, grind =] theorem trimmedDualConeD2_apply_inr {n₂ n₃ : ℕ}
    (d₃ : (Fin n₃ → R) →ₗ[R] (Fin n₂ → R)) (α₂ : (Fin 3 → R) →ₗ[R] (Fin n₂ → R))
    (y : Fin n₂ → R) (k : Fin n₃) : trimmedDualConeD2 d₃ α₂ y (Sum.inr k) = dualPi d₃ y k := rfl

/-- The degree-3 differential `(Fin n₁' → R) →ₗ[R] (Fin n₂ → R)` of the trimmed dual mapping
cone associated to a coordinate splitting `e : Fin 3 ⊕ Fin n₁' ≃ Fin n₁`, defined by restricting
`dualPi d₂` to the complementary coordinates `e ∘ Sum.inr`. -/
def trimmedDualConeD3 {n₁ n₁' n₂ : ℕ} (e : Fin 3 ⊕ Fin n₁' ≃ Fin n₁)
    (d₂ : (Fin n₂ → R) →ₗ[R] (Fin n₁ → R)) : (Fin n₁' → R) →ₗ[R] (Fin n₂ → R) where
  toFun v' := dualPi d₂ (fun i ↦ match e.symm i with | Sum.inl _ => 0 | Sum.inr j => v' j)
  map_add' _ _ := by rw [← map_add]; congr 1; ext i; cases h : e.symm i <;> simp [h]
  map_smul' _ _ := by
    simp only [RingHom.id_apply]; rw [← map_smul]; congr 1; ext i; cases h : e.symm i <;> simp [h]

@[simp, grind =] theorem trimmedDualConeD3_apply {n₁ n₁' n₂ : ℕ} (e : Fin 3 ⊕ Fin n₁' ≃ Fin n₁)
    (d₂ : (Fin n₂ → R) →ₗ[R] (Fin n₁ → R)) (v' : Fin n₁' → R) (k : Fin n₂) :
    trimmedDualConeD3 e d₂ v' k =
      ∑ j : Fin n₁', d₂ (Pi.single k 1) (e (Sum.inr j)) * v' j := by
  simp only [trimmedDualConeD3, LinearMap.coe_mk, AddHom.coe_mk, dualPi_apply]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; simp

/-- **Basis-Injection Trimming Theorem**: when `α₁ : (Fin 3 → R) →ₗ[R] (Fin n₁ → R)` is a signed
standard coordinate inclusion along `e : Fin 3 ⊕ Fin n₁' ≃ Fin n₁` (i.e.
`α₁ v (e (Sum.inl k)) = ε k * v k` with `ε k ∈ Rˣ` and `α₁ v (e (Sum.inr j)) = 0`), the
`Fin 3` summand splits cleanly off `Cone_red(α)^*`, leaving an exact trimmed complex of ranks
`(n₁', n₂, 3 + n₃, 1)` resolving `K = Ideal.ofList [f₁, f₂, f₃] ⊔ Ideal.span (Set.range (α₃ 1))`. -/
theorem exact_trimmedDualCone {n₁ n₁' n₂ n₃ : ℕ}
    (e : Fin 3 ⊕ Fin n₁' ≃ Fin n₁) (ε : Fin 3 → Rˣ)
    {d₁ : (Fin n₁ → R) →ₗ[R] R} {d₂ : (Fin n₂ → R) →ₗ[R] (Fin n₁ → R)}
    {d₃ : (Fin n₃ → R) →ₗ[R] (Fin n₂ → R)}
    (hd₃ : LinearMap.ker d₃ = ⊥) (hd₂ : LinearMap.ker d₂ = LinearMap.range d₃)
    (hd₁ : LinearMap.ker d₁ = LinearMap.range d₂)
    {f₁ f₂ f₃ : R} (hreg : RingTheory.Sequence.IsWeaklyRegular R [f₁, f₂, f₃])
    {α₁ : (Fin 3 → R) →ₗ[R] (Fin n₁ → R)} {α₂ : (Fin 3 → R) →ₗ[R] (Fin n₂ → R)}
    {α₃ : R →ₗ[R] (Fin n₃ → R)}
    (hα₁ : d₁ ∘ₗ α₁ = koszulD1 f₁ f₂ f₃) (hα₂ : d₂ ∘ₗ α₂ = α₁ ∘ₗ koszulD2 f₁ f₂ f₃)
    (hα₃ : d₃ ∘ₗ α₃ = α₂ ∘ₗ koszulD3 f₁ f₂ f₃)
    (hα₁_inl : ∀ (v : Fin 3 → R) (k : Fin 3), α₁ v (e (Sum.inl k)) = (ε k : R) * v k)
    (hα₁_inr : ∀ (v : Fin 3 → R) (j : Fin n₁'), α₁ v (e (Sum.inr j)) = 0) :
    LinearMap.ker (trimmedDualConeD3 e d₂) = ⊥ ∧
    LinearMap.ker (trimmedDualConeD2 d₃ α₂) = LinearMap.range (trimmedDualConeD3 e d₂) ∧
    LinearMap.ker (trimmedDualConeD1 f₁ f₂ f₃ α₃) = LinearMap.range (trimmedDualConeD2 d₃ α₂) ∧
    LinearMap.range (trimmedDualConeD1 f₁ f₂ f₃ α₃) =
      Ideal.ofList [f₁, f₂, f₃] ⊔ Ideal.span (Set.range (α₃ 1)) := by
  have hex := exact_dualCone_of_chainMap hd₃ hd₂ hd₁ hreg hα₁ hα₂ hα₃
  have hdual_α₁ : ∀ (v : Fin n₁ → R) (k : Fin 3),
      dualPi α₁ v k = (ε k : R) * v (e (Sum.inl k)) := fun v k ↦ by
    simp only [dualPi_apply]; rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have h2 : ∑ j : Fin n₁', α₁ (Pi.single k 1) (e (Sum.inr j)) * v (e (Sum.inr j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hα₁_inr, zero_mul]
    rw [h2, add_zero, Finset.sum_eq_single k]
    · rw [hα₁_inl, Pi.single_eq_same, mul_one]
    · intro b _ hbk; rw [hα₁_inl, Pi.single_eq_of_ne hbk, mul_zero, zero_mul]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  let emb : (Fin n₁' → R) → (Fin n₁ → R) := fun v' i ↦
    match e.symm i with | Sum.inl _ => 0 | Sum.inr j => v' j
  have hemb_inl : ∀ v' k, emb v' (e (Sum.inl k)) = 0 := fun v' k ↦ by simp [emb]
  have hemb_inr : ∀ v' j, emb v' (e (Sum.inr j)) = v' j := fun v' j ↦ by simp [emb]
  let liftInl : (Fin 3 → R) → (Fin n₁ → R) := fun u i ↦
    match e.symm i with | Sum.inl k => (((ε k)⁻¹ : Rˣ) : R) * u k | Sum.inr _ => 0
  have hlift_dual_α₁ : ∀ u : Fin 3 → R, dualPi α₁ (liftInl u) = u := fun u ↦ by
    ext k; rw [hdual_α₁]; simp only [liftInl, Equiv.symm_apply_apply]
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have hlift_zero : liftInl 0 = 0 := by ext i; cases h : e.symm i <;> simp [liftInl, h]
  have hsplit : ∀ u : Fin 3 → R,
      dualConeD2 f₁ f₂ f₃ d₃ α₂ (Sum.elim u (dualPi d₂ (liftInl u))) = 0 := fun u ↦ by
    have hmem : Sum.elim u (dualPi d₂ (liftInl u)) ∈ LinearMap.range (dualConeD3 d₂ α₁) := by
      refine ⟨liftInl u, ?_⟩; ext t; cases t with
      | inl k => exact congr_fun (hlift_dual_α₁ u) k
      | inr _ => rfl
    rw [← hex.2.1, LinearMap.mem_ker] at hmem; exact hmem
  have hcone_eq_trimmed : ∀ (u : Fin 3 → R) (y : Fin n₂ → R),
      dualConeD2 f₁ f₂ f₃ d₃ α₂ (Sum.elim u y) =
        trimmedDualConeD2 d₃ α₂ (y - dualPi d₂ (liftInl u)) := fun u y ↦ by
    have hsub : Sum.elim u y - Sum.elim u (dualPi d₂ (liftInl u)) =
        Sum.elim (0 : Fin 3 → R) (y - dualPi d₂ (liftInl u)) := by ext t; cases t <;> simp
    have h1 : dualConeD2 f₁ f₂ f₃ d₃ α₂ (Sum.elim u y) =
        dualConeD2 f₁ f₂ f₃ d₃ α₂ (Sum.elim (0 : Fin 3 → R) (y - dualPi d₂ (liftInl u))) := by
      rw [← hsub, map_sub, hsplit u, sub_zero]
    rw [h1]; ext t; cases t with
    | inl k =>
      simp only [dualConeD2_apply_inl, trimmedDualConeD2_apply_inl]
      have h0 : (Sum.elim (0 : Fin 3 → R) (y - dualPi d₂ (liftInl u))) ∘ Sum.inl = 0 := rfl
      rw [h0, map_zero, Pi.zero_apply, neg_zero, zero_add]; rfl
    | inr k => rfl
  refine ⟨?_, ?_, ?_, range_dualConeD1 f₁ f₂ f₃ α₃⟩
  · rw [Submodule.eq_bot_iff]; intro v' hv'
    have hker : emb v' ∈ LinearMap.ker (dualConeD3 d₂ α₁) := by
      rw [LinearMap.mem_ker]; ext t; cases t with
      | inl k => rw [dualConeD3_apply_inl, hdual_α₁, hemb_inl, mul_zero]; rfl
      | inr k => exact congr_fun (LinearMap.mem_ker.mp hv') k
    rw [hex.1, Submodule.mem_bot] at hker
    ext j; simpa [emb] using congr_fun hker (e (Sum.inr j))
  · refine le_antisymm ?_ ?_
    · intro y hy
      have hker : Sum.elim (0 : Fin 3 → R) y ∈ LinearMap.ker (dualConeD2 f₁ f₂ f₃ d₃ α₂) := by
        rw [LinearMap.mem_ker, hcone_eq_trimmed, hlift_zero, map_zero, sub_zero]
        exact LinearMap.mem_ker.mp hy
      rw [hex.2.1] at hker; obtain ⟨v, hv⟩ := hker
      have hvinl : ∀ k : Fin 3, v (e (Sum.inl k)) = 0 := fun k ↦ by
        have hk := congr_fun hv (Sum.inl k)
        simp only [dualConeD3_apply_inl, Sum.elim_inl, Pi.zero_apply, hdual_α₁] at hk
        simpa [← mul_assoc] using congrArg (fun x ↦ (((ε k)⁻¹ : Rˣ) : R) * x) hk
      refine ⟨fun j ↦ v (e (Sum.inr j)), ?_⟩
      have hv_eq : emb (fun j ↦ v (e (Sum.inr j))) = v := by
        ext i; cases h : e.symm i with
        | inl k => rw [(Equiv.symm_apply_eq e).mp h, hemb_inl, hvinl k]
        | inr j => rw [(Equiv.symm_apply_eq e).mp h, hemb_inr]
      change dualPi d₂ (emb (fun j ↦ v (e (Sum.inr j)))) = y
      rw [hv_eq]; ext k; exact congr_fun hv (Sum.inr k)
    · rintro _ ⟨v', rfl⟩
      have hmem : dualConeD3 d₂ α₁ (emb v') ∈ LinearMap.ker (dualConeD2 f₁ f₂ f₃ d₃ α₂) := by
        rw [hex.2.1]; exact ⟨emb v', rfl⟩
      have heq : dualConeD3 d₂ α₁ (emb v') =
          Sum.elim (0 : Fin 3 → R) (trimmedDualConeD3 e d₂ v') := by
        ext t; cases t with
        | inl k => rw [dualConeD3_apply_inl, hdual_α₁, hemb_inl, mul_zero]; rfl
        | inr _ => rfl
      rw [heq, LinearMap.mem_ker, hcone_eq_trimmed, hlift_zero, map_zero, sub_zero] at hmem
      exact hmem
  · refine le_antisymm ?_ ?_
    · intro z hz
      obtain ⟨w, hw⟩ : z ∈ LinearMap.range (dualConeD2 f₁ f₂ f₃ d₃ α₂) := by
        rw [← hex.2.2]; exact hz
      have hw_elim : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by ext t; cases t <;> rfl
      rw [hw_elim, hcone_eq_trimmed] at hw
      exact ⟨w ∘ Sum.inr - dualPi d₂ (liftInl (w ∘ Sum.inl)), hw⟩
    · rintro _ ⟨y, rfl⟩
      have hmem : trimmedDualConeD2 d₃ α₂ y ∈ LinearMap.range (dualConeD2 f₁ f₂ f₃ d₃ α₂) :=
        ⟨Sum.elim (0 : Fin 3 → R) y, by rw [hcone_eq_trimmed, hlift_zero, map_zero, sub_zero]⟩
      rw [← hex.2.2] at hmem; exact hmem

/-! ### Matrix-Level Wrappers -/

private lemma matrix_chainMap_to_linear {n₁ n₂ n₃ : ℕ}
    {D₁ : Matrix (Fin 1) (Fin n₁) R} {D₂ : Matrix (Fin n₁) (Fin n₂) R}
    {D₃ : Matrix (Fin n₂) (Fin n₃) R}
    (hD₁ : LinearMap.ker (Matrix.mulVecLin D₁) = LinearMap.range (Matrix.mulVecLin D₂))
    {f₁ f₂ f₃ : R} {A₁ : Matrix (Fin n₁) (Fin 3) R}
    {A₂ : Matrix (Fin n₂) (Fin 3) R} {A₃ : Matrix (Fin n₃) (Fin 1) R}
    (hA₁ : D₁ * A₁ = Matrix.of fun _ j ↦ ![f₁, f₂, f₃] j)
    (hA₂ : D₂ * A₂ = A₁ * koszulD2Matrix f₁ f₂ f₃)
    (hA₃ : D₃ * A₃ = A₂ * Matrix.of fun i _ ↦ ![f₃, -f₂, f₁] i) :
    let d₁ : (Fin n₁ → R) →ₗ[R] R := LinearMap.proj (0 : Fin 1) ∘ₗ Matrix.mulVecLin D₁
    let α₃ : R →ₗ[R] (Fin n₃ → R) := LinearMap.toSpanSingleton R (Fin n₃ → R) (fun k ↦ A₃ k 0)
    LinearMap.ker d₁ = LinearMap.range (Matrix.mulVecLin D₂) ∧
    d₁ ∘ₗ Matrix.mulVecLin A₁ = koszulD1 f₁ f₂ f₃ ∧
    Matrix.mulVecLin D₂ ∘ₗ Matrix.mulVecLin A₂ = Matrix.mulVecLin A₁ ∘ₗ koszulD2 f₁ f₂ f₃ ∧
    Matrix.mulVecLin D₃ ∘ₗ α₃ = Matrix.mulVecLin A₂ ∘ₗ koszulD3 f₁ f₂ f₃ := by
  intro d₁ α₃; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hD₁]; ext v
    simp only [d₁, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply]
    exact ⟨fun h ↦ by ext i; fin_cases i; exact h, fun h ↦ congr_fun h 0⟩
  · refine LinearMap.ext fun v ↦ ?_
    have hmul : (D₁ * A₁).mulVec v 0 = (D₁.mulVec (A₁.mulVec v)) 0 := by rw [Matrix.mulVec_mulVec]
    simp only [d₁, LinearMap.comp_apply, LinearMap.proj_apply, Matrix.mulVecLin_apply,
      koszulD1_apply]
    rw [← hmul, hA₁]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    simpa [Matrix.mulVec_mulVec, koszulD2] using congr_fun (congrArg (fun M ↦ M.mulVec v) hA₂) i
  · refine LinearMap.ext fun r ↦ funext fun i ↦ ?_
    have hmul := congr_fun (congrArg (fun M ↦ M.mulVec ![r]) hA₃) i
    simp only [α₃, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, Matrix.mulVecLin_apply]
    have hlhs : D₃.mulVec (r • fun k ↦ A₃ k 0) i = (D₃ * A₃).mulVec ![r] i := by
      rw [← Matrix.mulVec_mulVec]; congr 1; ext k; simp [Matrix.mulVec, dotProduct, mul_comm]
    have hrhs : A₂.mulVec (koszulD3 f₁ f₂ f₃ r) i =
        (A₂ * Matrix.of fun j (_ : Fin 1) ↦ ![f₃, -f₂, f₁] j).mulVec ![r] i := by
      rw [← Matrix.mulVec_mulVec]; congr 1; ext j
      fin_cases j <;> simp [Matrix.mulVec, dotProduct] <;> ring
    rw [hlhs, hrhs, hmul]

/-- Matrix-differential wrapper for the Peskine–Szpiro mapping cone linkage theorem. -/
theorem isLinkedMod_of_matrixChainMap {n₁ n₂ n₃ : ℕ}
    {D₁ : Matrix (Fin 1) (Fin n₁) R} {D₂ : Matrix (Fin n₁) (Fin n₂) R}
    {D₃ : Matrix (Fin n₂) (Fin n₃) R}
    (hD₃ : LinearMap.ker (Matrix.mulVecLin D₃) = ⊥)
    (hD₂ : LinearMap.ker (Matrix.mulVecLin D₂) = LinearMap.range (Matrix.mulVecLin D₃))
    (hD₁ : LinearMap.ker (Matrix.mulVecLin D₁) = LinearMap.range (Matrix.mulVecLin D₂))
    {f₁ f₂ f₃ : R} (hreg : RingTheory.Sequence.IsWeaklyRegular R [f₁, f₂, f₃])
    {A₁ : Matrix (Fin n₁) (Fin 3) R} {A₂ : Matrix (Fin n₂) (Fin 3) R}
    {A₃ : Matrix (Fin n₃) (Fin 1) R}
    (hA₁ : D₁ * A₁ = Matrix.of fun _ j ↦ ![f₁, f₂, f₃] j)
    (hA₂ : D₂ * A₂ = A₁ * koszulD2Matrix f₁ f₂ f₃)
    (hA₃ : D₃ * A₃ = A₂ * Matrix.of fun i _ ↦ ![f₃, -f₂, f₁] i) :
    (Ideal.ofList [f₁, f₂, f₃]).IsLinkedMod
      (LinearMap.range (LinearMap.proj (0 : Fin 1) ∘ₗ Matrix.mulVecLin D₁))
      (Ideal.ofList [f₁, f₂, f₃] ⊔ Ideal.span (Set.range fun k : Fin n₃ ↦ A₃ k 0)) := by
  obtain ⟨hd₁, hα₁, hα₂, hα₃⟩ := matrix_chainMap_to_linear hD₁ hA₁ hA₂ hA₃
  let α₃ : R →ₗ[R] (Fin n₃ → R) := LinearMap.toSpanSingleton R (Fin n₃ → R) (fun k ↦ A₃ k 0)
  have hrange : Set.range (α₃ 1) = Set.range (fun k : Fin n₃ ↦ A₃ k 0) := by ext x; simp [α₃]
  rw [← hrange]; exact isLinkedMod_of_chainMap hD₃ hD₂ hd₁ hreg hα₁ hα₂ hα₃

/-- Matrix-differential wrapper for the basis-injection trimming theorem. -/
theorem exact_trimmedDualCone_of_matrixChainMap {n₁ n₁' n₂ n₃ : ℕ}
    (e : Fin 3 ⊕ Fin n₁' ≃ Fin n₁) (ε : Fin 3 → Rˣ)
    {D₁ : Matrix (Fin 1) (Fin n₁) R} {D₂ : Matrix (Fin n₁) (Fin n₂) R}
    {D₃ : Matrix (Fin n₂) (Fin n₃) R}
    (hD₃ : LinearMap.ker (Matrix.mulVecLin D₃) = ⊥)
    (hD₂ : LinearMap.ker (Matrix.mulVecLin D₂) = LinearMap.range (Matrix.mulVecLin D₃))
    (hD₁ : LinearMap.ker (Matrix.mulVecLin D₁) = LinearMap.range (Matrix.mulVecLin D₂))
    {f₁ f₂ f₃ : R} (hreg : RingTheory.Sequence.IsWeaklyRegular R [f₁, f₂, f₃])
    {A₁ : Matrix (Fin n₁) (Fin 3) R} {A₂ : Matrix (Fin n₂) (Fin 3) R}
    {A₃ : Matrix (Fin n₃) (Fin 1) R}
    (hA₁ : D₁ * A₁ = Matrix.of fun _ j ↦ ![f₁, f₂, f₃] j)
    (hA₂ : D₂ * A₂ = A₁ * koszulD2Matrix f₁ f₂ f₃)
    (hA₃ : D₃ * A₃ = A₂ * Matrix.of fun i _ ↦ ![f₃, -f₂, f₁] i)
    (hA₁_inl : ∀ k l : Fin 3, A₁ (e (Sum.inl k)) l = if k = l then (ε k : R) else 0)
    (hA₁_inr : ∀ (j : Fin n₁') (l : Fin 3), A₁ (e (Sum.inr j)) l = 0) :
    let α₃ : R →ₗ[R] (Fin n₃ → R) :=
      LinearMap.toSpanSingleton R (Fin n₃ → R) (fun k ↦ A₃ k 0)
    LinearMap.ker (trimmedDualConeD3 e (Matrix.mulVecLin D₂)) = ⊥ ∧
    LinearMap.ker (trimmedDualConeD2 (Matrix.mulVecLin D₃) (Matrix.mulVecLin A₂)) =
      LinearMap.range (trimmedDualConeD3 e (Matrix.mulVecLin D₂)) ∧
    LinearMap.ker (trimmedDualConeD1 f₁ f₂ f₃ α₃) =
      LinearMap.range (trimmedDualConeD2 (Matrix.mulVecLin D₃) (Matrix.mulVecLin A₂)) ∧
    LinearMap.range (trimmedDualConeD1 f₁ f₂ f₃ α₃) =
      Ideal.ofList [f₁, f₂, f₃] ⊔ Ideal.span (Set.range fun k : Fin n₃ ↦ A₃ k 0) := by
  obtain ⟨hd₁, hα₁, hα₂, hα₃⟩ := matrix_chainMap_to_linear hD₁ hA₁ hA₂ hA₃
  let α₃ : R →ₗ[R] (Fin n₃ → R) := LinearMap.toSpanSingleton R (Fin n₃ → R) (fun k ↦ A₃ k 0)
  have hα₁_inl : ∀ (v : Fin 3 → R) (k : Fin 3),
      Matrix.mulVecLin A₁ v (e (Sum.inl k)) = (ε k : R) * v k := fun v k ↦ by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hA₁_inl]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk; simp [Ne.symm hlk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hα₁_inr : ∀ (v : Fin 3 → R) (j : Fin n₁'),
      Matrix.mulVecLin A₁ v (e (Sum.inr j)) = 0 := fun v j ↦ by
    simp [Matrix.mulVec, dotProduct, hA₁_inr]
  have hres := exact_trimmedDualCone e ε hD₃ hD₂ hd₁ hreg hα₁ hα₂ hα₃ hα₁_inl hα₁_inr
  have hrange : Set.range (α₃ 1) = Set.range (fun k : Fin n₃ ↦ A₃ k 0) := by ext x; simp [α₃]
  simpa [hrange] using hres

end TrimmedDualCone

section LinkageClasses

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma ringEquiv_isRegular_map (e : R ≃+* S) {rs : List R}
    (hreg : RingTheory.Sequence.IsRegular R rs) : RingTheory.Sequence.IsRegular S (rs.map e) := by
  have : RingHomInvPair e.toRingHom e.symm.toRingHom := ⟨e.symm_comp, e.comp_symm⟩
  have : RingHomInvPair e.symm.toRingHom e.toRingHom := ⟨e.comp_symm, e.symm_comp⟩
  let eL : R ≃ₛₗ[e.toRingHom] S :=
    { toEquiv := e.toEquiv, map_add' := e.map_add, map_smul' := fun r x ↦ e.map_mul r x }
  exact (eL.isRegular_congr' rs).mp hreg

private lemma ideal_map_symm_map (e : R ≃+* S) (I : Ideal R) :
    Ideal.map e.symm (Ideal.map e I) = I := by
  ext x; rw [Ideal.mem_map_iff_of_surjective e.symm e.symm.surjective]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨e x, Ideal.mem_map_of_mem e hx, e.symm_apply_apply x⟩⟩
  obtain ⟨z, hz, rfl⟩ := (Ideal.mem_map_iff_of_surjective e e.surjective).mp hy
  rwa [← hyx, e.symm_apply_apply]

/-- Two ideals `J, K` of a commutative ring `R` are **directly linked** if there exists a regular
sequence `rs : List R` on `R` such that `J` and `K` are linked modulo `Ideal.ofList rs`. -/
def DirectlyLinked (J K : Ideal R) : Prop :=
  ∃ rs : List R, RingTheory.Sequence.IsRegular R rs ∧ (Ideal.ofList rs).IsLinkedMod J K

@[grind =] theorem directlyLinked_iff {J K : Ideal R} :
    DirectlyLinked J K ↔
      ∃ rs : List R, RingTheory.Sequence.IsRegular R rs ∧ (Ideal.ofList rs).IsLinkedMod J K :=
  Iff.rfl

/-- Constructor for `Ideal.DirectlyLinked` from a regular sequence and `Ideal.IsLinkedMod`. -/
theorem directlyLinked_of_isLinkedMod {rs : List R} {J K : Ideal R}
    (hreg : RingTheory.Sequence.IsRegular R rs) (hlink : (Ideal.ofList rs).IsLinkedMod J K) :
    DirectlyLinked J K := ⟨rs, hreg, hlink⟩

/-- Symmetry of direct linkage. -/
@[symm] theorem DirectlyLinked.symm {J K : Ideal R} (h : DirectlyLinked J K) : DirectlyLinked K J :=
  let ⟨rs, hreg, hlink⟩ := h; ⟨rs, hreg, hlink.symm⟩

/-- Commutativity of direct linkage. -/
theorem directlyLinked_comm {J K : Ideal R} : DirectlyLinked J K ↔ DirectlyLinked K J :=
  ⟨DirectlyLinked.symm, DirectlyLinked.symm⟩

/-- Ring equivalences preserve direct linkage. -/
theorem DirectlyLinked.map {J K : Ideal R} (h : DirectlyLinked J K) (e : R ≃+* S) :
    DirectlyLinked (Ideal.map e J) (Ideal.map e K) := by
  obtain ⟨rs, hreg, hlink⟩ := h
  refine ⟨rs.map e, ringEquiv_isRegular_map e hreg, ?_⟩
  have hmap : Ideal.ofList (rs.map e) = Ideal.map e (Ideal.ofList rs) :=
    (Ideal.map_ofList e.toRingHom rs).symm
  rw [hmap]; exact hlink.map e

/-- Direct linkage is invariant under ring equivalences. -/
theorem _root_.RingEquiv.directlyLinked_map_iff (e : R ≃+* S) {J K : Ideal R} :
    DirectlyLinked (Ideal.map e J) (Ideal.map e K) ↔ DirectlyLinked J K :=
  ⟨fun h ↦ by have h' := h.map e.symm; rwa [ideal_map_symm_map, ideal_map_symm_map] at h',
   fun h ↦ h.map e⟩

/-- Two ideals `J, K` of a commutative ring `R` lie in the same **linkage class** if they are
related by the reflexive-transitive closure of `Ideal.DirectlyLinked`. -/
def InLinkageClass (J K : Ideal R) : Prop := Relation.ReflTransGen DirectlyLinked J K

theorem inLinkageClass_def {J K : Ideal R} :
    InLinkageClass J K ↔ Relation.ReflTransGen DirectlyLinked J K := Iff.rfl

/-- Reflexivity of `Ideal.InLinkageClass`. -/
@[refl] theorem InLinkageClass.refl (J : Ideal R) : InLinkageClass J J := Relation.ReflTransGen.refl

/-- Every directly linked pair lies in the same linkage class. -/
theorem InLinkageClass.of_directlyLinked {J K : Ideal R} (h : DirectlyLinked J K) :
    InLinkageClass J K := Relation.ReflTransGen.single h

/-- Ideals linked modulo a regular sequence lie in the same linkage class. -/
theorem InLinkageClass.of_isLinkedMod {rs : List R} {J K : Ideal R}
    (hreg : RingTheory.Sequence.IsRegular R rs) (hlink : (Ideal.ofList rs).IsLinkedMod J K) :
    InLinkageClass J K := InLinkageClass.of_directlyLinked ⟨rs, hreg, hlink⟩

/-- Transitivity of `Ideal.InLinkageClass`. -/
@[trans] theorem InLinkageClass.trans {I J K : Ideal R}
    (h₁ : InLinkageClass I J) (h₂ : InLinkageClass J K) : InLinkageClass I K :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Symmetry of `Ideal.InLinkageClass`. -/
@[symm] theorem InLinkageClass.symm {J K : Ideal R} (h : InLinkageClass J K) :
    InLinkageClass K J := by
  induction h with
  | refl => exact InLinkageClass.refl _
  | tail _ hstep ih => exact (InLinkageClass.of_directlyLinked hstep.symm).trans ih

/-- Commutativity of `Ideal.InLinkageClass`. -/
theorem inLinkageClass_comm {J K : Ideal R} : InLinkageClass J K ↔ InLinkageClass K J :=
  ⟨InLinkageClass.symm, InLinkageClass.symm⟩

/-- `Ideal.InLinkageClass` is an equivalence relation on `Ideal R`. -/
theorem equivalence_inLinkageClass : Equivalence (InLinkageClass (R := R)) :=
  ⟨InLinkageClass.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Ring equivalences preserve linkage equivalence classes. -/
theorem InLinkageClass.map {J K : Ideal R} (h : InLinkageClass J K) (e : R ≃+* S) :
    InLinkageClass (Ideal.map e J) (Ideal.map e K) := by
  induction h with
  | refl => exact InLinkageClass.refl _
  | tail _ hstep ih => exact ih.trans (InLinkageClass.of_directlyLinked (hstep.map e))

/-- Linkage equivalence is invariant under ring equivalences. -/
theorem _root_.RingEquiv.inLinkageClass_map_iff (e : R ≃+* S) {J K : Ideal R} :
    InLinkageClass (Ideal.map e J) (Ideal.map e K) ↔ InLinkageClass J K :=
  ⟨fun h ↦ by have h' := h.map e.symm; rwa [ideal_map_symm_map, ideal_map_symm_map] at h',
   fun h ↦ h.map e⟩

/-- An ideal `I` of a commutative ring `R` is a **complete intersection ideal** if it is generated
by a regular sequence on `R`. -/
def IsCompleteIntersectionIdeal (I : Ideal R) : Prop :=
  ∃ rs : List R, RingTheory.Sequence.IsRegular R rs ∧ I = Ideal.ofList rs

@[grind =] theorem isCompleteIntersectionIdeal_iff {I : Ideal R} :
    IsCompleteIntersectionIdeal I ↔
      ∃ rs : List R, RingTheory.Sequence.IsRegular R rs ∧ I = Ideal.ofList rs := Iff.rfl

/-- Constructor for `Ideal.IsCompleteIntersectionIdeal` from a regular sequence. -/
theorem isCompleteIntersectionIdeal_ofList {rs : List R}
    (hreg : RingTheory.Sequence.IsRegular R rs) :
    IsCompleteIntersectionIdeal (Ideal.ofList rs) := ⟨rs, hreg, rfl⟩

/-- Ring equivalences preserve complete intersection ideals. -/
theorem IsCompleteIntersectionIdeal.map {I : Ideal R} (h : IsCompleteIntersectionIdeal I)
    (e : R ≃+* S) : IsCompleteIntersectionIdeal (Ideal.map e I) := by
  obtain ⟨rs, hreg, rfl⟩ := h
  exact ⟨rs.map e, ringEquiv_isRegular_map e hreg, Ideal.map_ofList e.toRingHom rs⟩

/-- Complete intersection ideals are invariant under ring equivalences. -/
theorem _root_.RingEquiv.isCompleteIntersectionIdeal_map_iff (e : R ≃+* S) {I : Ideal R} :
    IsCompleteIntersectionIdeal (Ideal.map e I) ↔ IsCompleteIntersectionIdeal I :=
  ⟨fun h ↦ by have h' := h.map e.symm; rwa [ideal_map_symm_map] at h', fun h ↦ h.map e⟩

/-- An ideal `I` of a commutative ring `R` lies in the **linkage class of a complete intersection**
(**licci**) if it is linked in finitely many steps to a complete intersection ideal. -/
def InCompleteIntersectionLinkageClass (I : Ideal R) : Prop :=
  ∃ C : Ideal R, IsCompleteIntersectionIdeal C ∧ InLinkageClass I C

@[grind =] theorem inCompleteIntersectionLinkageClass_iff {I : Ideal R} :
    InCompleteIntersectionLinkageClass I ↔
      ∃ C : Ideal R, IsCompleteIntersectionIdeal C ∧ InLinkageClass I C := Iff.rfl

/-- Every complete intersection ideal is licci. -/
theorem InCompleteIntersectionLinkageClass.of_isCompleteIntersectionIdeal {I : Ideal R}
    (h : IsCompleteIntersectionIdeal I) : InCompleteIntersectionLinkageClass I :=
  ⟨I, h, InLinkageClass.refl I⟩

/-- Being licci is preserved across linkage equivalence classes. -/
theorem InCompleteIntersectionLinkageClass.of_inLinkageClass {I J : Ideal R}
    (hIJ : InLinkageClass I J) (hJ : InCompleteIntersectionLinkageClass J) :
    InCompleteIntersectionLinkageClass I :=
  let ⟨C, hC, hJC⟩ := hJ; ⟨C, hC, hIJ.trans hJC⟩

/-- Being licci is preserved across a single direct link. -/
theorem InCompleteIntersectionLinkageClass.of_directlyLinked {I J : Ideal R}
    (hIJ : DirectlyLinked I J) (hJ : InCompleteIntersectionLinkageClass J) :
    InCompleteIntersectionLinkageClass I :=
  hJ.of_inLinkageClass (InLinkageClass.of_directlyLinked hIJ)

/-- Being licci is preserved across an explicit link modulo a regular sequence. -/
theorem InCompleteIntersectionLinkageClass.of_isLinkedMod {rs : List R} {I J : Ideal R}
    (hreg : RingTheory.Sequence.IsRegular R rs) (hlink : (Ideal.ofList rs).IsLinkedMod I J)
    (hJ : InCompleteIntersectionLinkageClass J) :
    InCompleteIntersectionLinkageClass I := hJ.of_directlyLinked ⟨rs, hreg, hlink⟩

/-- Ring equivalences preserve licci ideals. -/
theorem InCompleteIntersectionLinkageClass.map {I : Ideal R}
    (h : InCompleteIntersectionLinkageClass I) (e : R ≃+* S) :
    InCompleteIntersectionLinkageClass (Ideal.map e I) :=
  let ⟨C, hC, hIC⟩ := h; ⟨Ideal.map e C, hC.map e, hIC.map e⟩

/-- The licci property is invariant under ring equivalences. -/
theorem _root_.RingEquiv.inCompleteIntersectionLinkageClass_map_iff (e : R ≃+* S) {I : Ideal R} :
    InCompleteIntersectionLinkageClass (Ideal.map e I) ↔ InCompleteIntersectionLinkageClass I :=
  ⟨fun h ↦ by have h' := h.map e.symm; rwa [ideal_map_symm_map] at h', fun h ↦ h.map e⟩

end LinkageClasses

end Ideal

section Witnesses

private lemma mvPoly_isRegular_pow_three (n : ℕ) (hn : n ≠ 0) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ)
      [(MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) ^ n,
       MvPolynomial.X 1, MvPolynomial.X 2] := by
  let x₀ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
  let x₁ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
  let x₂ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
  have hcoord : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) [x₀, x₁, x₂] := by
    simpa [x₀, x₁, x₂] using
      MvPolynomial.isRegular_map_X (R := ℚ) ([0, 1, 2] : List (Fin 3)) (by decide)
  let e : Fin ([x₀, x₁, x₂] : List (MvPolynomial (Fin 3) ℚ)).length → ℕ := ![n, 1, 1]
  have he : ∀ i, e i ≠ 0 := fun i ↦ by
    fin_cases i <;> [exact hn; exact one_ne_zero; exact one_ne_zero]
  have hpow := (RingTheory.Sequence.isRegular_powList_iff (MvPolynomial (Fin 3) ℚ)
    [x₀, x₁, x₂] he).mpr hcoord
  have hpow_eq : RingTheory.Sequence.powList ([x₀, x₁, x₂] : List (MvPolynomial (Fin 3) ℚ)) e =
      [x₀ ^ n, x₁, x₂] := by
    rw [RingTheory.Sequence.powList_cons, RingTheory.Sequence.powList_cons,
      RingTheory.Sequence.powList_cons, RingTheory.Sequence.powList_nil]; simp [e]
  rwa [hpow_eq] at hpow

/-- Positive witness of Peskine–Szpiro mapping cone linkage: over `MvPolynomial (Fin 3) ℚ`,
the ideals `(X₀², X₁, X₂)` and `(X₀, X₁, X₂)` are linked modulo `(X₀³, X₁, X₂)`. -/
theorem MvPolynomial.isLinkedMod_sq_linear_rat :
    let x₀ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
    let x₁ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
    let x₂ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
    (Ideal.ofList [x₀ ^ 3, x₁, x₂]).IsLinkedMod
      (Ideal.ofList [x₀ ^ 2, x₁, x₂]) (Ideal.ofList [x₀, x₁, x₂]) := by
  intro x₀ x₁ x₂
  have hreg2 := mvPoly_isRegular_pow_three 2 (by decide)
  have hreg3 := mvPoly_isRegular_pow_three 3 (by decide)
  let d₁ := Ideal.koszulD1 (x₀ ^ 2) x₁ x₂; let d₂ := Ideal.koszulD2 (x₀ ^ 2) x₁ x₂
  let d₃ := Ideal.koszulD3 (x₀ ^ 2) x₁ x₂
  let α₁ := Matrix.mulVecLin (Matrix.diagonal ![x₀, (1 : MvPolynomial (Fin 3) ℚ), 1])
  let α₂ := Matrix.mulVecLin (Matrix.diagonal ![x₀, x₀, (1 : MvPolynomial (Fin 3) ℚ)])
  let d₃' : (Fin 1 → MvPolynomial (Fin 3) ℚ) →ₗ[MvPolynomial (Fin 3) ℚ]
      (Fin 3 → MvPolynomial (Fin 3) ℚ) := d₃ ∘ₗ LinearMap.proj (0 : Fin 1)
  let α₃ : MvPolynomial (Fin 3) ℚ →ₗ[MvPolynomial (Fin 3) ℚ]
      (Fin 1 → MvPolynomial (Fin 3) ℚ) := LinearMap.toSpanSingleton _ _ (fun _ ↦ x₀)
  have hd₃' : LinearMap.ker d₃' = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv
    have h0 : v 0 ∈ LinearMap.ker d₃ := hv
    rw [Ideal.ker_koszulD3_of_isWeaklyRegular hreg2.toIsWeaklyRegular, Submodule.mem_bot] at h0
    exact funext fun i ↦ by fin_cases i; exact h0
  have hd₂' : LinearMap.ker d₂ = LinearMap.range d₃' := by
    rw [Ideal.ker_koszulD2_of_isWeaklyRegular hreg2.toIsWeaklyRegular]
    exact le_antisymm (fun _ ⟨r, hr⟩ ↦ ⟨fun _ ↦ r, hr⟩) (fun _ ⟨v, hv⟩ ↦ ⟨v 0, hv⟩)
  have hd₁' := Ideal.ker_koszulD1_of_isWeaklyRegular hreg2.toIsWeaklyRegular
  have hα₁ : d₁ ∘ₗ α₁ = Ideal.koszulD1 (x₀ ^ 3) x₁ x₂ :=
    LinearMap.ext fun v ↦ by simp [d₁, α₁, Matrix.mulVec_diagonal]; ring
  have hα₂ : d₂ ∘ₗ α₂ = α₁ ∘ₗ Ideal.koszulD2 (x₀ ^ 3) x₁ x₂ :=
    LinearMap.ext fun v ↦ funext fun i ↦ by
      fin_cases i <;> simp [d₂, α₁, α₂, Matrix.mulVec_diagonal] <;> ring
  have hα₃ : d₃' ∘ₗ α₃ = α₂ ∘ₗ Ideal.koszulD3 (x₀ ^ 3) x₁ x₂ :=
    LinearMap.ext fun r ↦ funext fun i ↦ by
      fin_cases i <;> simp [d₃', d₃, α₃, α₂, Matrix.mulVec_diagonal] <;> ring
  have hlink := Ideal.isLinkedMod_of_chainMap hd₃' hd₂' hd₁' hreg3.toIsWeaklyRegular hα₁ hα₂ hα₃
  have hJ : LinearMap.range d₁ = Ideal.ofList [x₀ ^ 2, x₁, x₂] := Ideal.range_koszulD1 _ _ _
  have hK : Ideal.ofList [x₀ ^ 3, x₁, x₂] ⊔ Ideal.span (Set.range (α₃ 1)) =
      Ideal.ofList [x₀, x₁, x₂] := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rw [Ideal.ofList, Ideal.span_le]; intro p hp
      rcases (by simpa using hp : p = x₀ ^ 3 ∨ p = x₁ ∨ p = x₂) with rfl | rfl | rfl
      · exact (show x₀ ^ 3 = x₀ ^ 2 * x₀ by ring) ▸
          Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
      exact (show α₃ 1 i = x₀ by simp [α₃]) ▸ Ideal.subset_span (by simp)
    · rw [Ideal.ofList, Ideal.span_le]; intro p hp
      rcases (by simpa using hp : p = x₀ ∨ p = x₁ ∨ p = x₂) with rfl | rfl | rfl
      · exact Ideal.mem_sup_right (Ideal.subset_span ⟨0, by simp [α₃]⟩)
      · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
      · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
  rwa [hJ, hK] at hlink

/-- Positive witness of licci membership: over `MvPolynomial (Fin 3) ℚ`, `(X₀², X₁, X₂)` lies in
the linkage class of a complete intersection. -/
theorem MvPolynomial.inCompleteIntersectionLinkageClass_sq :
    let x₀ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
    let x₁ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
    let x₂ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
    Ideal.InCompleteIntersectionLinkageClass (Ideal.ofList [x₀ ^ 2, x₁, x₂]) := by
  intro x₀ x₁ x₂
  have hreg1 : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℚ) [x₀, x₁, x₂] := by
    simpa [x₀, x₁, x₂] using
      MvPolynomial.isRegular_map_X (R := ℚ) ([0, 1, 2] : List (Fin 3)) (by decide)
  exact (Ideal.InCompleteIntersectionLinkageClass.of_isCompleteIntersectionIdeal
    (Ideal.isCompleteIntersectionIdeal_ofList hreg1)).of_isLinkedMod
    (mvPoly_isRegular_pow_three 3 (by decide)) MvPolynomial.isLinkedMod_sq_linear_rat

/-- Negative nontrivial witness: over `MvPolynomial (Fin 3) ℚ`, the ideal `(X₀, X₁)` is not linked
to `(X₀², X₁)` modulo `(X₀², X₁)`. -/
theorem MvPolynomial.not_isLinkedMod_X0_X1_sq :
    let x₀ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
    let x₁ : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
    ¬ (Ideal.ofList [x₀ ^ 2, x₁]).IsLinkedMod
        (Ideal.ofList [x₀, x₁]) (Ideal.ofList [x₀ ^ 2, x₁]) := by
  intro x₀ x₁ hlink
  have h1 : (1 : MvPolynomial (Fin 3) ℚ) ∈ Ideal.ofList [x₀, x₁] :=
    (Ideal.eq_top_of_isLinkedMod_self hlink).symm ▸ trivial
  have hle : Ideal.ofList [x₀, x₁] ≤
      RingHom.ker (MvPolynomial.constantCoeff (R := ℚ) (σ := Fin 3)) := by
    rw [Ideal.ofList, Ideal.span_le]; intro p hp
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [x₀, x₁]
  simpa using hle h1

end Witnesses
