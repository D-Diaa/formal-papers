module

public import TauCeti.Analysis.Holder.Algebra
public import TauCeti.Analysis.Holder.Little

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Topology.MetricSpace.Holder

/-!
# Calculus, Bilinear Closure, and Closed Subalgebras of Little Hölder Functions

This module develops the degenerate-exponent characterizations, Lipschitz precomposition and
postcomposition laws, bounded bilinear closure, closed unital subalgebra structure, and inverse
permanence for the little Hölder predicate `TauCeti.MemLittleHolder α f` and the little Hölder
subspace `TauCeti.HolderSpace.littleHolder α X Y` inside `TauCeti.HolderSpace α X Y`.

## Main declarations

* `TauCeti.memLittleHolder_zero_iff`: at exponent `0`, `MemLittleHolder 0 f` is equivalent to
  `UniformContinuous f`.
* `TauCeti.MemLittleHolder.eq_const_of_one_le`,
  `TauCeti.memLittleHolder_iff_forall_eq_of_one_le`,
  `TauCeti.HolderSpace.mem_littleHolder_iff_forall_eq_of_one_le`: on any real normed space `E`,
  every little `α`-Hölder map with `1 ≤ α` into a metric space is constant.
* `TauCeti.MemLittleHolder.comp_lipschitzWith`, `LipschitzWith.comp_memLittleHolder`,
  `TauCeti.HolderSpace.compLipschitzL_mem_littleHolder`,
  `TauCeti.HolderSpace.compLeftL_mem_littleHolder`: invariance of little Hölder regularity and of
  `littleHolder` under Lipschitz precomposition and Lipschitz / continuous-linear postcomposition.
* `TauCeti.MemLittleHolder.comp₂`, `TauCeti.HolderSpace.compHolder₂_mem_littleHolder`: closure of
  bounded little Hölder maps and of `littleHolder` under continuous bilinear pairings.
* `TauCeti.HolderSpace.littleHolderSubalgebra`,
  `TauCeti.HolderSpace.isClosed_littleHolderSubalgebra`: the closed unital `ℝ`-subalgebra
  `h^{0,α}(X, A)` of `TauCeti.HolderSpace α X A` for a unital real normed algebra `A`.
* `TauCeti.HolderSpace.inv_mem_littleHolder`,
  `TauCeti.HolderSpace.memLittleHolder_val_inv_iff`,
  `TauCeti.HolderSpace.mem_littleHolder_inv_iff`,
  `TauCeti.HolderSpace.ringInverse_mem_littleHolder`: inverse permanence of `littleHolder α X A`
  inside `TauCeti.HolderSpace α X A`.
* `TauCeti.HolderSpace.sinHolder`, `TauCeti.HolderSpace.sinHolder_one_notMem_littleHolder`,
  `TauCeti.HolderSpace.sinHolder_one_half_mem_littleHolder`: smooth `1`-Lipschitz witness `Real.sin`
  separating `HolderSpace 1 ℝ ℝ` from `littleHolder 1 ℝ ℝ` while lying in
  `littleHolder (1 / 2) ℝ ℝ` as a non-constant element.
-/

public section

noncomputable section

open Set
open scoped NNReal ContDiff BoundedContinuousFunction

namespace TauCeti

/-! ### Degenerate exponents and Lipschitz composition for `MemLittleHolder` -/

section DegenerateAndComposition

/-- At exponent `0`, a map between pseudometric spaces is little `0`-Hölder if and only if it is
uniformly continuous. -/
@[simp, grind =]
theorem memLittleHolder_zero_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} : MemLittleHolder 0 f ↔ UniformContinuous f := by
  rw [memLittleHolder_iff, Metric.uniformContinuous_iff]
  constructor
  · intro hf ε hε
    obtain ⟨δ, hδ, h⟩ := hf (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun {x y} hxy ↦ ?_⟩
    have hle := h x y hxy
    rw [NNReal.coe_zero, Real.rpow_zero, mul_one] at hle
    exact hle.trans_lt (half_lt_self hε)
  · intro huc ε hε
    obtain ⟨δ, hδ, h⟩ := huc ε hε
    refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
    rw [NNReal.coe_zero, Real.rpow_zero, mul_one]
    exact (h hxy).le

/-- On a real normed vector space `E`, every little `α`-Hölder map into a metric space `Y` with
`1 ≤ α` is constant. -/
theorem MemLittleHolder.eq_const_of_one_le {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace Y] {α : ℝ≥0} {f : E → Y} (hf : MemLittleHolder α f) (hα : 1 ≤ α) (x y : E) :
    f x = f y := by
  by_contra hne
  have hdist_pos : 0 < dist (f x) (f y) := dist_pos.mpr hne
  set D := dist (f x) (f y)
  set ε' := D / (2 * (‖y - x‖ + 1))
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hloc⟩ := memLittleHolder_iff.mp hf ε' hε'
  set r := min δ 1
  have hr : 0 < r := lt_min hδ zero_lt_one
  obtain ⟨n, hn⟩ := exists_nat_gt (‖y - x‖ / r)
  set N : ℕ := n + 1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hstep_lt : ‖y - x‖ / (N : ℝ) < r := by
    rw [div_lt_iff₀ hNpos]
    have hn' : ‖y - x‖ < (n : ℝ) * r := (div_lt_iff₀ hr).mp hn
    have hle : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ n
    exact (hn'.trans_le (mul_le_mul_of_nonneg_right hle hr.le)).trans_eq (mul_comm _ _)
  let z : ℕ → E := fun j ↦ x + ((j : ℝ) / (N : ℝ)) • (y - x)
  have hz_step : ∀ j : ℕ, dist (z j) (z (j + 1)) = ‖y - x‖ / (N : ℝ) := fun j ↦ by
    have hsub : z (j + 1) - z j = ((1 : ℝ) / (N : ℝ)) • (y - x) := by
      simp only [z, Nat.cast_add, Nat.cast_one, add_div, add_smul]
      abel
    rw [dist_comm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by positivity), one_div,
      inv_mul_eq_div]
  have hf_step : ∀ j : ℕ, dist (f (z j)) (f (z (j + 1))) ≤ ε' * (‖y - x‖ / (N : ℝ)) := fun j ↦ by
    have hd_lt_δ : dist (z j) (z (j + 1)) < δ :=
      (hz_step j).trans_lt (hstep_lt.trans_le (min_le_left _ _))
    have hd_le_one : dist (z j) (z (j + 1)) ≤ 1 :=
      (hz_step j).le.trans (hstep_lt.le.trans (min_le_right _ _))
    have hrpow : dist (z j) (z (j + 1)) ^ (α : ℝ) ≤ dist (z j) (z (j + 1)) := by
      rcases eq_or_lt_of_le (dist_nonneg (x := z j) (y := z (j + 1))) with hd0 | hdpos
      · rw [← hd0, Real.zero_rpow]
        have hα0 : (0 : ℝ) < (α : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hα)
        exact hα0.ne'
      · calc
          dist (z j) (z (j + 1)) ^ (α : ℝ) ≤ dist (z j) (z (j + 1)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hdpos hd_le_one (by exact_mod_cast hα)
          _ = dist (z j) (z (j + 1)) := Real.rpow_one _
    calc
      dist (f (z j)) (f (z (j + 1))) ≤ ε' * dist (z j) (z (j + 1)) ^ (α : ℝ) :=
        hloc (z j) (z (j + 1)) hd_lt_δ
      _ ≤ ε' * dist (z j) (z (j + 1)) := by gcongr
      _ = ε' * (‖y - x‖ / (N : ℝ)) := by rw [hz_step]
  have htele : ∀ k : ℕ, dist (f (z 0)) (f (z k)) ≤ (k : ℝ) * (ε' * (‖y - x‖ / (N : ℝ))) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        dist (f (z 0)) (f (z (k + 1))) ≤
            dist (f (z 0)) (f (z k)) + dist (f (z k)) (f (z (k + 1))) := dist_triangle _ _ _
        _ ≤ (k : ℝ) * (ε' * (‖y - x‖ / (N : ℝ))) + ε' * (‖y - x‖ / (N : ℝ)) :=
          add_le_add ih (hf_step k)
        _ = ((k + 1 : ℕ) : ℝ) * (ε' * (‖y - x‖ / (N : ℝ))) := by
          push_cast
          ring
  have hz0 : z 0 = x := by simp [z]
  have hzN : z N = y := by simp [z]
  have htotal := htele N
  rw [hz0, hzN] at htotal
  have hcancel : (N : ℝ) * (ε' * (‖y - x‖ / (N : ℝ))) = ε' * ‖y - x‖ := by
    field_simp
  rw [hcancel] at htotal
  have hlt : ε' * ‖y - x‖ < D := by
    have hfrac : ‖y - x‖ / (2 * (‖y - x‖ + 1)) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [norm_nonneg (y - x)])
    calc
      ε' * ‖y - x‖ = D * (‖y - x‖ / (2 * (‖y - x‖ + 1))) := by
        simp only [ε']
        ring
      _ < D * 1 := by gcongr
      _ = D := mul_one D
  exact (htotal.trans_lt hlt).false

/-- On a real normed space `E`, `MemLittleHolder α f` for `1 ≤ α` is equivalent to constancy of
`f`. -/
@[simp, grind =]
theorem memLittleHolder_iff_forall_eq_of_one_le {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MetricSpace Y] {α : ℝ≥0} {f : E → Y} (hα : 1 ≤ α) :
    MemLittleHolder α f ↔ ∀ x y : E, f x = f y := by
  refine ⟨fun hf ↦ hf.eq_const_of_one_le hα, fun h ↦ ?_⟩
  have heq : f = fun _ : E ↦ f 0 := funext fun x ↦ h x 0
  rw [heq]
  exact memLittleHolder_const (f 0)

/-- Precomposing a little `α`-Hölder map with a `K`-Lipschitz map yields a little `α`-Hölder map. -/
theorem MemLittleHolder.comp_lipschitzWith {X X' Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace X'] [PseudoMetricSpace Y] {α K : ℝ≥0} {f : X → Y} {φ : X' → X}
    (hf : MemLittleHolder α f) (hφ : LipschitzWith K φ) : MemLittleHolder α (f ∘ φ) := by
  rw [memLittleHolder_iff] at hf ⊢
  intro ε hε
  set M : ℝ := (K : ℝ) ^ (α : ℝ) + 1
  have hM : 0 < M := by positivity
  obtain ⟨δ₀, hδ₀, h⟩ := hf (ε / M) (div_pos hε hM)
  refine ⟨δ₀ / ((K : ℝ) + 1), div_pos hδ₀ (by positivity), fun x y hxy ↦ ?_⟩
  have hφ_lt : dist (φ x) (φ y) < δ₀ := by
    have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    calc
      dist (φ x) (φ y) ≤ (K : ℝ) * dist x y := hφ.dist_le_mul x y
      _ ≤ (K : ℝ) * (δ₀ / ((K : ℝ) + 1)) := by gcongr
      _ < ((K : ℝ) + 1) * (δ₀ / ((K : ℝ) + 1)) := by
        have hpos : 0 < δ₀ / ((K : ℝ) + 1) := div_pos hδ₀ hK1
        nlinarith
      _ = δ₀ := mul_div_cancel₀ δ₀ hK1.ne'
  have hrpow : dist (φ x) (φ y) ^ (α : ℝ) ≤ (K : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ) := by
    calc
      dist (φ x) (φ y) ^ (α : ℝ) ≤ ((K : ℝ) * dist x y) ^ (α : ℝ) :=
        Real.rpow_le_rpow dist_nonneg (hφ.dist_le_mul x y) α.coe_nonneg
      _ = (K : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ) := Real.mul_rpow K.coe_nonneg dist_nonneg
  have hratio : (K : ℝ) ^ (α : ℝ) / M ≤ 1 := (div_le_one hM).mpr (by simp [M])
  calc
    dist ((f ∘ φ) x) ((f ∘ φ) y) ≤ ε / M * dist (φ x) (φ y) ^ (α : ℝ) := h (φ x) (φ y) hφ_lt
    _ ≤ ε / M * ((K : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ)) := by gcongr
    _ = ((K : ℝ) ^ (α : ℝ) / M) * (ε * dist x y ^ (α : ℝ)) := by ring
    _ ≤ ε * dist x y ^ (α : ℝ) := mul_le_of_le_one_left (by positivity) hratio

/-- Postcomposing a little `α`-Hölder map with an `L`-Lipschitz map yields a little `α`-Hölder
map. -/
theorem _root_.LipschitzWith.comp_memLittleHolder {X Y Y' : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace Y'] {α L : ℝ≥0} {ψ : Y → Y'} {f : X → Y}
    (hψ : LipschitzWith L ψ) (hf : MemLittleHolder α f) : MemLittleHolder α (ψ ∘ f) := by
  rw [memLittleHolder_iff] at hf ⊢
  intro ε hε
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  obtain ⟨δ, hδ, h⟩ := hf (ε / ((L : ℝ) + 1)) (div_pos hε hL1)
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  have hratio : (L : ℝ) / ((L : ℝ) + 1) ≤ 1 := (div_le_one hL1).mpr (by linarith)
  calc
    dist ((ψ ∘ f) x) ((ψ ∘ f) y) ≤ (L : ℝ) * dist (f x) (f y) := hψ.dist_le_mul (f x) (f y)
    _ ≤ (L : ℝ) * (ε / ((L : ℝ) + 1) * dist x y ^ (α : ℝ)) := by gcongr; exact h x y hxy
    _ = ((L : ℝ) / ((L : ℝ) + 1)) * (ε * dist x y ^ (α : ℝ)) := by ring
    _ ≤ ε * dist x y ^ (α : ℝ) := mul_le_of_le_one_left (by positivity) hratio

end DegenerateAndComposition

/-! ### Bounded bilinear closure of `MemLittleHolder` -/

section Bilinear

/-- A continuous bilinear map sends two uniformly bounded little `α`-Hölder maps to a little
`α`-Hölder map. -/
theorem MemLittleHolder.comp₂ {𝕜 X E F G : Type*} [NontriviallyNormedField 𝕜]
    [PseudoMetricSpace X] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    {α : ℝ≥0} (B : E →L[𝕜] F →L[𝕜] G) {f : X → E} {g : X → F} {Mf Mg : ℝ}
    (hf : MemLittleHolder α f) (hg : MemLittleHolder α g)
    (hfb : ∀ x, ‖f x‖ ≤ Mf) (hgb : ∀ x, ‖g x‖ ≤ Mg) :
    MemLittleHolder α (fun x ↦ B (f x) (g x)) := by
  rw [memLittleHolder_iff] at hf hg ⊢
  intro ε hε
  set Mf' := max Mf 0
  set Mg' := max Mg 0
  set C := ‖B‖ * (Mf' + Mg') + 1
  have hMf' : 0 ≤ Mf' := le_max_right _ _
  have hMg' : 0 ≤ Mg' := le_max_right _ _
  have hC : 0 < C := by positivity
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf (ε / C) (div_pos hε hC)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg (ε / C) (div_pos hε hC)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x y hxy ↦ ?_⟩
  have hsplit : B (f x) (g x) - B (f y) (g y) =
      B (f x) (g x - g y) + B (f x - f y) (g y) := by
    rw [map_sub, map_sub, FunLike.coe_sub, Pi.sub_apply]
    abel
  have hfx : ‖f x‖ ≤ Mf' := (hfb x).trans (le_max_left _ _)
  have hgy : ‖g y‖ ≤ Mg' := (hgb y).trans (le_max_left _ _)
  have hdf : ‖f x - f y‖ ≤ ε / C * dist x y ^ (α : ℝ) := by
    rw [← dist_eq_norm]
    exact h₁ x y (hxy.trans_le (min_le_left _ _))
  have hdg : ‖g x - g y‖ ≤ ε / C * dist x y ^ (α : ℝ) := by
    rw [← dist_eq_norm]
    exact h₂ x y (hxy.trans_le (min_le_right _ _))
  have hratio : ‖B‖ * (Mf' + Mg') / C ≤ 1 := (div_le_one hC).mpr (by simp [C])
  rw [dist_eq_norm, hsplit]
  calc
    ‖B (f x) (g x - g y) + B (f x - f y) (g y)‖ ≤
        ‖B (f x) (g x - g y)‖ + ‖B (f x - f y) (g y)‖ := norm_add_le _ _
    _ ≤ ‖B‖ * ‖f x‖ * ‖g x - g y‖ + ‖B‖ * ‖f x - f y‖ * ‖g y‖ :=
      add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)
    _ ≤ ‖B‖ * Mf' * (ε / C * dist x y ^ (α : ℝ)) +
        ‖B‖ * (ε / C * dist x y ^ (α : ℝ)) * Mg' := by gcongr
    _ = (‖B‖ * (Mf' + Mg') / C) * (ε * dist x y ^ (α : ℝ)) := by ring
    _ ≤ ε * dist x y ^ (α : ℝ) := mul_le_of_le_one_left (by positivity) hratio

end Bilinear

/-! ### Functoriality, bilinear closure, subalgebra structure, and inverse permanence -/

namespace HolderSpace

section FunctorialAndBilinear

/-- On a real normed space `E`, an element `f : HolderSpace α E Y` with `1 ≤ α` lies in
`littleHolder α E Y` if and only if `f` is constant. -/
theorem mem_littleHolder_iff_forall_eq_of_one_le {α : ℝ≥0} {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : HolderSpace α E Y} (hα : 1 ≤ α) :
    f ∈ littleHolder α E Y ↔ ∀ x y : E, f x = f y := by
  rw [mem_littleHolder_iff, memLittleHolder_iff_forall_eq_of_one_le hα]

/-- Precomposition `compLipschitzL φ hφ` maps `littleHolder α X Y` into `littleHolder α X' Y`. -/
theorem compLipschitzL_mem_littleHolder {α K : ℝ≥0} {X X' Y : Type*} [MetricSpace X]
    [MetricSpace X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {φ : X' → X}
    (hφ : LipschitzWith K φ) {f : HolderSpace α X Y} (hf : f ∈ littleHolder α X Y) :
    compLipschitzL φ hφ f ∈ littleHolder α X' Y := by
  rw [mem_littleHolder_iff] at hf ⊢
  have heq : (compLipschitzL φ hφ f : X' → Y) = (f : X → Y) ∘ φ :=
    funext (compLipschitzL_apply hφ f)
  rw [heq]
  exact hf.comp_lipschitzWith hφ

/-- Postcomposition `compLeftL T` with a continuous linear map `T : Y →L[ℝ] Y'` maps
`littleHolder α X Y` into `littleHolder α X Y'`. -/
theorem compLeftL_mem_littleHolder {α : ℝ≥0} {X Y Y' : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    (T : Y →L[ℝ] Y') {f : HolderSpace α X Y} (hf : f ∈ littleHolder α X Y) :
    compLeftL T f ∈ littleHolder α X Y' := by
  rw [mem_littleHolder_iff] at hf ⊢
  have heq : (compLeftL T f : X → Y') = T ∘ (f : X → Y) :=
    funext (compLeftL_apply T f)
  rw [heq]
  exact T.lipschitzWith.comp_memLittleHolder hf

/-- Pointwise application `B.compHolder₂` of a continuous bilinear map preserves membership in
`littleHolder`. -/
theorem compHolder₂_mem_littleHolder {α : ℝ≥0} {X E F G : Type*} [MetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G)
    {f : HolderSpace α X E} {g : HolderSpace α X F}
    (hf : f ∈ littleHolder α X E) (hg : g ∈ littleHolder α X F) :
    B.compHolder₂ f g ∈ littleHolder α X G := by
  rw [mem_littleHolder_iff] at hf hg ⊢
  have heq : (B.compHolder₂ f g : X → G) = fun x ↦ B (f x) (g x) :=
    funext (B.compHolder₂_apply f g)
  rw [heq]
  exact hf.comp₂ B hg f.norm_apply_le g.norm_apply_le

end FunctorialAndBilinear

section SubalgebraAndInverse

variable (α : ℝ≥0) (X A : Type*) [MetricSpace X] [NormedRing A] [NormedAlgebra ℝ A]

/-- The little Hölder functions `h^{0,α}(X, A)` form a unital `ℝ`-subalgebra of
`HolderSpace α X A`. -/
def littleHolderSubalgebra : Subalgebra ℝ (HolderSpace α X A) where
  carrier := (littleHolder α X A : Set (HolderSpace α X A))
  mul_mem' {f g} hf hg := by
    rw [SetLike.mem_coe] at hf hg ⊢
    have hmul : f * g = (ContinuousLinearMap.mul ℝ A).compHolder₂ f g :=
      ext fun x ↦ by rw [mul_apply, ContinuousLinearMap.compHolder₂_apply,
        ContinuousLinearMap.mul_apply']
    rw [hmul]
    exact compHolder₂_mem_littleHolder (ContinuousLinearMap.mul ℝ A) hf hg
  one_mem' := by
    rw [SetLike.mem_coe, mem_littleHolder_iff]
    have hone : ((1 : HolderSpace α X A) : X → A) = fun _ ↦ 1 := funext one_apply
    rw [hone]
    exact memLittleHolder_const 1
  add_mem' {f g} hf hg := (littleHolder α X A).add_mem hf hg
  zero_mem' := (littleHolder α X A).zero_mem
  algebraMap_mem' r := by
    rw [SetLike.mem_coe, mem_littleHolder_iff]
    have halg : (algebraMap ℝ (HolderSpace α X A) r : X → A) = fun _ ↦ algebraMap ℝ A r :=
      funext (algebraMap_apply r)
    rw [halg]
    exact memLittleHolder_const _

variable {α X A}

@[simp]
theorem coe_littleHolderSubalgebra :
    (littleHolderSubalgebra α X A : Set (HolderSpace α X A)) =
      (littleHolder α X A : Set (HolderSpace α X A)) := (rfl)

@[simp, grind =]
theorem mem_littleHolderSubalgebra_iff {f : HolderSpace α X A} :
    f ∈ littleHolderSubalgebra α X A ↔ MemLittleHolder α f := by
  rw [← SetLike.mem_coe, coe_littleHolderSubalgebra, SetLike.mem_coe, mem_littleHolder_iff]

@[simp]
theorem toSubmodule_littleHolderSubalgebra :
    Subalgebra.toSubmodule (littleHolderSubalgebra α X A) = littleHolder α X A := by
  ext f
  simp

/-- The little Hölder subalgebra `littleHolderSubalgebra α X A` is closed in
`HolderSpace α X A`. -/
theorem isClosed_littleHolderSubalgebra :
    IsClosed (littleHolderSubalgebra α X A : Set (HolderSpace α X A)) :=
  isClosed_littleHolder

/-- When `A` is complete, the closed subalgebra `littleHolderSubalgebra α X A` is a Banach
algebra. -/
instance instCompleteSpaceLittleHolderSubalgebra [CompleteSpace A] :
    CompleteSpace (littleHolderSubalgebra α X A) :=
  isClosed_littleHolderSubalgebra.completeSpace_coe

/-- **Inverse permanence in `littleHolder`.** If a unit `u : (HolderSpace α X A)ˣ` belongs to
`littleHolder α X A`, then its inverse `↑u⁻¹` also belongs to `littleHolder α X A`. -/
theorem inv_mem_littleHolder (u : (HolderSpace α X A)ˣ)
    (hu : (u : HolderSpace α X A) ∈ littleHolder α X A) :
    (↑u⁻¹ : HolderSpace α X A) ∈ littleHolder α X A := by
  set f : HolderSpace α X A := (u : HolderSpace α X A)
  set g : HolderSpace α X A := ↑u⁻¹
  have hfg : ∀ x, f x * g x = 1 := fun x ↦ by
    have h1 : (f * g) x = (1 : HolderSpace α X A) x := congrArg (fun h ↦ h x) u.val_inv
    simpa only [mul_apply, one_apply] using h1
  have hgf : ∀ x, g x * f x = 1 := fun x ↦ by
    have h1 : (g * f) x = (1 : HolderSpace α X A) x := congrArg (fun h ↦ h x) u.inv_val
    simpa only [mul_apply, one_apply] using h1
  have hdiff : ∀ x y, g x - g y = g x * (f y - f x) * g y := fun x y ↦ by
    rw [mul_sub, sub_mul, mul_assoc, hfg y, mul_one, hgf x, one_mul]
  rw [mem_littleHolder_iff, memLittleHolder_iff] at hu ⊢
  intro ε hε
  set M := ‖g‖
  have hM0 : 0 ≤ M := norm_nonneg g
  set C := M ^ 2 + 1
  have hC : 0 < C := by positivity
  obtain ⟨δ, hδ, h⟩ := hu (ε / C) (div_pos hε hC)
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  have hsub : ‖f y - f x‖ ≤ ε / C * dist x y ^ (α : ℝ) := by
    rw [← dist_eq_norm, dist_comm]
    exact h x y hxy
  have hratio : M ^ 2 / C ≤ 1 := (div_le_one hC).mpr (by simp [C])
  rw [dist_eq_norm, hdiff x y]
  calc
    ‖g x * (f y - f x) * g y‖ ≤ ‖g x * (f y - f x)‖ * ‖g y‖ := norm_mul_le _ _
    _ ≤ ‖g x‖ * ‖f y - f x‖ * ‖g y‖ := by
      gcongr
      exact norm_mul_le _ _
    _ ≤ M * (ε / C * dist x y ^ (α : ℝ)) * M := by
      gcongr
      · exact g.norm_apply_le x
      · exact g.norm_apply_le y
    _ = (M ^ 2 / C) * (ε * dist x y ^ (α : ℝ)) := by ring
    _ ≤ ε * dist x y ^ (α : ℝ) := mul_le_of_le_one_left (by positivity) hratio

/-- A unit `u : (HolderSpace α X A)ˣ` satisfies `MemLittleHolder α` on its inverse if and only if
it satisfies `MemLittleHolder α` itself. -/
@[simp, grind =]
theorem memLittleHolder_val_inv_iff (u : (HolderSpace α X A)ˣ) :
    MemLittleHolder α (↑u⁻¹ : HolderSpace α X A) ↔ MemLittleHolder α (u : HolderSpace α X A) := by
  simp only [← mem_littleHolder_iff]
  exact ⟨fun h ↦ by simpa using inv_mem_littleHolder u⁻¹ h, inv_mem_littleHolder u⟩

/-- The inverse of a unit `u : (HolderSpace α X A)ˣ` belongs to `littleHolder α X A` if and only if
`u` belongs to `littleHolder α X A`. -/
theorem mem_littleHolder_inv_iff (u : (HolderSpace α X A)ˣ) :
    (↑u⁻¹ : HolderSpace α X A) ∈ littleHolder α X A ↔
      (u : HolderSpace α X A) ∈ littleHolder α X A := by
  simp

/-- `littleHolder α X A` is closed under `Ring.inverse` in `HolderSpace α X A`. -/
theorem ringInverse_mem_littleHolder {f : HolderSpace α X A} (hf : f ∈ littleHolder α X A) :
    Ring.inverse f ∈ littleHolder α X A := by
  by_cases hunit : IsUnit f
  · obtain ⟨u, rfl⟩ := hunit
    rw [Ring.inverse_unit]
    exact inv_mem_littleHolder u hf
  · rw [Ring.inverse_non_unit f hunit]
    exact (littleHolder α X A).zero_mem

/-- The inclusion of `littleHolderSubalgebra α X A` into `HolderSpace α X A` reflects units
(that is, `littleHolderSubalgebra α X A` is an inverse-closed subalgebra). -/
instance isLocalHom_val_littleHolderSubalgebra :
    IsLocalHom (littleHolderSubalgebra α X A).val where
  map_nonunit a ha := by
    obtain ⟨u, hu⟩ := ha
    have ha_val : (a : HolderSpace α X A) = u := hu.symm
    have hinv_mem : (↑u⁻¹ : HolderSpace α X A) ∈ littleHolderSubalgebra α X A := by
      rw [mem_littleHolderSubalgebra_iff, ← mem_littleHolder_iff]
      refine inv_mem_littleHolder u ?_
      rw [← ha_val, mem_littleHolder_iff, ← mem_littleHolderSubalgebra_iff]
      exact a.2
    refine ⟨⟨a, ⟨↑u⁻¹, hinv_mem⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      change (a : HolderSpace α X A) * ↑u⁻¹ = 1
      rw [ha_val]
      exact u.val_inv
    · apply Subtype.ext
      change (↑u⁻¹ : HolderSpace α X A) * a = 1
      rw [ha_val]
      exact u.inv_val

end SubalgebraAndInverse

/-! ### Explicit separation witness: `Real.sin` in `HolderSpace` vs `littleHolder` -/

section Examples

private lemma holderWith_sin {α : ℝ≥0} (hα : α ≤ 1) :
    HolderWith 3 α Real.sin := by
  rw [← holderOnWith_univ]
  have h := (Real.lipschitzWith_sin.lipschitzOnWith (s := univ)).holderOnWith_of_norm_le
    (M := 1) (fun x _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one x) hα
  norm_num at h
  exact h

/-- `Real.sin` viewed as an element of `HolderSpace α ℝ ℝ` for any `α ≤ 1`. -/
def sinHolder (α : ℝ≥0) (hα : α ≤ 1) : HolderSpace α ℝ ℝ :=
  ofBoundedContinuousFunction
    (.ofNormedAddCommGroup Real.sin Real.continuous_sin 1
      (fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one x))
    (by
      have hcoe : ((BoundedContinuousFunction.ofNormedAddCommGroup Real.sin Real.continuous_sin 1
          (fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one x)) : ℝ → ℝ) =
          Real.sin := by
        ext x
        simp
      rw [hcoe]
      exact (holderWith_sin hα).memHolder)

@[simp, grind =]
theorem sinHolder_apply (α : ℝ≥0) (hα : α ≤ 1) (x : ℝ) :
    sinHolder α hα x = Real.sin x := by
  rw [sinHolder, ofBoundedContinuousFunction_apply]
  simp

theorem sinHolder_def (α : ℝ≥0) (hα : α ≤ 1) :
    (sinHolder α hα : ℝ → ℝ) = Real.sin :=
  funext (sinHolder_apply α hα)

/-- `sinHolder α hα` is smooth (`C^∞`). -/
theorem contDiff_sinHolder {α : ℝ≥0} (hα : α ≤ 1) :
    ContDiff ℝ ∞ (sinHolder α hα : ℝ → ℝ) := by
  rw [sinHolder_def]
  exact Real.contDiff_sin

/-- `sinHolder α hα` is globally `1`-Lipschitz. -/
theorem lipschitzWith_sinHolder {α : ℝ≥0} (hα : α ≤ 1) :
    LipschitzWith 1 (sinHolder α hα : ℝ → ℝ) := by
  rw [sinHolder_def]
  exact Real.lipschitzWith_sin

/-- `sinHolder α hα` is non-constant (`sin 0 = 0 ≠ 1 = sin (π / 2)`). -/
theorem sinHolder_zero_ne_pi_div_two {α : ℝ≥0} (hα : α ≤ 1) :
    sinHolder α hα 0 ≠ sinHolder α hα (Real.pi / 2) := by
  rw [sinHolder_apply, sinHolder_apply, Real.sin_zero, Real.sin_pi_div_two]
  exact zero_ne_one

/-- Although `sinHolder 1 le_rfl` is smooth and `1`-Lipschitz, it does not belong to
`littleHolder 1 ℝ ℝ`, witnessing sharpness of `α < 1` in `littleHolder_eq_closure` and non-vacuity
of constant rigidity at `1 ≤ α`. -/
theorem sinHolder_one_notMem_littleHolder :
    sinHolder 1 le_rfl ∉ littleHolder 1 ℝ ℝ := by
  rw [mem_littleHolder_iff_forall_eq_of_one_le le_rfl]
  intro hconst
  exact sinHolder_zero_ne_pi_div_two le_rfl (hconst 0 (Real.pi / 2))

/-- For every `α < 1`, `sinHolder α hα.le` belongs to `littleHolder α ℝ ℝ`. -/
theorem sinHolder_mem_littleHolder_of_lt_one {α : ℝ≥0} (hα : α < 1) :
    sinHolder α hα.le ∈ littleHolder α ℝ ℝ := by
  rw [mem_littleHolder_iff, sinHolder_def]
  exact Real.lipschitzWith_sin.memLittleHolder hα

/-- `sinHolder (1 / 2) _` is a non-constant smooth element of `littleHolder (1 / 2) ℝ ℝ`. -/
theorem sinHolder_one_half_mem_littleHolder :
    sinHolder (1 / 2) (by norm_num) ∈ littleHolder (1 / 2) ℝ ℝ :=
  sinHolder_mem_littleHolder_of_lt_one (by norm_num)

end Examples

end HolderSpace

end TauCeti
