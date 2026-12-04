module

public import PaperLib.NumberTheory.FlatExponentialSum.ChirpColumns
public import PaperLib.NumberTheory.FlatExponentialSum.DilationMeasureEnergy
public import PaperLib.Combinatorics.Additive.RestrictedSumsetBSG
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# High-Moment Quadratic-Phase Dispersion under Reciprocal Dissociativity

This module establishes trilinear dispersion estimates over $\mathbb{Z}/p\mathbb{Z}$ for quadratic
phase sums
$$T_{a_1}(A_2, B) = \sum_{b_1 \in B} \sum_{a_2 \in A_2} \sum_{b_2 \in \Omega_2(a_2)}
  \psi(a_1, a_2) \, e_p\!\left(\frac{(b_1 - b_2)^2}{4(a_1 - a_2)}\right),$$
where $A$ is reciprocally $m$-dissociative, $A_2 \subseteq A$ has size $|A_2| \ge p^{\gamma/2}$,
$|\Omega_2(a_2)| \le M_2$ with $|A_2| M_2 \le 2\sqrt{p}$, and $B \subseteq \mathbb{Z}/p\mathbb{Z}$
satisfies $p^{1/2 - 6\alpha} \le |B| \le \sqrt{p}$ and small difference-set doubling
$|B - B| \le p^{28\alpha} |B|$.

## Main declarations

- `FlatExponentialSum.paramSlice`: vertical slice $\Omega(a) = \{b : (a, b) \in \Omega\}$.
- `FlatExponentialSum.dispersionExp`: polynomial saving exponent
  $\varepsilon_2 = \frac{c_0 \gamma}{20} - \frac{42 \alpha}{m}$ with $c_0 = \frac{1}{6}$.
- `FlatExponentialSum.weightedQuadPhaseTrilinearSum`,
  `FlatExponentialSum.quadPhaseTrilinearSum`: bounded-weight and Legendre-weighted trilinear
  quadratic-phase sums.
- `FlatExponentialSum.exists_weightedQuadPhaseTrilinearSum_bound`,
  `FlatExponentialSum.exists_quadPhaseTrilinearSum_bound`: high-moment trilinear dispersion bounds
  $|T_{a_1}(A_2, B)| \le |B| p^{1/2 - \varepsilon_2}$.
-/

@[expose] public section

open scoped Pointwise

namespace FlatExponentialSum

section Definitions

/-- Vertical slice `{b ∈ ZMod p : (a, b) ∈ Ω}` of a parameter set `Ω ⊆ ZMod p × ZMod p`. -/
def paramSlice {p : ℕ} (Ω : Finset (ZMod p × ZMod p)) (a : ZMod p) : Finset (ZMod p) :=
  (Ω.filter fun q ↦ q.1 = a).image Prod.snd

/-- Definitional expansion of `paramSlice`. -/
lemma paramSlice_def {p : ℕ} (Ω : Finset (ZMod p × ZMod p)) (a : ZMod p) :
    paramSlice Ω a = (Ω.filter fun q ↦ q.1 = a).image Prod.snd :=
  rfl

/-- Membership in `paramSlice Ω a` holds if and only if `(a, b) ∈ Ω`. -/
@[simp] theorem mem_paramSlice {p : ℕ} {Ω : Finset (ZMod p × ZMod p)} {a b : ZMod p} :
    b ∈ paramSlice Ω a ↔ (a, b) ∈ Ω := by
  rw [paramSlice]
  simp only [Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a', b', ⟨hmem, rfl⟩, rfl⟩
    exact hmem
  · exact fun h ↦ ⟨a, b, ⟨h, rfl⟩, rfl⟩

/-- The vertical slice of the empty parameter set is empty. -/
@[simp] theorem paramSlice_empty {p : ℕ} (a : ZMod p) :
    paramSlice (∅ : Finset (ZMod p × ZMod p)) a = ∅ := by
  simp [paramSlice]

/-- Dispersion saving exponent `ε₂ = (c₀ * γ) / 20 - 42 * α / m` with `c₀ = bourgainExp`. -/
noncomputable def dispersionExp (α γ : ℝ) (m : ℕ) : ℝ :=
  bourgainExp * γ / 20 - 42 * α / (m : ℝ)

/-- Definitional expansion of `dispersionExp`. -/
lemma dispersionExp_def (α γ : ℝ) (m : ℕ) :
    dispersionExp α γ m = bourgainExp * γ / 20 - 42 * α / (m : ℝ) :=
  rfl

/-- Trilinear quadratic-phase sum weighted by `ψ : ZMod p → ZMod p → ℂ` (vanishing on the diagonal
`a₁ = a₂`):
`∑_{b₁ ∈ B} ∑_{a₂ ∈ A₂} ∑_{b₂ ∈ Ω₂(a₂)} ψ(a₁, a₂) e_p((b₁ - b₂)^2 / (4(a₁ - a₂)))`. -/
noncomputable def weightedQuadPhaseTrilinearSum {p : ℕ} [NeZero p]
    (ψ : ZMod p → ZMod p → ℂ) (Ω₂ : Finset (ZMod p × ZMod p))
    (a₁ : ZMod p) (A₂ B : Finset (ZMod p)) : ℂ :=
  ∑ b₁ ∈ B, ∑ a₂ ∈ A₂, ∑ b₂ ∈ paramSlice Ω₂ a₂,
    (if a₁ = a₂ then 0 else ψ a₁ a₂) *
      ZMod.stdAddChar ((b₁ - b₂) ^ 2 * (4 * (a₁ - a₂))⁻¹)

/-- Definitional expansion of `weightedQuadPhaseTrilinearSum`. -/
lemma weightedQuadPhaseTrilinearSum_def {p : ℕ} [NeZero p]
    (ψ : ZMod p → ZMod p → ℂ) (Ω₂ : Finset (ZMod p × ZMod p))
    (a₁ : ZMod p) (A₂ B : Finset (ZMod p)) :
    weightedQuadPhaseTrilinearSum ψ Ω₂ a₁ A₂ B =
      ∑ b₁ ∈ B, ∑ a₂ ∈ A₂, ∑ b₂ ∈ paramSlice Ω₂ a₂,
        (if a₁ = a₂ then 0 else ψ a₁ a₂) *
          ZMod.stdAddChar ((b₁ - b₂) ^ 2 * (4 * (a₁ - a₂))⁻¹) :=
  rfl

/-- Over an empty set `B`, `weightedQuadPhaseTrilinearSum` vanishes. -/
@[simp] theorem weightedQuadPhaseTrilinearSum_empty_right {p : ℕ} [NeZero p]
    (ψ : ZMod p → ZMod p → ℂ) (Ω₂ : Finset (ZMod p × ZMod p))
    (a₁ : ZMod p) (A₂ : Finset (ZMod p)) :
    weightedQuadPhaseTrilinearSum ψ Ω₂ a₁ A₂ ∅ = 0 := by
  simp [weightedQuadPhaseTrilinearSum]

/-- Legendre-weighted trilinear quadratic-phase sum
`T_{a₁}(A₂, B) = ∑_{b₁ ∈ B} ∑_{a₂ ∈ A₂} ∑_{b₂ ∈ Ω₂(a₂)}
  (a₁ - a₂ | p) e_p((b₁ - b₂)^2 / (4(a₁ - a₂)))`. -/
noncomputable def quadPhaseTrilinearSum {p : ℕ} [Fact p.Prime]
    (Ω₂ : Finset (ZMod p × ZMod p)) (a₁ : ZMod p) (A₂ B : Finset (ZMod p)) : ℂ :=
  ∑ b₁ ∈ B, ∑ a₂ ∈ A₂, ∑ b₂ ∈ paramSlice Ω₂ a₂,
    (quadraticChar (ZMod p) (a₁ - a₂) : ℂ) *
      ZMod.stdAddChar ((b₁ - b₂) ^ 2 * (4 * (a₁ - a₂))⁻¹)

/-- Definitional expansion of `quadPhaseTrilinearSum`. -/
lemma quadPhaseTrilinearSum_def {p : ℕ} [Fact p.Prime]
    (Ω₂ : Finset (ZMod p × ZMod p)) (a₁ : ZMod p) (A₂ B : Finset (ZMod p)) :
    quadPhaseTrilinearSum Ω₂ a₁ A₂ B =
      ∑ b₁ ∈ B, ∑ a₂ ∈ A₂, ∑ b₂ ∈ paramSlice Ω₂ a₂,
        (quadraticChar (ZMod p) (a₁ - a₂) : ℂ) *
          ZMod.stdAddChar ((b₁ - b₂) ^ 2 * (4 * (a₁ - a₂))⁻¹) :=
  rfl

/-- Over an empty set `B`, `quadPhaseTrilinearSum` vanishes. -/
@[simp] theorem quadPhaseTrilinearSum_empty_right {p : ℕ} [Fact p.Prime]
    (Ω₂ : Finset (ZMod p × ZMod p)) (a₁ : ZMod p) (A₂ : Finset (ZMod p)) :
    quadPhaseTrilinearSum Ω₂ a₁ A₂ ∅ = 0 := by
  simp [quadPhaseTrilinearSum]

/-- `quadPhaseTrilinearSum` is the specialization of `weightedQuadPhaseTrilinearSum` to the
Legendre character `ψ(x, y) = (x - y | p)`. -/
theorem quadPhaseTrilinearSum_eq_weighted {p : ℕ} [Fact p.Prime]
    (Ω₂ : Finset (ZMod p × ZMod p)) (a₁ : ZMod p) (A₂ B : Finset (ZMod p)) :
    quadPhaseTrilinearSum Ω₂ a₁ A₂ B =
      weightedQuadPhaseTrilinearSum
        (fun x y ↦ (quadraticChar (ZMod p) (x - y) : ℂ)) Ω₂ a₁ A₂ B := by
  rw [quadPhaseTrilinearSum, weightedQuadPhaseTrilinearSum]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
  refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
  split_ifs with h
  · subst h; simp
  · rfl

end Definitions

section NormAndDilateHelpers

private lemma pow_sum_le_card_pow_mul {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i) {m : ℕ} (hm : 1 ≤ m) :
    (∑ i ∈ s, z i) ^ m ≤ (s.card : ℝ) ^ (m - 1) * ∑ i ∈ s, z i ^ m := by
  by_cases hs : s.Nonempty
  · have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    let w : ι → ℝ := fun _ ↦ (s.card : ℝ)⁻¹
    have hw : ∀ i ∈ s, 0 ≤ w i := fun _ _ ↦ by positivity
    have hw1 : ∑ i ∈ s, w i = 1 := by
      simp [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc_pos.ne']
    have hj := Real.pow_arith_mean_le_arith_mean_pow s w z hw hw1 hz m
    dsimp only [w] at hj
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow, inv_pow] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (pow_nonneg hc_pos.le m)
    have hleft : (s.card : ℝ) ^ m * ((s.card : ℝ) ^ m)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero m hc_pos.ne')
    have hright : (s.card : ℝ) ^ m * (s.card : ℝ)⁻¹ = (s.card : ℝ) ^ (m - 1) := by
      cases m with
      | zero => omega
      | succ k => simp [pow_succ, mul_assoc, mul_inv_cancel₀ hc_pos.ne']
    calc (∑ i ∈ s, z i) ^ m
        = ((s.card : ℝ) ^ m * ((s.card : ℝ) ^ m)⁻¹) * (∑ i ∈ s, z i) ^ m := by rw [hleft, one_mul]
      _ = (s.card : ℝ) ^ m * (((s.card : ℝ) ^ m)⁻¹ * (∑ i ∈ s, z i) ^ m) := by ring
      _ ≤ (s.card : ℝ) ^ m * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, z i ^ m) := hmul
      _ = ((s.card : ℝ) ^ m * (s.card : ℝ)⁻¹) * ∑ i ∈ s, z i ^ m := by ring
      _ = (s.card : ℝ) ^ (m - 1) * ∑ i ∈ s, z i ^ m := by rw [hright]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [Nat.ne_of_gt hm]


private lemma zmodL2Norm_add_le {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) :
    zmodL2Norm (fun x ↦ f x + g x) ≤ zmodL2Norm f + zmodL2Norm g := by
  have hcs : (∑ x : ZMod p, f x * g x) ≤ zmodL2Norm f * zmodL2Norm g := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p)) f g
    have hrhs : (zmodL2Norm f * zmodL2Norm g) ^ 2 =
        (∑ x : ZMod p, f x ^ 2) * ∑ x : ZMod p, g x ^ 2 := by
      rw [mul_pow, zmodL2Norm_def, zmodL2Norm_def,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [← hrhs] at h1
    exact le_of_sq_le_sq h1 (mul_nonneg (zmodL2Norm_nonneg f) (zmodL2Norm_nonneg g))
  have hsq : (∑ x : ZMod p, (f x + g x) ^ 2) ≤ (zmodL2Norm f + zmodL2Norm g) ^ 2 := by
    have hexp : (∑ x : ZMod p, (f x + g x) ^ 2) =
        (∑ x : ZMod p, f x ^ 2) + 2 * (∑ x : ZMod p, f x * g x) + ∑ x : ZMod p, g x ^ 2 := by
      have hpt : ∀ x : ZMod p, (f x + g x) ^ 2 = f x ^ 2 + 2 * (f x * g x) + g x ^ 2 :=
        fun _ ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hf2 : zmodL2Norm f ^ 2 = ∑ x : ZMod p, f x ^ 2 := by
      rw [zmodL2Norm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hg2 : zmodL2Norm g ^ 2 = ∑ x : ZMod p, g x ^ 2 := by
      rw [zmodL2Norm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    nlinarith
  rw [zmodL2Norm_def]
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (add_nonneg (zmodL2Norm_nonneg f) (zmodL2Norm_nonneg g)))

private lemma zmodL2Norm_sum_le {p : ℕ} [NeZero p] {ι : Type*} (s : Finset ι)
    (F : ι → ZMod p → ℝ) :
    zmodL2Norm (fun x ↦ ∑ i ∈ s, F i x) ≤ ∑ i ∈ s, zmodL2Norm (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zmodL2Norm_def]
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact (zmodL2Norm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma mem_zmodDilateSet_unit {p : ℕ} [Fact p.Prime] {ξ : ZMod p} (hξ : ξ ≠ 0)
    (D : Finset (ZMod p)) (x : ZMod p) :
    x ∈ zmodDilateSet ξ D ↔ ξ⁻¹ * x ∈ D := by
  rw [zmodDilateSet_def, Finset.mem_image]
  exact ⟨fun ⟨d, hd, h⟩ ↦ by subst h; rwa [inv_mul_cancel_left₀ hξ],
    fun h ↦ ⟨ξ⁻¹ * x, h, mul_inv_cancel_left₀ hξ x⟩⟩

private lemma zmodL2Norm_conv_dilate_eq {p : ℕ} [Fact p.Prime] {ξ₁ : ZMod p} (hξ₁ : ξ₁ ≠ 0)
    (ξ₂ : ZMod p) (D : Finset (ZMod p)) :
    zmodL2Norm (zmodConv (zmodIndicator (zmodDilateSet ξ₁ D))
        (zmodIndicator (zmodDilateSet ξ₂ D))) =
      zmodL2Norm (zmodConv (zmodIndicator D)
        (zmodIndicator (zmodDilateSet (ξ₂ * ξ₁⁻¹) D))) := by
  have hbij : Function.Bijective (fun u : ZMod p ↦ ξ₁⁻¹ * u) :=
    ⟨fun a b h ↦ by simpa [mul_inv_cancel_left₀ hξ₁] using congrArg (ξ₁ * ·) h,
     fun y ↦ ⟨ξ₁ * y, inv_mul_cancel_left₀ hξ₁ y⟩⟩
  have hconv : ∀ w : ZMod p,
      zmodConv (zmodIndicator (zmodDilateSet ξ₁ D)) (zmodIndicator (zmodDilateSet ξ₂ D)) w =
        zmodConv (zmodIndicator D) (zmodIndicator (zmodDilateSet (ξ₂ * ξ₁⁻¹) D)) (ξ₁⁻¹ * w) := by
    intro w
    rw [zmodConv_def, zmodConv_def]
    refine Fintype.sum_bijective (fun z ↦ ξ₁⁻¹ * z) hbij _ _ fun z ↦ ?_
    congr 1
    · simp only [zmodIndicator_def, mem_zmodDilateSet_unit hξ₁]
    · simp only [zmodIndicator_def]
      congr 1
      apply propext
      by_cases hξ₂ : ξ₂ = 0
      · subst hξ₂
        simp only [zero_mul, zmodDilateSet_def]
        by_cases hD : D.Nonempty
        · obtain ⟨d₀, hd₀⟩ := hD
          have himg : (D.image fun _ : ZMod p ↦ (0 : ZMod p)) = {0} := by
            ext u
            simp only [Finset.mem_image, Finset.mem_singleton]
            exact ⟨fun ⟨_, _, hu⟩ ↦ hu.symm, fun hu ↦ ⟨d₀, hd₀, hu.symm⟩⟩
          rw [himg, Finset.mem_singleton, Finset.mem_singleton, ← mul_sub]
          exact ⟨fun h ↦ by rw [h, mul_zero],
            fun h ↦ (mul_eq_zero.mp h).resolve_left (inv_ne_zero hξ₁)⟩
        · rw [Finset.not_nonempty_iff_eq_empty.mp hD]; simp
      · have hquot : ξ₂ * ξ₁⁻¹ ≠ 0 := mul_ne_zero hξ₂ (inv_ne_zero hξ₁)
        rw [mem_zmodDilateSet_unit hξ₂, mem_zmodDilateSet_unit hquot]
        have halg : (ξ₂ * ξ₁⁻¹)⁻¹ * (ξ₁⁻¹ * w - ξ₁⁻¹ * z) = ξ₂⁻¹ * (w - z) := by
          rw [mul_inv_rev, inv_inv, ← mul_sub]
          calc (ξ₁ * ξ₂⁻¹) * (ξ₁⁻¹ * (w - z)) = ξ₂⁻¹ * ((ξ₁ * ξ₁⁻¹) * (w - z)) := by ring
            _ = ξ₂⁻¹ * (w - z) := by rw [mul_inv_cancel₀ hξ₁, one_mul]
        rw [halg]
  rw [zmodL2Norm_def, zmodL2Norm_def]
  congr 1
  simp_rw [hconv]
  exact Fintype.sum_bijective (fun w ↦ ξ₁⁻¹ * w) hbij _ _ fun _ ↦ rfl

end NormAndDilateHelpers

section MomentReduction

private noncomputable def shiftedDiffSum (p : ℕ) [NeZero p]
    (Ω₂ : Finset (ZMod p × ZMod p)) (a₁ : ZMod p) (A₂' : Finset (ZMod p))
    (x y : ZMod p) : ℂ :=
  ∑ a₂ ∈ A₂', (∑ b₂ ∈ paramSlice Ω₂ a₂,
      (ZMod.stdAddChar (-2 * b₂ * y * (4 * (a₁ - a₂))⁻¹) : ℂ)) *
    ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * y * (a₁ - a₂)⁻¹)

private lemma two_ne_zero_of_prime_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
  exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left (Fact.out : p.Prime).ne_one)

private lemma norm_sq_weightedQuadPhase_le {p : ℕ} [Fact p.Prime]
    (ψ : ZMod p → ZMod p → ℂ) (Ω₂ : Finset (ZMod p × ZMod p))
    (a₁ : ZMod p) (A₂ B : Finset (ZMod p)) {M₂ : ℕ}
    (hψ : ∀ a₂ ∈ A₂.erase a₁, ‖ψ a₁ a₂‖ ≤ 1)
    (hslice : ∀ a₂ ∈ A₂, (paramSlice Ω₂ a₂).card ≤ M₂)
    (hbal : (A₂.card : ℝ) * (M₂ : ℝ) ≤ 2 * Real.sqrt (p : ℝ)) :
    ‖weightedQuadPhaseTrilinearSum ψ Ω₂ a₁ A₂ B‖ ^ 2 ≤
      2 * Real.sqrt (p : ℝ) *
        ∑ bb ∈ B ×ˢ B, ‖shiftedDiffSum p Ω₂ a₁ (A₂.erase a₁) (bb.2 + bb.1) (bb.2 - bb.1)‖ := by
  classical
  let A₂' : Finset (ZMod p) := A₂.erase a₁
  let S₂ : Finset (ZMod p × ZMod p) := A₂'.biUnion fun a₂ ↦ {a₂} ×ˢ paramSlice Ω₂ a₂
  have hdisj : (A₂' : Set (ZMod p)).PairwiseDisjoint
      (fun a₂ ↦ ({a₂} : Finset (ZMod p)) ×ˢ paramSlice Ω₂ a₂) := by
    intro x _ y _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
    exact hne (h1.1.symm.trans h2.1)
  have hS₂_card : (S₂.card : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
    have hc : S₂.card ≤ A₂'.card * M₂ := by
      calc S₂.card ≤ ∑ a₂ ∈ A₂', ({a₂} ×ˢ paramSlice Ω₂ a₂).card := Finset.card_biUnion_le
        _ ≤ ∑ _a₂ ∈ A₂', M₂ := Finset.sum_le_sum fun a₂ ha₂ ↦ by
            rw [Finset.card_product, Finset.card_singleton, one_mul]
            exact hslice a₂ (Finset.erase_subset a₁ A₂ ha₂)
        _ = A₂'.card * M₂ := by rw [Finset.sum_const, smul_eq_mul]
    exact ((Nat.cast_le.mpr hc).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset a₁ A₂)))
        (Nat.cast_nonneg _))).trans hbal
  have hT_eq : weightedQuadPhaseTrilinearSum ψ Ω₂ a₁ A₂ B =
      ∑ q ∈ S₂, ψ a₁ q.1 * ∑ b₁ ∈ B, ZMod.stdAddChar ((b₁ - q.2) ^ 2 * (4 * (a₁ - q.1))⁻¹) := by
    rw [weightedQuadPhaseTrilinearSum, Finset.sum_comm, Finset.sum_biUnion hdisj]
    have herase : (∑ a₂ ∈ A₂, ∑ b₁ ∈ B, ∑ b₂ ∈ paramSlice Ω₂ a₂,
          (if a₁ = a₂ then 0 else ψ a₁ a₂) *
            ZMod.stdAddChar ((b₁ - b₂) ^ 2 * (4 * (a₁ - a₂))⁻¹)) =
        ∑ a₂ ∈ A₂', ∑ b₁ ∈ B, ∑ b₂ ∈ paramSlice Ω₂ a₂,
          ψ a₁ a₂ * ZMod.stdAddChar ((b₁ - b₂) ^ 2 * (4 * (a₁ - a₂))⁻¹) := by
      by_cases ha₁ : a₁ ∈ A₂
      · rw [← Finset.sum_erase_add _ _ ha₁]
        have hzero : (∑ b₁ ∈ B, ∑ b₂ ∈ paramSlice Ω₂ a₁,
            (if a₁ = a₁ then 0 else ψ a₁ a₁) *
              ZMod.stdAddChar ((b₁ - b₂) ^ 2 * (4 * (a₁ - a₁))⁻¹)) = 0 := by simp
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun a₂ ha₂ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
        exact Finset.sum_congr rfl fun b₂ _ ↦ by
          rw [ite_eq_right (Ne.symm (Finset.ne_of_mem_erase ha₂))]
      · rw [show A₂' = A₂ from Finset.erase_eq_of_notMem ha₁]
        refine Finset.sum_congr rfl fun a₂ ha₂ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
        refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
        have hne : a₁ ≠ a₂ := fun h ↦ ha₁ (h ▸ ha₂)
        rw [ite_eq_right hne]
    rw [herase]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [Finset.sum_product, Finset.sum_singleton, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b₂ _ ↦ (Finset.mul_sum _ _ _).symm
  have hcs : ‖weightedQuadPhaseTrilinearSum ψ Ω₂ a₁ A₂ B‖ ^ 2 ≤
      (S₂.card : ℝ) * ∑ q ∈ S₂,
        ‖∑ b₁ ∈ B, (ZMod.stdAddChar ((b₁ - q.2) ^ 2 * (4 * (a₁ - q.1))⁻¹) : ℂ)‖ ^ 2 := by
    rw [hT_eq]
    have h1 : ‖∑ q ∈ S₂, ψ a₁ q.1 * ∑ b₁ ∈ B,
          ZMod.stdAddChar ((b₁ - q.2) ^ 2 * (4 * (a₁ - q.1))⁻¹)‖ ≤
        ∑ q ∈ S₂, 1 * ‖∑ b₁ ∈ B, (ZMod.stdAddChar ((b₁ - q.2) ^ 2 * (4 * (a₁ - q.1))⁻¹) : ℂ)‖ := by
      refine (norm_sum_le S₂ _).trans (Finset.sum_le_sum fun q hq ↦ ?_)
      rw [norm_mul]
      rcases Finset.mem_biUnion.mp hq with ⟨a₂, ha₂, hmem⟩
      have hq1 : q.1 = a₂ := Finset.mem_singleton.mp (Finset.mem_product.mp hmem).1
      exact mul_le_mul_of_nonneg_right (hq1 ▸ hψ a₂ ha₂) (norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq S₂ _ _).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))
  have hswap : (∑ q ∈ S₂,
        ‖∑ b₁ ∈ B, (ZMod.stdAddChar ((b₁ - q.2) ^ 2 * (4 * (a₁ - q.1))⁻¹) : ℂ)‖ ^ 2) ≤
      ∑ bb ∈ B ×ˢ B, ‖shiftedDiffSum p Ω₂ a₁ A₂' (bb.2 + bb.1) (bb.2 - bb.1)‖ := by
    have hre : ∀ w : ℂ, ‖w‖ ^ 2 = (w * starRingEnd ℂ w).re := fun w ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp_rw [hre, ← Complex.re_sum]
    refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
    have hid : (∑ q ∈ S₂,
          (∑ b₁ ∈ B, (ZMod.stdAddChar ((b₁ - q.2) ^ 2 * (4 * (a₁ - q.1))⁻¹) : ℂ)) *
            starRingEnd ℂ (∑ b ∈ B, ZMod.stdAddChar ((b - q.2) ^ 2 * (4 * (a₁ - q.1))⁻¹))) =
        ∑ bb ∈ B ×ˢ B, shiftedDiffSum p Ω₂ a₁ A₂' (bb.2 + bb.1) (bb.2 - bb.1) := by
      rw [Finset.sum_biUnion hdisj]
      conv_lhs => simp only [Finset.sum_product, Finset.sum_singleton]
      trans ∑ a₂ ∈ A₂', ∑ bb ∈ B ×ˢ B, ∑ b₂ ∈ paramSlice Ω₂ a₂,
          (ZMod.stdAddChar (-2 * b₂ * (bb.2 - bb.1) * (4 * (a₁ - a₂))⁻¹) : ℂ) *
            ZMod.stdAddChar ((4 : ZMod p)⁻¹ * (bb.2 + bb.1) * (bb.2 - bb.1) * (a₁ - a₂)⁻¹)
      · refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
        rw [Finset.sum_product, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [conj_stdAddChar, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1
        rw [mul_inv_rev]
        ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun bb _ ↦ ?_
        simp only [shiftedDiffSum, Finset.sum_mul]
    rw [hid]
    exact norm_sum_le _ _
  exact hcs.trans (mul_le_mul hS₂_card hswap (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (by positivity))

private lemma cs_trilinear_to_bilinear {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (ψ : ZMod p → ZMod p → ℂ) (Ω₂ : Finset (ZMod p × ZMod p))
    (a₁ : ZMod p) (A₂ B : Finset (ZMod p)) {M₂ m : ℕ} (hm : 1 ≤ m)
    (hψ : ∀ a₂ ∈ A₂.erase a₁, ‖ψ a₁ a₂‖ ≤ 1)
    (hslice : ∀ a₂ ∈ A₂, (paramSlice Ω₂ a₂).card ≤ M₂)
    (hbal : (A₂.card : ℝ) * (M₂ : ℝ) ≤ 2 * Real.sqrt (p : ℝ)) :
    ‖weightedQuadPhaseTrilinearSum ψ Ω₂ a₁ A₂ B‖ ^ (2 * m) ≤
      (2 * Real.sqrt (p : ℝ)) ^ m * (B.card : ℝ) ^ (2 * m - 2) *
        ∑ y ∈ B - B, ∑ x ∈ B + B, ‖shiftedDiffSum p Ω₂ a₁ (A₂.erase a₁) x y‖ ^ m := by
  have hsq := norm_sq_weightedQuadPhase_le ψ Ω₂ a₁ A₂ B hψ hslice hbal
  have hpow := pow_le_pow_left₀ (sq_nonneg _) hsq m
  rw [← pow_mul, mul_pow] at hpow
  have hj := pow_sum_le_card_pow_mul (B ×ˢ B)
    (fun bb ↦ ‖shiftedDiffSum p Ω₂ a₁ (A₂.erase a₁) (bb.2 + bb.1) (bb.2 - bb.1)‖)
    (fun _ _ ↦ norm_nonneg _) hm
  have hcard : ((B ×ˢ B).card : ℝ) ^ (m - 1) = (B.card : ℝ) ^ (2 * m - 2) := by
    rw [Finset.card_product, Nat.cast_mul, ← sq, ← pow_mul]
    congr 1; omega
  rw [hcard] at hj
  let φ : ZMod p × ZMod p → ZMod p × ZMod p := fun bb ↦ (bb.2 + bb.1, bb.2 - bb.1)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨b, b₁⟩ ⟨b', b₁'⟩ h
    simp only [φ, Prod.mk.injEq] at h
    have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_prime_ne_two hp2
    have hb₁ : (2 : ZMod p) * b₁ = (2 : ZMod p) * b₁' := by linear_combination h.1 + h.2
    have hb : (2 : ZMod p) * b = (2 : ZMod p) * b' := by linear_combination h.1 - h.2
    exact Prod.ext (mul_left_cancel₀ h2 hb) (mul_left_cancel₀ h2 hb₁)
  have hφ_sub : (B ×ˢ B).image φ ⊆ (B + B) ×ˢ (B - B) := by
    intro xy hxy
    rcases Finset.mem_image.mp hxy with ⟨⟨b, b₁⟩, hbb, rfl⟩
    rcases Finset.mem_product.mp hbb with ⟨hb, hb₁⟩
    exact Finset.mem_product.mpr ⟨Finset.add_mem_add hb₁ hb, Finset.sub_mem_sub hb₁ hb⟩
  have hchg : (∑ bb ∈ B ×ˢ B,
        ‖shiftedDiffSum p Ω₂ a₁ (A₂.erase a₁) (bb.2 + bb.1) (bb.2 - bb.1)‖ ^ m) ≤
      ∑ y ∈ B - B, ∑ x ∈ B + B, ‖shiftedDiffSum p Ω₂ a₁ (A₂.erase a₁) x y‖ ^ m := by
    have himg : (∑ xy ∈ (B ×ˢ B).image φ,
          ‖shiftedDiffSum p Ω₂ a₁ (A₂.erase a₁) xy.1 xy.2‖ ^ m) =
        ∑ bb ∈ B ×ˢ B,
          ‖shiftedDiffSum p Ω₂ a₁ (A₂.erase a₁) (bb.2 + bb.1) (bb.2 - bb.1)‖ ^ m :=
      Finset.sum_image
        (f := fun xy : ZMod p × ZMod p ↦ ‖shiftedDiffSum p Ω₂ a₁ (A₂.erase a₁) xy.1 xy.2‖ ^ m)
        (fun _ _ _ _ h ↦ hφ_inj h)
    rw [← himg]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun _ _ _ ↦ by positivity).trans_eq
      (by rw [Finset.sum_product, Finset.sum_comm])
  calc ‖weightedQuadPhaseTrilinearSum ψ Ω₂ a₁ A₂ B‖ ^ (2 * m)
      ≤ (2 * Real.sqrt (p : ℝ)) ^ m *
          ((B.card : ℝ) ^ (2 * m - 2) *
            ∑ bb ∈ B ×ˢ B,
              ‖shiftedDiffSum p Ω₂ a₁ (A₂.erase a₁) (bb.2 + bb.1) (bb.2 - bb.1)‖ ^ m) :=
        hpow.trans (mul_le_mul_of_nonneg_left hj (by positivity))
    _ ≤ (2 * Real.sqrt (p : ℝ)) ^ m * (B.card : ℝ) ^ (2 * m - 2) *
          ∑ y ∈ B - B, ∑ x ∈ B + B, ‖shiftedDiffSum p Ω₂ a₁ (A₂.erase a₁) x y‖ ^ m := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hchg (by positivity)

private def mergeHalves {α : Type*} {k : ℕ} (u₁ u₂ : Fin k → α) (j : Fin (2 * k)) : α :=
  if h : j.1 < k then u₁ ⟨j.1, h⟩ else u₂ ⟨j.1 - k, by omega⟩

private lemma prod_fin_le_pow : ∀ {k : ℕ} (f : Fin k → ℝ) (M : ℝ),
    (∀ i, 0 ≤ f i) → 0 ≤ M → (∀ i, f i ≤ M) → (∏ i : Fin k, f i) ≤ M ^ k
  | 0, _, _, _, _, _ => by simp
  | k + 1, f, M, hf0, hM, hf => by
    rw [Fin.prod_univ_succ, pow_succ']
    exact mul_le_mul (hf 0)
      (prod_fin_le_pow (fun i ↦ f i.succ) M (fun i ↦ hf0 i.succ) hM (fun i ↦ hf i.succ))
      (Finset.prod_nonneg fun i _ ↦ hf0 i.succ) hM

private lemma shiftedDiffSum_pow_mul_conj {p : ℕ} [NeZero p]
    (Ω₂ : Finset (ZMod p × ZMod p)) (a₁ : ZMod p) (A₂' : Finset (ZMod p)) (k : ℕ) (x y : ZMod p) :
    let H : ZMod p → ℂ := fun a₂ ↦
      ∑ b₂ ∈ paramSlice Ω₂ a₂, (ZMod.stdAddChar (-2 * b₂ * y * (4 * (a₁ - a₂))⁻¹) : ℂ)
    (shiftedDiffSum p Ω₂ a₁ A₂' x y) ^ k *
        starRingEnd ℂ ((shiftedDiffSum p Ω₂ a₁ A₂' x y) ^ k) =
      ∑ w ∈ (Fintype.piFinset fun _ : Fin (2 * k) ↦ A₂'),
        ((∏ i : Fin k, H (w ⟨i.1, by omega⟩)) *
          (∏ i : Fin k, starRingEnd ℂ (H (w ⟨k + i.1, by omega⟩)))) *
        ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x *
          (y * ((∑ i : Fin k, (a₁ - w ⟨i.1, by omega⟩)⁻¹) -
            ∑ i : Fin k, (a₁ - w ⟨k + i.1, by omega⟩)⁻¹))) := by
  classical
  intro H
  let Pk : Finset (Fin k → ZMod p) := Fintype.piFinset fun _ : Fin k ↦ A₂'
  have hpow1 : (shiftedDiffSum p Ω₂ a₁ A₂' x y) ^ k =
      ∑ u₁ ∈ Pk, (∏ i : Fin k, H (u₁ i)) *
        ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * y * ∑ i : Fin k, (a₁ - u₁ i)⁻¹) := by
    rw [shiftedDiffSum, Finset.sum_pow']
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    have hch : (∏ i : Fin k,
          (ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * y * (a₁ - u₁ i)⁻¹) : ℂ)) =
        ZMod.stdAddChar (∑ i : Fin k, (4 : ZMod p)⁻¹ * x * y * (a₁ - u₁ i)⁻¹) := by
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, AddChar.map_add_eq_mul, ih]
    rw [hch, ← Finset.mul_sum]
  have hpow2 : starRingEnd ℂ ((shiftedDiffSum p Ω₂ a₁ A₂' x y) ^ k) =
      ∑ u₂ ∈ Pk, (∏ i : Fin k, starRingEnd ℂ (H (u₂ i))) *
        ZMod.stdAddChar (-((4 : ZMod p)⁻¹ * x * y * ∑ i : Fin k, (a₁ - u₂ i)⁻¹)) := by
    rw [hpow1, map_sum]
    refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
    rw [map_mul, map_prod, conj_stdAddChar]
  rw [hpow2, hpow1, Finset.sum_mul]
  have hmul_prod : (∑ u₁ ∈ Pk,
        ((∏ i : Fin k, H (u₁ i)) *
          ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * y * ∑ i : Fin k, (a₁ - u₁ i)⁻¹)) *
        ∑ u₂ ∈ Pk,
          (∏ i : Fin k, starRingEnd ℂ (H (u₂ i))) *
            ZMod.stdAddChar (-((4 : ZMod p)⁻¹ * x * y * ∑ i : Fin k, (a₁ - u₂ i)⁻¹))) =
      ∑ uu ∈ Pk ×ˢ Pk,
        ((∏ i : Fin k, H (uu.1 i)) *
          ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * y * ∑ i : Fin k, (a₁ - uu.1 i)⁻¹)) *
        ((∏ i : Fin k, starRingEnd ℂ (H (uu.2 i))) *
          ZMod.stdAddChar (-((4 : ZMod p)⁻¹ * x * y * ∑ i : Fin k, (a₁ - uu.2 i)⁻¹))) := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  rw [hmul_prod]
  refine Finset.sum_bij (fun (uu : (Fin k → ZMod p) × (Fin k → ZMod p)) _ ↦
      mergeHalves uu.1 uu.2)
    (fun ⟨u₁, u₂⟩ huu ↦ ?_)
    (fun ⟨u₁, u₂⟩ _ ⟨v₁, v₂⟩ _ heq ↦ ?_)
    (fun w hw ↦ ⟨(fun i ↦ w ⟨i.1, by omega⟩, fun i ↦ w ⟨k + i.1, by omega⟩), ?_, ?_⟩)
    (fun ⟨u₁, u₂⟩ _ ↦ ?_)
  · rcases Finset.mem_product.mp huu with ⟨hu₁, hu₂⟩
    rw [Fintype.mem_piFinset] at hu₁ hu₂ ⊢
    intro j; dsimp [mergeHalves]; split_ifs with hj
    · exact hu₁ ⟨j.1, hj⟩
    · exact hu₂ ⟨j.1 - k, by omega⟩
  · ext i
    · have h := congrFun heq ⟨i.1, by omega⟩
      simpa [mergeHalves, i.2] using h
    · have h := congrFun heq ⟨k + i.1, by omega⟩
      have hn : ¬ (k + i.1 < k) := by omega
      have hs : k + i.1 - k = i.1 := by omega
      simpa [mergeHalves, hn, hs] using h
  · rw [Fintype.mem_piFinset] at hw
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ hw _,
      Fintype.mem_piFinset.mpr fun i ↦ hw _⟩
  · funext j; dsimp [mergeHalves]; split_ifs with hj
    · rfl
    · congr 1; ext; change k + (j.1 - k) = j.1; omega
  · have h1 : ∀ i : Fin k, mergeHalves u₁ u₂ ⟨i.1, by omega⟩ = u₁ i :=
      fun i ↦ by simp [mergeHalves, i.2]
    have h2 : ∀ i : Fin k, mergeHalves u₁ u₂ ⟨k + i.1, by omega⟩ = u₂ i := fun i ↦ by
      have hn : ¬ (k + i.1 < k) := by omega
      have hs : k + i.1 - k = i.1 := by omega
      simp [mergeHalves, hn, hs]
    simp_rw [h1, h2]
    calc ((∏ i, H (u₁ i)) *
            ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * y * ∑ i, (a₁ - u₁ i)⁻¹)) *
          ((∏ i, starRingEnd ℂ (H (u₂ i))) *
            ZMod.stdAddChar (-((4 : ZMod p)⁻¹ * x * y * ∑ i, (a₁ - u₂ i)⁻¹)))
        = ((∏ i, H (u₁ i)) * ∏ i, starRingEnd ℂ (H (u₂ i))) *
            (ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * y * ∑ i, (a₁ - u₁ i)⁻¹) *
              ZMod.stdAddChar (-((4 : ZMod p)⁻¹ * x * y * ∑ i, (a₁ - u₂ i)⁻¹))) := by ring
      _ = _ := by rw [← AddChar.map_add_eq_mul]; congr 2; ring

private lemma moment_sum_le_reciprocalDiff {p : ℕ} [NeZero p]
    (Ω₂ : Finset (ZMod p × ZMod p)) (a₁ : ZMod p) (A₂' B : Finset (ZMod p))
    {M₂ k : ℕ} (hslice : ∀ a₂ ∈ A₂', (paramSlice Ω₂ a₂).card ≤ M₂) :
    (∑ y ∈ B - B, ∑ x ∈ B + B, ‖shiftedDiffSum p Ω₂ a₁ A₂' x y‖ ^ (2 * k)) ≤
      (M₂ : ℝ) ^ (2 * k) *
        ((reciprocalDiffCount a₁ A₂' k 0 : ℝ) * ((B - B).card : ℝ) * ((B + B).card : ℝ) +
          ∑ y ∈ B - B, ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
            (reciprocalDiffCount a₁ A₂' k ξ : ℝ) *
              ‖∑ x ∈ B + B, (ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * (y * ξ)) : ℂ)‖) := by
  classical
  let H : ZMod p → ZMod p → ℂ := fun y a₂ ↦
    ∑ b₂ ∈ paramSlice Ω₂ a₂, (ZMod.stdAddChar (-2 * b₂ * y * (4 * (a₁ - a₂))⁻¹) : ℂ)
  have hH_norm : ∀ y : ZMod p, ∀ a₂ ∈ A₂', ‖H y a₂‖ ≤ (M₂ : ℝ) := fun y a₂ ha₂ ↦ by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_stdAddChar, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hslice a₂ ha₂
  let P2k : Finset (Fin (2 * k) → ZMod p) := Fintype.piFinset fun _ : Fin (2 * k) ↦ A₂'
  have hper_y : ∀ y ∈ B - B,
      (∑ x ∈ B + B, ‖shiftedDiffSum p Ω₂ a₁ A₂' x y‖ ^ (2 * k)) ≤
        (M₂ : ℝ) ^ (2 * k) * ∑ ξ : ZMod p,
          (reciprocalDiffCount a₁ A₂' k ξ : ℝ) *
            ‖∑ x ∈ B + B, (ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * (y * ξ)) : ℂ)‖ := by
    intro y _
    have hnorm_sum : (∑ x ∈ B + B, ‖shiftedDiffSum p Ω₂ a₁ A₂' x y‖ ^ (2 * k)) =
        ‖∑ x ∈ B + B, (shiftedDiffSum p Ω₂ a₁ A₂' x y) ^ k *
          starRingEnd ℂ ((shiftedDiffSum p Ω₂ a₁ A₂' x y) ^ k)‖ := by
      have hterm : ∀ x : ZMod p,
          (shiftedDiffSum p Ω₂ a₁ A₂' x y) ^ k *
              starRingEnd ℂ ((shiftedDiffSum p Ω₂ a₁ A₂' x y) ^ k) =
            ((‖shiftedDiffSum p Ω₂ a₁ A₂' x y‖ ^ (2 * k) : ℝ) : ℂ) := fun x ↦ by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul, mul_comm k 2]
      simp_rw [hterm, ← Complex.ofReal_sum, Complex.norm_real]
      exact (Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)).symm
    rw [hnorm_sum]
    simp_rw [fun x ↦ shiftedDiffSum_pow_mul_conj Ω₂ a₁ A₂' k x y]
    rw [Finset.sum_comm]
    refine (norm_sum_le P2k _).trans ?_
    have hw_le : ∀ w ∈ P2k,
        ‖∑ x ∈ B + B,
            ((∏ i : Fin k, H y (w ⟨i.1, by omega⟩)) *
              (∏ i : Fin k, starRingEnd ℂ (H y (w ⟨k + i.1, by omega⟩)))) *
            ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x *
              (y * ((∑ i : Fin k, (a₁ - w ⟨i.1, by omega⟩)⁻¹) -
                ∑ i : Fin k, (a₁ - w ⟨k + i.1, by omega⟩)⁻¹)))‖ ≤
          (M₂ : ℝ) ^ (2 * k) *
            ‖∑ x ∈ B + B, (ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x *
              (y * ((∑ i : Fin k, (a₁ - w ⟨i.1, by omega⟩)⁻¹) -
                ∑ i : Fin k, (a₁ - w ⟨k + i.1, by omega⟩)⁻¹))) : ℂ)‖ := by
      intro w hw
      rw [← Finset.mul_sum, norm_mul, norm_mul, norm_prod, norm_prod]
      have hwA := Fintype.mem_piFinset.mp hw
      have hp1 : (∏ i : Fin k, ‖H y (w ⟨i.1, by omega⟩)‖) ≤ (M₂ : ℝ) ^ k :=
        prod_fin_le_pow _ (M₂ : ℝ) (fun _ ↦ norm_nonneg _) (Nat.cast_nonneg _)
          (fun _ ↦ hH_norm y _ (hwA _))
      have hp2 : (∏ i : Fin k, ‖starRingEnd ℂ (H y (w ⟨k + i.1, by omega⟩))‖) ≤ (M₂ : ℝ) ^ k :=
        prod_fin_le_pow _ (M₂ : ℝ) (fun _ ↦ norm_nonneg _) (Nat.cast_nonneg _)
          (fun _ ↦ by rw [RCLike.norm_conj]; exact hH_norm y _ (hwA _))
      have hprod : (∏ i : Fin k, ‖H y (w ⟨i.1, by omega⟩)‖) *
          (∏ i : Fin k, ‖starRingEnd ℂ (H y (w ⟨k + i.1, by omega⟩))‖) ≤ (M₂ : ℝ) ^ (2 * k) := by
        calc _ ≤ (M₂ : ℝ) ^ k * (M₂ : ℝ) ^ k :=
              mul_le_mul hp1 hp2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
          _ = (M₂ : ℝ) ^ (2 * k) := by rw [← pow_add, two_mul]
      exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
    refine (Finset.sum_le_sum hw_le).trans_eq ?_
    rw [← Finset.mul_sum]
    congr 1
    have hpart : P2k = Finset.univ.biUnion (reciprocalDiffFiber a₁ A₂' k) := by
      ext w; simp [P2k, reciprocalDiffFiber_def]
    have hdisj_fib : (Set.univ : Set (ZMod p)).PairwiseDisjoint (reciprocalDiffFiber a₁ A₂' k) := by
      intro ξ₁ _ ξ₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      exact fun w h1 h2 ↦ hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, Finset.sum_biUnion (by simpa using hdisj_fib)]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    trans ∑ _w ∈ reciprocalDiffFiber a₁ A₂' k ξ,
        ‖∑ x ∈ B + B, (ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * (y * ξ)) : ℂ)‖
    · exact Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]
    · rw [Finset.sum_const, nsmul_eq_mul, reciprocalDiffCount_def]
  calc (∑ y ∈ B - B, ∑ x ∈ B + B, ‖shiftedDiffSum p Ω₂ a₁ A₂' x y‖ ^ (2 * k))
      ≤ ∑ y ∈ B - B, (M₂ : ℝ) ^ (2 * k) * ∑ ξ : ZMod p,
          (reciprocalDiffCount a₁ A₂' k ξ : ℝ) *
            ‖∑ x ∈ B + B, (ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * (y * ξ)) : ℂ)‖ :=
        Finset.sum_le_sum hper_y
    _ = (M₂ : ℝ) ^ (2 * k) * ∑ y ∈ B - B, ∑ ξ : ZMod p,
          (reciprocalDiffCount a₁ A₂' k ξ : ℝ) *
            ‖∑ x ∈ B + B, (ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * (y * ξ)) : ℂ)‖ := by
        rw [← Finset.mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsplit : ∀ y : ZMod p,
            (∑ ξ : ZMod p, (reciprocalDiffCount a₁ A₂' k ξ : ℝ) *
              ‖∑ x ∈ B + B, (ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * (y * ξ)) : ℂ)‖) ≤
            (reciprocalDiffCount a₁ A₂' k 0 : ℝ) * ((B + B).card : ℝ) +
              ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
                (reciprocalDiffCount a₁ A₂' k ξ : ℝ) *
                  ‖∑ x ∈ B + B, (ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * (y * ξ)) : ℂ)‖ := by
          intro y
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
          refine add_le_add ?_ le_rfl
          simp only [mul_zero, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact mul_le_mul_of_nonneg_left (by rw [Complex.norm_natCast]) (Nat.cast_nonneg _)
        refine (Finset.sum_le_sum fun y _ ↦ hsplit y).trans_eq ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        ring

end MomentReduction

section NonzeroFiberAndProbBounds

private lemma conv_zeta_l2Norm_le {p : ℕ} [Fact p.Prime]
    (a₁ : ZMod p) (A₂' D : Finset (ZMod p)) (hA₂'_ne : A₂'.Nonempty) (k : ℕ)
    {C₁ : ℝ} (hC₁_pos : 0 < C₁)
    (hcor : ∀ (S : Finset (ZMod p)) (lam : ZMod p → ℝ), IsZModProbMeasure lam →
      (∑ b ∈ Finset.univ.erase (0 : ZMod p),
        lam b * zmodL2Norm (zmodConv (zmodIndicator S) (zmodIndicator (zmodDilateSet b S)))) ≤
        C₁ * (zmodL2Norm lam + (S.card : ℝ) ^ (-(1 / 2 : ℝ)) +
          (S.card : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ bourgainExp *
          (S.card : ℝ) ^ (3 / 2 : ℝ)) :
    zmodL2Norm (zmodConv
        (fun z ↦ ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
          (reciprocalDiffCount a₁ A₂' k ξ : ℝ) * zmodIndicator (zmodDilateSet ξ D) z)
        (fun z ↦ ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
          (reciprocalDiffCount a₁ A₂' k ξ : ℝ) * zmodIndicator (zmodDilateSet ξ D) z)) ≤
      C₁ * ((A₂'.card : ℝ) ^ (2 * k)) ^ 2 *
        (zmodL2Norm (fun ξ ↦ (reciprocalDiffCount a₁ A₂' k ξ : ℝ) / (A₂'.card : ℝ) ^ (2 * k)) +
          (D.card : ℝ) ^ (-(1 / 2 : ℝ)) +
          (D.card : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ bourgainExp *
        (D.card : ℝ) ^ (3 / 2 : ℝ) := by
  let U : Finset (ZMod p) := Finset.univ.erase 0
  let lam : ZMod p → ℝ := fun ξ ↦ (reciprocalDiffCount a₁ A₂' k ξ : ℝ)
  let ζ : ZMod p → ℝ := fun z ↦ ∑ ξ ∈ U, lam ξ * zmodIndicator (zmodDilateSet ξ D) z
  let M_A : ℝ := (A₂'.card : ℝ) ^ (2 * k)
  have hMA_pos : 0 < M_A := pow_pos (Nat.cast_pos.mpr hA₂'_ne.card_pos) (2 * k)
  let lam₁ : ZMod p → ℝ := fun ξ ↦ lam ξ / M_A
  have hlam₁_prob : IsZModProbMeasure lam₁ := by
    refine ⟨fun ξ ↦ div_nonneg (Nat.cast_nonneg _) hMA_pos.le, ?_⟩
    simp only [lam₁, div_eq_mul_inv, ← Finset.sum_mul, lam]
    rw [← Nat.cast_sum, sum_reciprocalDiffCount, Nat.cast_pow, mul_inv_cancel₀ hMA_pos.ne']
  have hbilin : zmodConv ζ ζ = fun w ↦ ∑ ξ₂ ∈ U, ∑ ξ₁ ∈ U,
      (lam ξ₁ * lam ξ₂) *
        zmodConv (zmodIndicator (zmodDilateSet ξ₁ D)) (zmodIndicator (zmodDilateSet ξ₂ D)) w := by
    funext w
    simp only [zmodConv_def, ζ, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    trans ∑ z : ZMod p, ∑ ξ₂ ∈ U, ∑ ξ₁ ∈ U,
        (lam ξ₁ * lam ξ₂) *
          (zmodIndicator (zmodDilateSet ξ₁ D) z * zmodIndicator (zmodDilateSet ξ₂ D) (w - z))
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ξ₂ _ ↦ Finset.sum_congr rfl fun ξ₁ _ ↦ by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ξ₂ _ ↦ Finset.sum_comm
  have htri1 : zmodL2Norm (zmodConv ζ ζ) ≤ ∑ ξ₂ ∈ U, ∑ ξ₁ ∈ U,
      (lam ξ₁ * lam ξ₂) * zmodL2Norm (zmodConv (zmodIndicator D)
        (zmodIndicator (zmodDilateSet (ξ₂ * ξ₁⁻¹) D))) := by
    rw [hbilin]
    refine (zmodL2Norm_sum_le U _).trans (Finset.sum_le_sum fun ξ₂ _ ↦ ?_)
    refine (zmodL2Norm_sum_le U _).trans (Finset.sum_le_sum fun ξ₁ hξ₁ ↦ ?_)
    rw [zmodL2Norm_const_mul_of_nonneg (by positivity),
      zmodL2Norm_conv_dilate_eq (Finset.ne_of_mem_erase hξ₁)]
  have dinner : ∀ ξ₂ ∈ U,
      (∑ ξ₁ ∈ U, lam₁ ξ₁ * zmodL2Norm (zmodConv (zmodIndicator D)
          (zmodIndicator (zmodDilateSet (ξ₂ * ξ₁⁻¹) D)))) ≤
        C₁ * (zmodL2Norm lam₁ + (D.card : ℝ) ^ (-(1 / 2 : ℝ)) +
          (D.card : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ bourgainExp *
          (D.card : ℝ) ^ (3 / 2 : ℝ) := by
    intro ξ₂ hξ₂
    have hξ₂0 : ξ₂ ≠ 0 := Finset.ne_of_mem_erase hξ₂
    have hcancel : ∀ u : ZMod p, ξ₂ * (u * ξ₂⁻¹) = u := fun u ↦ by
      calc ξ₂ * (u * ξ₂⁻¹) = (ξ₂ * ξ₂⁻¹) * u := by ring
        _ = u := by rw [mul_inv_cancel₀ hξ₂0, one_mul]
    let invMap : ZMod p → ZMod p := fun b ↦ if b = 0 then 0 else ξ₂ * b⁻¹
    have hinv_invol : ∀ b : ZMod p, invMap (invMap b) = b := fun b ↦ by
      dsimp [invMap]
      by_cases hb : b = 0
      · simp [hb]
      · have hne : ξ₂ * b⁻¹ ≠ 0 := mul_ne_zero hξ₂0 (inv_ne_zero hb)
        rw [ite_eq_right hb, ite_eq_right hne, mul_inv_rev, inv_inv, hcancel]
    have hinv_bij : Function.Bijective invMap :=
      ⟨fun a b h ↦ by rw [← hinv_invol a, h, hinv_invol b],
       fun y ↦ ⟨invMap y, hinv_invol y⟩⟩
    let μ : ZMod p → ℝ := fun b ↦ lam₁ (invMap b)
    have hμ_prob : IsZModProbMeasure μ :=
      ⟨fun _ ↦ hlam₁_prob.1 _,
       (Fintype.sum_bijective invMap hinv_bij _ _ fun _ ↦ rfl).trans hlam₁_prob.2⟩
    have hμ_l2 : zmodL2Norm μ = zmodL2Norm lam₁ := by
      rw [zmodL2Norm_def, zmodL2Norm_def]
      congr 1
      exact Fintype.sum_bijective invMap hinv_bij _ _ fun _ ↦ rfl
    have hchg : (∑ ξ₁ ∈ U, lam₁ ξ₁ * zmodL2Norm (zmodConv (zmodIndicator D)
          (zmodIndicator (zmodDilateSet (ξ₂ * ξ₁⁻¹) D)))) =
        ∑ b ∈ U, μ b * zmodL2Norm (zmodConv (zmodIndicator D)
          (zmodIndicator (zmodDilateSet b D))) := by
      refine Finset.sum_bij (fun ξ₁ _ ↦ ξ₂ * ξ₁⁻¹)
        (fun ξ₁ hξ₁ ↦ Finset.mem_erase.mpr
          ⟨mul_ne_zero hξ₂0 (inv_ne_zero (Finset.ne_of_mem_erase hξ₁)), Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ inv_injective (mul_left_cancel₀ hξ₂0 h))
        (fun b hb ↦ ⟨ξ₂ * b⁻¹, Finset.mem_erase.mpr
          ⟨mul_ne_zero hξ₂0 (inv_ne_zero (Finset.ne_of_mem_erase hb)), Finset.mem_univ _⟩,
          by rw [mul_inv_rev, inv_inv, hcancel]⟩)
        (fun ξ₁ hξ₁ ↦ ?_)
      have hne : ξ₂ * ξ₁⁻¹ ≠ 0 := mul_ne_zero hξ₂0 (inv_ne_zero (Finset.ne_of_mem_erase hξ₁))
      dsimp [μ, invMap]
      rw [ite_eq_right hne, mul_inv_rev, inv_inv, hcancel]
    rw [hchg, ← hμ_l2]
    exact hcor D μ hμ_prob
  have hsum_lam₁ : ∑ ξ₂ ∈ U, lam₁ ξ₂ ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
      fun _ _ _ ↦ hlam₁_prob.1 _).trans hlam₁_prob.2.le
  have hscale : (∑ ξ₂ ∈ U, ∑ ξ₁ ∈ U, (lam ξ₁ * lam ξ₂) *
        zmodL2Norm (zmodConv (zmodIndicator D) (zmodIndicator (zmodDilateSet (ξ₂ * ξ₁⁻¹) D)))) =
      M_A ^ 2 * ∑ ξ₂ ∈ U, lam₁ ξ₂ * ∑ ξ₁ ∈ U, lam₁ ξ₁ *
        zmodL2Norm (zmodConv (zmodIndicator D) (zmodIndicator (zmodDilateSet (ξ₂ * ξ₁⁻¹) D))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ₂ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ₁ _ ↦ ?_
    dsimp [lam₁]
    field_simp [hMA_pos.ne']
  rw [hscale] at htri1
  refine htri1.trans ?_
  let K_rhs := C₁ * (zmodL2Norm lam₁ + (D.card : ℝ) ^ (-(1 / 2 : ℝ)) +
    (D.card : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ bourgainExp *
    (D.card : ℝ) ^ (3 / 2 : ℝ)
  have hK_nonneg : 0 ≤ K_rhs := by
    dsimp [K_rhs]
    refine mul_nonneg (mul_nonneg hC₁_pos.le (Real.rpow_nonneg ?_ _)) (by positivity)
    exact add_nonneg (add_nonneg (zmodL2Norm_nonneg _) (by positivity)) (by positivity)
  calc M_A ^ 2 * ∑ ξ₂ ∈ U, lam₁ ξ₂ * _
      ≤ M_A ^ 2 * ∑ ξ₂ ∈ U, lam₁ ξ₂ * K_rhs :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ₂ hξ₂ ↦
          mul_le_mul_of_nonneg_left (dinner ξ₂ hξ₂) (hlam₁_prob.1 ξ₂)) (by positivity)
    _ = M_A ^ 2 * ((∑ ξ₂ ∈ U, lam₁ ξ₂) * K_rhs) := by rw [← Finset.sum_mul]
    _ ≤ M_A ^ 2 * (1 * K_rhs) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_lam₁ hK_nonneg) (by positivity)
    _ = _ := by dsimp [K_rhs]; ring

private lemma nonzero_fiber_fourth_pow_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a₁ : ZMod p) (A₂' B : Finset (ZMod p)) (hA₂'_ne : A₂'.Nonempty) (k : ℕ)
    {C₁ : ℝ} (hC₁_pos : 0 < C₁)
    (hcor : ∀ (D : Finset (ZMod p)) (lam : ZMod p → ℝ), IsZModProbMeasure lam →
      (∑ b ∈ Finset.univ.erase (0 : ZMod p),
        lam b * zmodL2Norm (zmodConv (zmodIndicator D) (zmodIndicator (zmodDilateSet b D)))) ≤
        C₁ * (zmodL2Norm lam + (D.card : ℝ) ^ (-(1 / 2 : ℝ)) +
          (D.card : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ bourgainExp *
          (D.card : ℝ) ^ (3 / 2 : ℝ)) :
    (∑ y ∈ B - B, ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
        (reciprocalDiffCount a₁ A₂' k ξ : ℝ) *
          ‖∑ x ∈ B + B, (ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * (y * ξ)) : ℂ)‖) ^ 4 ≤
      C₁ ^ 2 * (A₂'.card : ℝ) ^ (8 * k) * ((B + B).card : ℝ) ^ 3 * ((B - B).card : ℝ) ^ 3 *
        (p : ℝ) *
        (zmodL2Norm (fun ξ ↦ (reciprocalDiffCount a₁ A₂' k ξ : ℝ) / (A₂'.card : ℝ) ^ (2 * k)) +
          ((B - B).card : ℝ) ^ (-(1 / 2 : ℝ)) +
          ((B - B).card : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * bourgainExp) := by
  classical
  let D : Finset (ZMod p) := B - B
  let U : Finset (ZMod p) := Finset.univ.erase 0
  let lam : ZMod p → ℝ := fun ξ ↦ (reciprocalDiffCount a₁ A₂' k ξ : ℝ)
  let W : ZMod p → ZMod p → ℂ := fun y ξ ↦
    ∑ x ∈ B + B, (ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * (y * ξ)) : ℂ)
  let eps : ZMod p → ZMod p → ℂ := fun y ξ ↦
    if W y ξ = 0 then 0 else starRingEnd ℂ (W y ξ) / (‖W y ξ‖ : ℂ)
  have heps_norm : ∀ y ξ, ‖eps y ξ‖ ≤ 1 := fun y ξ ↦ by
    dsimp [eps]; split_ifs with h
    · simp
    · rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
  have heps_mul : ∀ y ξ, eps y ξ * W y ξ = (‖W y ξ‖ : ℂ) := fun y ξ ↦ by
    dsimp [eps]; split_ifs with h
    · simp [h]
    · have hn : (‖W y ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]
      push_cast
      exact mul_div_cancel_right₀ _ hn
  let ζ' : ZMod p → ℂ := fun z ↦
    ∑ ξ ∈ U, if ξ⁻¹ * z ∈ D then (lam ξ : ℂ) * eps (ξ⁻¹ * z) ξ else 0
  let ζ : ZMod p → ℝ := fun z ↦
    ∑ ξ ∈ U, lam ξ * zmodIndicator (zmodDilateSet ξ D) z
  have hζ_le : ∀ z : ZMod p, ‖ζ' z‖ ≤ ζ z := fun z ↦ by
    refine (norm_sum_le U _).trans (Finset.sum_le_sum fun ξ hξ ↦ ?_)
    have hξ0 : ξ ≠ 0 := Finset.ne_of_mem_erase hξ
    by_cases hz : ξ⁻¹ * z ∈ D
    · have hz' : z ∈ zmodDilateSet ξ D := (mem_zmodDilateSet_unit hξ0 D z).mpr hz
      have hlam_nn : 0 ≤ lam ξ := Nat.cast_nonneg _
      simp only [zmodIndicator_def, hz, hz', ↓reduceIte, mul_one, norm_mul, Complex.norm_real]
      rw [Real.norm_of_nonneg hlam_nn]
      exact (mul_le_mul_of_nonneg_left (heps_norm _ _) hlam_nn).trans_eq (mul_one _)
    · have hz' : z ∉ zmodDilateSet ξ D := fun h ↦ hz ((mem_zmodDilateSet_unit hξ0 D z).mp h)
      simp [zmodIndicator_def, hz, hz']
  have hS_eq : (∑ y ∈ D, ∑ ξ ∈ U, lam ξ * ‖W y ξ‖) =
      ‖∑ x ∈ B + B, ∑ z : ZMod p, ζ' z * ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * z)‖ := by
    have hnonneg : 0 ≤ ∑ y ∈ D, ∑ ξ ∈ U, lam ξ * ‖W y ξ‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have hC : ((∑ y ∈ D, ∑ ξ ∈ U, lam ξ * ‖W y ξ‖ : ℝ) : ℂ) =
        ∑ x ∈ B + B, ∑ z : ZMod p, ζ' z * ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * z) := by
      push_cast
      simp_rw [← heps_mul, W, Finset.mul_sum]
      trans ∑ x ∈ B + B, ∑ ξ ∈ U, ∑ y ∈ D,
          (lam ξ : ℂ) * (eps y ξ * ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * (y * ξ)))
      · trans ∑ ξ ∈ U, ∑ x ∈ B + B, ∑ y ∈ D,
            (lam ξ : ℂ) * (eps y ξ * ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * (y * ξ)))
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_comm
        · exact Finset.sum_comm
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [ζ']
      simp_rw [Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
      have hξ0 : ξ ≠ 0 := Finset.ne_of_mem_erase hξ
      trans ∑ z ∈ zmodDilateSet ξ D,
          ((lam ξ : ℂ) * eps (ξ⁻¹ * z) ξ) * ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * z)
      · rw [zmodDilateSet_def, Finset.sum_image fun a _ b _ h ↦ mul_left_cancel₀ hξ0 h]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [inv_mul_cancel_left₀ hξ0, mul_comm ξ y, ← mul_assoc ((4 : ZMod p)⁻¹ * x)]
        ring
      · rw [← Finset.sum_subset (Finset.subset_univ (zmodDilateSet ξ D))]
        · refine Finset.sum_congr rfl fun z hz_mem ↦ ?_
          have hz_in : ξ⁻¹ * z ∈ D := (mem_zmodDilateSet_unit hξ0 D z).mp hz_mem
          simp only [hz_in, ↓reduceIte]
        · intro z _ hz
          have hz_out : ξ⁻¹ * z ∉ D := fun h ↦ hz ((mem_zmodDilateSet_unit hξ0 D z).mpr h)
          simp [hz_out]
    rw [← hC, Complex.norm_real, Real.norm_of_nonneg hnonneg]
  have h4_ne : ((4 : ZMod p)⁻¹) ≠ 0 := by
    apply inv_ne_zero
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero (two_ne_zero_of_prime_ne_two hp2) (two_ne_zero_of_prime_ne_two hp2)
  have hfm := norm_fourier_fourthMoment_pow_four_le h4_ne (B + B) ζ' ζ hζ_le
  rw [← hS_eq] at hfm
  have hconv_eq : (∑ w : ZMod p, (∑ z : ZMod p, ζ z * ζ (w - z)) ^ 2) =
      (zmodL2Norm (zmodConv ζ ζ)) ^ 2 := by
    rw [zmodL2Norm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; rfl
  rw [hconv_eq] at hfm
  have hzz_sq := pow_le_pow_left₀ (zmodL2Norm_nonneg _)
    (conv_zeta_l2Norm_le a₁ A₂' D hA₂'_ne k hC₁_pos hcor) 2
  refine hfm.trans ((mul_le_mul_of_nonneg_left hzz_sq (by positivity)).trans_eq ?_)
  have hd3 : ((D.card : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (D.card : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((D.card : ℝ) ^ (3 / 2 : ℝ)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  let lam₁ : ZMod p → ℝ := fun ξ ↦ lam ξ / (A₂'.card : ℝ) ^ (2 * k)
  have hbr2 : ((zmodL2Norm lam₁ + (D.card : ℝ) ^ (-(1 / 2 : ℝ)) +
        (D.card : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ bourgainExp) ^ 2 =
      (zmodL2Norm lam₁ + (D.card : ℝ) ^ (-(1 / 2 : ℝ)) +
        (D.card : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * bourgainExp) := by
    have hnn : 0 ≤ zmodL2Norm lam₁ + (D.card : ℝ) ^ (-(1 / 2 : ℝ)) +
        (D.card : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
      add_nonneg (add_nonneg (zmodL2Norm_nonneg _) (by positivity)) (by positivity)
    rw [← Real.rpow_natCast (_ ^ bourgainExp) 2, ← Real.rpow_mul hnn, mul_comm bourgainExp]
    norm_num
  have hMA2 : (((A₂'.card : ℝ) ^ (2 * k)) ^ 2) ^ 2 = (A₂'.card : ℝ) ^ (8 * k) := by
    rw [← pow_mul, ← pow_mul]; congr 1; omega
  calc ((B + B).card : ℝ) ^ 3 * (p : ℝ) *
        (C₁ * ((A₂'.card : ℝ) ^ (2 * k)) ^ 2 * _ ^ bourgainExp * (D.card : ℝ) ^ (3 / 2 : ℝ)) ^ 2
      = C₁ ^ 2 * (((A₂'.card : ℝ) ^ (2 * k)) ^ 2) ^ 2 * ((B + B).card : ℝ) ^ 3 *
          (((D.card : ℝ) ^ (3 / 2 : ℝ)) ^ 2) * (p : ℝ) * ((_ ^ bourgainExp) ^ 2) := by ring
    _ = _ := by rw [hMA2, hd3, hbr2]

end NonzeroFiberAndProbBounds

section MainDispersionTheorems

private lemma card_sub_self_ge_card {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (hB : B.Nonempty) :
    B.card ≤ (B - B).card := by
  obtain ⟨b₀, hb₀⟩ := hB
  have hsub : B.image (fun b ↦ b - b₀) ⊆ B - B := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    exact Finset.sub_mem_sub hb hb₀
  rw [← Finset.card_image_of_injective B (sub_left_injective (b := b₀))]
  exact Finset.card_le_card hsub

private lemma prob_bracket_le_p_rpow {p m k : ℕ} [Fact p.Prime] {α γ : ℝ}
    (hm_eq : m = 2 * k) (hα_lt : α < 1 / 100) (hmγ_le : (m : ℝ) * γ ≤ 1 / 3)
    {A A₂' B : Finset (ZMod p)} {a₁ : ZMod p}
    (hdiss : IsReciprocalDissociative A (2 * k)) (ha₁ : a₁ ∈ A) (hA₂'_sub : A₂' ⊆ A.erase a₁)
    (hA₂'_ge : (1 / 2 : ℝ) * (p : ℝ) ^ (γ / 2) ≤ (A₂'.card : ℝ))
    (hB_ge : (p : ℝ) ^ (1 / 2 - 6 * α) ≤ (B.card : ℝ))
    (hB_le : (B.card : ℝ) ≤ Real.sqrt (p : ℝ))
    (hBB_le : ((B - B).card : ℝ) ≤ (p : ℝ) ^ (28 * α) * (B.card : ℝ))
    (hp_lam : 3 * Real.sqrt ((m.factorial : ℝ) * 2 ^ m) ≤ (p : ℝ) ^ ((m : ℝ) * γ / 20))
    (hp_small : (3 : ℝ) ≤ (p : ℝ) ^ (13 / 300 : ℝ)) :
    zmodL2Norm (fun ξ ↦ (reciprocalDiffCount a₁ A₂' k ξ : ℝ) / (A₂'.card : ℝ) ^ (2 * k)) +
        ((B - B).card : ℝ) ^ (-(1 / 2 : ℝ)) +
        ((B - B).card : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (p : ℝ) ^ (-(m : ℝ) * γ / 5) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le (by positivity) hB_ge
  have hB_ne : B.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hB_pos)
  have hD_ge : (p : ℝ) ^ (1 / 2 - 6 * α) ≤ ((B - B).card : ℝ) :=
    hB_ge.trans (Nat.cast_le.mpr (card_sub_self_ge_card B hB_ne))
  have hD_pos : (0 : ℝ) < ((B - B).card : ℝ) := lt_of_lt_of_le (by positivity) hD_ge
  have hA₂'_pos : (0 : ℝ) < (A₂'.card : ℝ) := lt_of_lt_of_le (by positivity) hA₂'_ge
  have ht1 : zmodL2Norm (fun ξ ↦ (reciprocalDiffCount a₁ A₂' k ξ : ℝ) / (A₂'.card : ℝ) ^ (2 * k)) ≤
      (1 / 3 : ℝ) * (p : ℝ) ^ (-(m : ℝ) * γ / 5) := by
    have hsq_sum := sum_sq_reciprocalDiffCount_le hdiss ha₁ hA₂'_sub
    rw [← hm_eq] at hsq_sum
    have hl2_sq : zmodL2Norm (fun ξ ↦ (reciprocalDiffCount a₁ A₂' k ξ : ℝ) /
          (A₂'.card : ℝ) ^ m) ^ 2 ≤
        (m.factorial : ℝ) * ((A₂'.card : ℝ) ^ m)⁻¹ := by
      rw [zmodL2Norm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp_rw [div_pow, ← Finset.sum_div]
      have hcast : (∑ x : ZMod p, (reciprocalDiffCount a₁ A₂' k x : ℝ) ^ 2) ≤
          (m.factorial : ℝ) * (A₂'.card : ℝ) ^ m := by exact_mod_cast hsq_sum
      calc _ ≤ ((m.factorial : ℝ) * (A₂'.card : ℝ) ^ m) / ((A₂'.card : ℝ) ^ m) ^ 2 :=
            div_le_div_of_nonneg_right hcast (by positivity)
        _ = (m.factorial : ℝ) * ((A₂'.card : ℝ) ^ m)⁻¹ := by
            field_simp [pow_ne_zero m hA₂'_pos.ne']
    have hAm_ge : (2 ^ m : ℝ)⁻¹ * (p : ℝ) ^ ((m : ℝ) * γ / 2) ≤ (A₂'.card : ℝ) ^ m := by
      have h1 := pow_le_pow_left₀ (by positivity) hA₂'_ge m
      rw [mul_pow, one_div, inv_pow, ← Real.rpow_natCast ((p : ℝ) ^ (γ / 2)) m,
        ← Real.rpow_mul (by positivity)] at h1
      convert h1 using 2; ring_nf
    have hl2_le : zmodL2Norm (fun ξ ↦ (reciprocalDiffCount a₁ A₂' k ξ : ℝ) /
          (A₂'.card : ℝ) ^ m) ≤
        Real.sqrt ((m.factorial : ℝ) * 2 ^ m) * (p : ℝ) ^ (-(m : ℝ) * γ / 4) := by
      have hinv : ((A₂'.card : ℝ) ^ m)⁻¹ ≤ 2 ^ m * (p : ℝ) ^ (-(m : ℝ) * γ / 2) := by
        rw [inv_le_comm₀ (by positivity) (by positivity)]
        calc ((2 ^ m : ℝ) * (p : ℝ) ^ (-(m : ℝ) * γ / 2))⁻¹
            = (2 ^ m : ℝ)⁻¹ * ((p : ℝ) ^ (-(m : ℝ) * γ / 2))⁻¹ := mul_inv _ _
          _ = (2 ^ m : ℝ)⁻¹ * (p : ℝ) ^ ((m : ℝ) * γ / 2) := by
              rw [← Real.rpow_neg (by positivity)]; congr 2; ring
          _ ≤ (A₂'.card : ℝ) ^ m := hAm_ge
      have hsq2 : zmodL2Norm (fun ξ ↦ (reciprocalDiffCount a₁ A₂' k ξ : ℝ) /
            (A₂'.card : ℝ) ^ m) ^ 2 ≤
          (Real.sqrt ((m.factorial : ℝ) * 2 ^ m) * (p : ℝ) ^ (-(m : ℝ) * γ / 4)) ^ 2 := by
        refine (hl2_sq.trans (mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _))).trans_eq ?_
        rw [mul_pow, Real.sq_sqrt (by positivity),
          ← Real.rpow_natCast ((p : ℝ) ^ _) 2, ← Real.rpow_mul (by positivity), ← mul_assoc]
        congr 2; ring
      exact le_of_sq_le_sq hsq2 (by positivity)
    rw [← hm_eq]
    calc _ ≤ Real.sqrt ((m.factorial : ℝ) * 2 ^ m) * (p : ℝ) ^ (-(m : ℝ) * γ / 4) := hl2_le
      _ ≤ ((1 / 3 : ℝ) * (p : ℝ) ^ ((m : ℝ) * γ / 20)) * (p : ℝ) ^ (-(m : ℝ) * γ / 4) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity); linarith
      _ = (1 / 3 : ℝ) * (p : ℝ) ^ (-(m : ℝ) * γ / 5) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity)]; congr 2; ring
  have hp_11 : (p : ℝ) ^ (-(11 / 100 : ℝ)) ≤ (1 / 3 : ℝ) * (p : ℝ) ^ (-(m : ℝ) * γ / 5) := by
    have hle_exp : -(1 / 15 : ℝ) ≤ -(m : ℝ) * γ / 5 := by linarith
    have h1 : (3 : ℝ) * (p : ℝ) ^ (-(11 / 100 : ℝ)) ≤ (p : ℝ) ^ (-(m : ℝ) * γ / 5) := by
      calc (3 : ℝ) * (p : ℝ) ^ (-(11 / 100 : ℝ))
          ≤ (p : ℝ) ^ (13 / 300 : ℝ) * (p : ℝ) ^ (-(11 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_right hp_small (by positivity)
        _ = (p : ℝ) ^ (-(1 / 15 : ℝ)) := by
            rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
        _ ≤ (p : ℝ) ^ (-(m : ℝ) * γ / 5) := Real.rpow_le_rpow_of_exponent_le hp1 hle_exp
    linarith
  have ht2 : ((B - B).card : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (1 / 3 : ℝ) * (p : ℝ) ^ (-(m : ℝ) * γ / 5) := by
    have h1 : ((B - B).card : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        ((p : ℝ) ^ (1 / 2 - 6 * α)) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hD_ge (by norm_num)
    rw [← Real.rpow_mul (by positivity)] at h1
    exact h1.trans ((Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)).trans hp_11)
  have ht3 : ((B - B).card : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (1 / 3 : ℝ) * (p : ℝ) ^ (-(m : ℝ) * γ / 5) := by
    have hD_up : ((B - B).card : ℝ) ≤ (p : ℝ) ^ (28 * α + 1 / 2) := by
      calc ((B - B).card : ℝ) ≤ (p : ℝ) ^ (28 * α) * Real.sqrt (p : ℝ) :=
            hBB_le.trans (mul_le_mul_of_nonneg_left hB_le (by positivity))
        _ = (p : ℝ) ^ (28 * α) * (p : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
        _ = (p : ℝ) ^ (28 * α + 1 / 2) := (Real.rpow_add (by positivity) _ _).symm
    have h1 := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hD_pos.le hD_up (by positivity : (0 : ℝ) ≤ 1 / 2))
      (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)))
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)] at h1
    exact h1.trans ((Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)).trans hp_11)
  linarith

private lemma zero_fiber_term_le {p m k M₂ : ℕ} [Fact p.Prime] {α γ : ℝ}
    (hk_eq : m = 2 * k) {A A₂' B : Finset (ZMod p)} {a₁ : ZMod p}
    (hdiss2k : IsReciprocalDissociative A (2 * k)) (ha₁ : a₁ ∈ A) (hA₂'_sub : A₂' ⊆ A.erase a₁)
    (hA₂'_ge : (1 / 2 : ℝ) * (p : ℝ) ^ (γ / 2) ≤ (A₂'.card : ℝ))
    (hMA_le : (M₂ : ℝ) * (A₂'.card : ℝ) ≤ 2 * Real.sqrt (p : ℝ))
    (hBB_le : ((B - B).card : ℝ) ≤ (p : ℝ) ^ (28 * α) * (B.card : ℝ))
    (hBB_plus : ((B + B).card : ℝ) ≤ (p : ℝ) ^ (56 * α) * (B.card : ℝ))
    (hp_t1 : (2 : ℝ) ^ (2 * m + k + 1) * (k.factorial : ℝ) ≤
      (p : ℝ) ^ (7 * (m : ℝ) * γ / 30)) :
    (M₂ : ℝ) ^ m *
        ((reciprocalDiffCount a₁ A₂' k 0 : ℝ) * ((B - B).card : ℝ) * ((B + B).card : ℝ)) ≤
      (1 / 2 ^ (m + 1) : ℝ) * (B.card : ℝ) ^ 2 *
        (p : ℝ) ^ ((m : ℝ) / 2 - (bourgainExp / 10) * (m : ℝ) * γ + 84 * α) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hz0 : (reciprocalDiffCount a₁ A₂' k 0 : ℝ) ≤ (k.factorial : ℝ) * (A₂'.card : ℝ) ^ k := by
    exact_mod_cast reciprocalDiffCount_zero_le hdiss2k ha₁ hA₂'_sub
  have hMA_pow : ((M₂ : ℝ) * (A₂'.card : ℝ)) ^ m ≤ 2 ^ m * (p : ℝ) ^ ((m : ℝ) / 2) := by
    have h1 := pow_le_pow_left₀ (by positivity) hMA_le m
    rw [Real.sqrt_eq_rpow, mul_pow (2 : ℝ), ← Real.rpow_natCast ((p : ℝ) ^ _) m,
      ← Real.rpow_mul hp_pos.le] at h1
    refine h1.trans_eq ?_
    congr 2; ring
  have hAk_ge : (2 ^ k : ℝ)⁻¹ * (p : ℝ) ^ ((m : ℝ) * γ / 4) ≤ (A₂'.card : ℝ) ^ k := by
    have h1 := pow_le_pow_left₀ (by positivity) hA₂'_ge k
    rw [mul_pow, one_div, inv_pow, ← Real.rpow_natCast ((p : ℝ) ^ _) k,
      ← Real.rpow_mul hp_pos.le] at h1
    refine (le_of_eq ?_).trans h1
    congr 2; rw [hk_eq]; push_cast; ring
  have hM_A : (M₂ : ℝ) ^ m * (A₂'.card : ℝ) ^ k ≤
      2 ^ (m + k) * (p : ℝ) ^ ((m : ℝ) / 2 - (m : ℝ) * γ / 4) := by
    have hm_eq_2k : (A₂'.card : ℝ) ^ m = (A₂'.card : ℝ) ^ k * (A₂'.card : ℝ) ^ k := by
      rw [hk_eq, two_mul, pow_add]
    have h1 : (M₂ : ℝ) ^ m * (A₂'.card : ℝ) ^ k *
          ((2 ^ k : ℝ)⁻¹ * (p : ℝ) ^ ((m : ℝ) * γ / 4)) ≤
        2 ^ m * (p : ℝ) ^ ((m : ℝ) / 2) := by
      calc _ ≤ (M₂ : ℝ) ^ m * (A₂'.card : ℝ) ^ k * (A₂'.card : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left hAk_ge (by positivity)
        _ = ((M₂ : ℝ) * (A₂'.card : ℝ)) ^ m := by rw [mul_pow, hm_eq_2k, mul_assoc]
        _ ≤ 2 ^ m * (p : ℝ) ^ ((m : ℝ) / 2) := hMA_pow
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 h2k.le
    have hlhs : (2 ^ k : ℝ) * ((M₂ : ℝ) ^ m * (A₂'.card : ℝ) ^ k *
        ((2 ^ k : ℝ)⁻¹ * (p : ℝ) ^ ((m : ℝ) * γ / 4))) =
        ((M₂ : ℝ) ^ m * (A₂'.card : ℝ) ^ k) * (p : ℝ) ^ ((m : ℝ) * γ / 4) := by
      field_simp [h2k.ne']
    rw [hlhs] at h2
    have h3 := mul_le_mul_of_nonneg_right h2
      (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ (-((m : ℝ) * γ / 4)))
    have hlhs3 : ((M₂ : ℝ) ^ m * (A₂'.card : ℝ) ^ k) * (p : ℝ) ^ ((m : ℝ) * γ / 4) *
        (p : ℝ) ^ (-((m : ℝ) * γ / 4)) = (M₂ : ℝ) ^ m * (A₂'.card : ℝ) ^ k := by
      rw [mul_assoc, ← Real.rpow_add hp_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    rw [hlhs3] at h3
    refine h3.trans_eq ?_
    calc 2 ^ k * (2 ^ m * (p : ℝ) ^ ((m : ℝ) / 2)) * (p : ℝ) ^ (-((m : ℝ) * γ / 4))
        = (2 ^ m * 2 ^ k) * ((p : ℝ) ^ ((m : ℝ) / 2) * (p : ℝ) ^ (-((m : ℝ) * γ / 4))) := by ring
      _ = 2 ^ (m + k) * (p : ℝ) ^ ((m : ℝ) / 2 - (m : ℝ) * γ / 4) := by
          rw [← pow_add, ← Real.rpow_add hp_pos, sub_eq_add_neg]
  have hcoef : (k.factorial : ℝ) * 2 ^ (m + k) ≤
      (1 / 2 ^ (m + 1) : ℝ) * (p : ℝ) ^ (7 * (m : ℝ) * γ / 30) := by
    have hpos2 : (0 : ℝ) < 2 ^ (m + 1) := by positivity
    rw [one_div, le_inv_mul_iff₀ hpos2]
    have hsplit : (2 : ℝ) ^ (m + 1) * ((k.factorial : ℝ) * 2 ^ (m + k)) =
        (2 : ℝ) ^ (2 * m + k + 1) * (k.factorial : ℝ) := by
      calc (2 : ℝ) ^ (m + 1) * ((k.factorial : ℝ) * 2 ^ (m + k))
          = ((2 : ℝ) ^ (m + 1) * 2 ^ (m + k)) * (k.factorial : ℝ) := by ring
        _ = (2 : ℝ) ^ (2 * m + k + 1) * (k.factorial : ℝ) := by
            rw [← pow_add]; congr 2; omega
    linarith
  calc (M₂ : ℝ) ^ m * ((reciprocalDiffCount a₁ A₂' k 0 : ℝ) *
          ((B - B).card : ℝ) * ((B + B).card : ℝ))
      ≤ (M₂ : ℝ) ^ m * (((k.factorial : ℝ) * (A₂'.card : ℝ) ^ k) *
          ((p : ℝ) ^ (28 * α) * (B.card : ℝ)) * ((p : ℝ) ^ (56 * α) * (B.card : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (mul_le_mul hz0 hBB_le (Nat.cast_nonneg _) (by positivity))
          hBB_plus (Nat.cast_nonneg _) (by positivity)
    _ = (k.factorial : ℝ) * ((M₂ : ℝ) ^ m * (A₂'.card : ℝ) ^ k) *
          (B.card : ℝ) ^ 2 * ((p : ℝ) ^ (28 * α) * (p : ℝ) ^ (56 * α)) := by ring
    _ ≤ (k.factorial : ℝ) * (2 ^ (m + k) * (p : ℝ) ^ ((m : ℝ) / 2 - (m : ℝ) * γ / 4)) *
          (B.card : ℝ) ^ 2 * ((p : ℝ) ^ (28 * α) * (p : ℝ) ^ (56 * α)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hM_A (Nat.cast_nonneg _)) (by positivity))
          (by positivity)
    _ = ((k.factorial : ℝ) * 2 ^ (m + k)) * (B.card : ℝ) ^ 2 *
          ((p : ℝ) ^ ((m : ℝ) / 2 - (m : ℝ) * γ / 4) *
            ((p : ℝ) ^ (28 * α) * (p : ℝ) ^ (56 * α))) := by ring
    _ ≤ ((1 / 2 ^ (m + 1) : ℝ) * (p : ℝ) ^ (7 * (m : ℝ) * γ / 30)) * (B.card : ℝ) ^ 2 *
          ((p : ℝ) ^ ((m : ℝ) / 2 - (m : ℝ) * γ / 4) *
            ((p : ℝ) ^ (28 * α) * (p : ℝ) ^ (56 * α))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity))
          (by positivity)
    _ = (1 / 2 ^ (m + 1) : ℝ) * (B.card : ℝ) ^ 2 *
          ((p : ℝ) ^ (7 * (m : ℝ) * γ / 30) * (p : ℝ) ^ ((m : ℝ) / 2 - (m : ℝ) * γ / 4) *
            (p : ℝ) ^ (28 * α) * (p : ℝ) ^ (56 * α)) := by ring
    _ = (1 / 2 ^ (m + 1) : ℝ) * (B.card : ℝ) ^ 2 *
          (p : ℝ) ^ ((m : ℝ) / 2 - (bourgainExp / 10) * (m : ℝ) * γ + 84 * α) := by
        rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
        congr 2
        rw [bourgainExp_def]
        ring

private lemma nonzero_fiber_term_le {p m k M₂ : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {α γ C₁ : ℝ}
    (hk_eq : m = 2 * k) (hα_lt : α < 1 / 100) (hmγ_le : (m : ℝ) * γ ≤ 1 / 3)
    (hC₁_pos : 0 < C₁)
    (hcor : ∀ (D : Finset (ZMod p)) (lam : ZMod p → ℝ), IsZModProbMeasure lam →
      (∑ b ∈ Finset.univ.erase (0 : ZMod p),
        lam b * zmodL2Norm (zmodConv (zmodIndicator D) (zmodIndicator (zmodDilateSet b D)))) ≤
        C₁ * (zmodL2Norm lam + (D.card : ℝ) ^ (-(1 / 2 : ℝ)) +
          (D.card : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ bourgainExp *
          (D.card : ℝ) ^ (3 / 2 : ℝ))
    {A A₂' B : Finset (ZMod p)} {a₁ : ZMod p}
    (hdiss2k : IsReciprocalDissociative A (2 * k)) (ha₁ : a₁ ∈ A) (hA₂'_sub : A₂' ⊆ A.erase a₁)
    (hA₂'_ne : A₂'.Nonempty)
    (hA₂'_ge : (1 / 2 : ℝ) * (p : ℝ) ^ (γ / 2) ≤ (A₂'.card : ℝ))
    (hMA_le : (M₂ : ℝ) * (A₂'.card : ℝ) ≤ 2 * Real.sqrt (p : ℝ))
    (hB_ge : (p : ℝ) ^ (1 / 2 - 6 * α) ≤ (B.card : ℝ))
    (hB_le : (B.card : ℝ) ≤ Real.sqrt (p : ℝ))
    (hBB_le : ((B - B).card : ℝ) ≤ (p : ℝ) ^ (28 * α) * (B.card : ℝ))
    (hBB_plus : ((B + B).card : ℝ) ≤ (p : ℝ) ^ (56 * α) * (B.card : ℝ))
    (hp_lam : 3 * Real.sqrt ((m.factorial : ℝ) * 2 ^ m) ≤ (p : ℝ) ^ ((m : ℝ) * γ / 20))
    (hp_small : (3 : ℝ) ≤ (p : ℝ) ^ (13 / 300 : ℝ))
    (hp_t2 : C₁ ^ 2 * (2 : ℝ) ^ (8 * m + 4) ≤ (p : ℝ) ^ (72 * α)) :
    (M₂ : ℝ) ^ m *
        (∑ y ∈ B - B, ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
          (reciprocalDiffCount a₁ A₂' k ξ : ℝ) *
            ‖∑ x ∈ B + B, (ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * (y * ξ)) : ℂ)‖) ≤
      (1 / 2 ^ (m + 1) : ℝ) * (B.card : ℝ) ^ 2 *
        (p : ℝ) ^ ((m : ℝ) / 2 - (bourgainExp / 10) * (m : ℝ) * γ + 84 * α) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let E_exp : ℝ := (m : ℝ) / 2 - (bourgainExp / 10) * (m : ℝ) * γ + 84 * α
  have hn4 := nonzero_fiber_fourth_pow_le hp2 a₁ A₂' B hA₂'_ne k hC₁_pos hcor
  have hbr := prob_bracket_le_p_rpow hk_eq hα_lt hmγ_le hdiss2k ha₁ hA₂'_sub
    hA₂'_ge hB_ge hB_le hBB_le hp_lam hp_small
  have hbr_pow : (zmodL2Norm (fun ξ ↦ (reciprocalDiffCount a₁ A₂' k ξ : ℝ) /
          (A₂'.card : ℝ) ^ (2 * k)) +
        ((B - B).card : ℝ) ^ (-(1 / 2 : ℝ)) +
        ((B - B).card : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * bourgainExp) ≤
      (p : ℝ) ^ (-(2 * bourgainExp / 5) * (m : ℝ) * γ) := by
    have hnn : 0 ≤ zmodL2Norm (fun ξ ↦ (reciprocalDiffCount a₁ A₂' k ξ : ℝ) /
          (A₂'.card : ℝ) ^ (2 * k)) +
        ((B - B).card : ℝ) ^ (-(1 / 2 : ℝ)) +
        ((B - B).card : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
      add_nonneg (add_nonneg (zmodL2Norm_nonneg _) (by positivity)) (by positivity)
    have h1 := Real.rpow_le_rpow (z := 2 * bourgainExp) hnn hbr (by linarith [bourgainExp_pos])
    rw [← Real.rpow_mul hp_pos.le] at h1
    refine h1.trans_eq ?_
    congr 1; ring
  have hp_le_B2 : (p : ℝ) ≤ (B.card : ℝ) ^ 2 * (p : ℝ) ^ (12 * α) := by
    have h1 := pow_le_pow_left₀ (by positivity) hB_ge 2
    rw [← Real.rpow_natCast ((p : ℝ) ^ _) 2, ← Real.rpow_mul hp_pos.le] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ (12 * α))
    rw [← Real.rpow_add hp_pos] at h2
    have hexp : (1 / 2 - 6 * α) * (2 : ℕ) + 12 * α = (1 : ℝ) := by push_cast; ring
    rwa [hexp, Real.rpow_one] at h2
  have hMA_4m : ((M₂ : ℝ) * (A₂'.card : ℝ)) ^ (4 * m) ≤
      2 ^ (4 * m) * (p : ℝ) ^ (2 * (m : ℝ)) := by
    have h1 := pow_le_pow_left₀ (by positivity) hMA_le (4 * m)
    rw [Real.sqrt_eq_rpow, mul_pow (2 : ℝ), ← Real.rpow_natCast ((p : ℝ) ^ _) (4 * m),
      ← Real.rpow_mul hp_pos.le] at h1
    refine h1.trans_eq ?_
    congr 2; push_cast; ring
  have hcoef : C₁ ^ 2 * 2 ^ (4 * m) ≤ (1 / 2 ^ (4 * m + 4) : ℝ) * (p : ℝ) ^ (72 * α) := by
    have hp2_pos : (0 : ℝ) < 2 ^ (4 * m + 4) := by positivity
    rw [one_div, le_inv_mul_iff₀ hp2_pos]
    have hsplit : (2 : ℝ) ^ (4 * m + 4) * (C₁ ^ 2 * 2 ^ (4 * m)) =
        C₁ ^ 2 * (2 : ℝ) ^ (8 * m + 4) := by
      calc (2 : ℝ) ^ (4 * m + 4) * (C₁ ^ 2 * 2 ^ (4 * m))
          = C₁ ^ 2 * ((2 : ℝ) ^ (4 * m + 4) * 2 ^ (4 * m)) := by ring
        _ = C₁ ^ 2 * (2 : ℝ) ^ (8 * m + 4) := by rw [← pow_add]; congr 2; omega
    linarith
  have hpow4 : ((M₂ : ℝ) ^ m *
        ∑ y ∈ B - B, ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
          (reciprocalDiffCount a₁ A₂' k ξ : ℝ) *
            ‖∑ x ∈ B + B, (ZMod.stdAddChar ((4 : ZMod p)⁻¹ * x * (y * ξ)) : ℂ)‖) ^ 4 ≤
      ((1 / 2 ^ (m + 1) : ℝ) * (B.card : ℝ) ^ 2 * (p : ℝ) ^ E_exp) ^ 4 := by
    rw [mul_pow, ← pow_mul, mul_comm m 4]
    have h8k : (A₂'.card : ℝ) ^ (8 * k) = (A₂'.card : ℝ) ^ (4 * m) := by congr 1; omega
    have hB_prod : ((B + B).card : ℝ) ^ 3 * ((B - B).card : ℝ) ^ 3 * (p : ℝ) ≤
        (B.card : ℝ) ^ 8 * (p : ℝ) ^ (264 * α) := by
      calc _ ≤ ((p : ℝ) ^ (56 * α) * (B.card : ℝ)) ^ 3 *
              ((p : ℝ) ^ (28 * α) * (B.card : ℝ)) ^ 3 * ((B.card : ℝ) ^ 2 * (p : ℝ) ^ (12 * α)) :=
            mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hBB_plus 3)
              (pow_le_pow_left₀ (by positivity) hBB_le 3) (by positivity) (by positivity))
              hp_le_B2 hp_pos.le (by positivity)
        _ = (B.card : ℝ) ^ 8 *
              (((p : ℝ) ^ (56 * α)) ^ 3 * ((p : ℝ) ^ (28 * α)) ^ 3 * (p : ℝ) ^ (12 * α)) := by
            ring
        _ = (B.card : ℝ) ^ 8 * (p : ℝ) ^ (264 * α) := by
            rw [← Real.rpow_natCast ((p : ℝ) ^ (56 * α)) 3, ← Real.rpow_mul hp_pos.le,
              ← Real.rpow_natCast ((p : ℝ) ^ (28 * α)) 3, ← Real.rpow_mul hp_pos.le,
              ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
            congr 2; push_cast; ring
    calc (M₂ : ℝ) ^ (4 * m) * (_ ^ 4)
        ≤ (M₂ : ℝ) ^ (4 * m) * (C₁ ^ 2 * (A₂'.card : ℝ) ^ (4 * m) *
            (((B + B).card : ℝ) ^ 3 * ((B - B).card : ℝ) ^ 3 * (p : ℝ)) *
            (p : ℝ) ^ (-(2 * bourgainExp / 5) * (m : ℝ) * γ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [h8k] at hn4
          refine hn4.trans ?_
          have hrw : C₁ ^ 2 * (A₂'.card : ℝ) ^ (4 * m) * ((B + B).card : ℝ) ^ 3 *
                ((B - B).card : ℝ) ^ 3 * (p : ℝ) =
              C₁ ^ 2 * (A₂'.card : ℝ) ^ (4 * m) *
                (((B + B).card : ℝ) ^ 3 * ((B - B).card : ℝ) ^ 3 * (p : ℝ)) := by ring
          rw [hrw]
          exact mul_le_mul_of_nonneg_left hbr_pow (by positivity)
      _ = C₁ ^ 2 * ((M₂ : ℝ) * (A₂'.card : ℝ)) ^ (4 * m) *
            (((B + B).card : ℝ) ^ 3 * ((B - B).card : ℝ) ^ 3 * (p : ℝ)) *
            (p : ℝ) ^ (-(2 * bourgainExp / 5) * (m : ℝ) * γ) := by
          rw [mul_pow]; ring
      _ ≤ C₁ ^ 2 * (2 ^ (4 * m) * (p : ℝ) ^ (2 * (m : ℝ))) *
            ((B.card : ℝ) ^ 8 * (p : ℝ) ^ (264 * α)) *
            (p : ℝ) ^ (-(2 * bourgainExp / 5) * (m : ℝ) * γ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hMA_4m (by positivity)) hB_prod
              (by positivity) (by positivity)) (by positivity)
      _ = (C₁ ^ 2 * 2 ^ (4 * m)) * (B.card : ℝ) ^ 8 *
            ((p : ℝ) ^ (2 * (m : ℝ)) * (p : ℝ) ^ (264 * α) *
              (p : ℝ) ^ (-(2 * bourgainExp / 5) * (m : ℝ) * γ)) := by ring
      _ ≤ ((1 / 2 ^ (4 * m + 4) : ℝ) * (p : ℝ) ^ (72 * α)) * (B.card : ℝ) ^ 8 *
            ((p : ℝ) ^ (2 * (m : ℝ)) * (p : ℝ) ^ (264 * α) *
              (p : ℝ) ^ (-(2 * bourgainExp / 5) * (m : ℝ) * γ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity))
            (by positivity)
      _ = (1 / 2 ^ (4 * m + 4) : ℝ) * (B.card : ℝ) ^ 8 *
            ((p : ℝ) ^ (72 * α) * (p : ℝ) ^ (2 * (m : ℝ)) * (p : ℝ) ^ (264 * α) *
              (p : ℝ) ^ (-(2 * bourgainExp / 5) * (m : ℝ) * γ)) := by ring
      _ = ((1 / 2 ^ (m + 1) : ℝ) * (B.card : ℝ) ^ 2 * (p : ℝ) ^ E_exp) ^ 4 := by
          have h2pow : (1 / 2 ^ (m + 1) : ℝ) ^ 4 = 1 / 2 ^ (4 * m + 4) := by
            rw [div_pow, one_pow, ← pow_mul]; congr 2; omega
          have hexp_eq : 72 * α + 2 * (m : ℝ) + 264 * α +
              -(2 * bourgainExp / 5) * (m : ℝ) * γ = E_exp * (4 : ℕ) := by
            change _ = ((m : ℝ) / 2 - (bourgainExp / 10) * (m : ℝ) * γ + 84 * α) * (4 : ℕ)
            push_cast; ring
          rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos,
            mul_pow, mul_pow, h2pow, ← pow_mul,
            ← Real.rpow_natCast ((p : ℝ) ^ E_exp) 4, ← Real.rpow_mul hp_pos.le, hexp_eq]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp hpow4

/-- **High-Moment Trilinear Quadratic-Phase Dispersion Bound (General Bounded Weights)**:
for any positive even integer `m`, `0 < α < 1 / 100`, and `0 < γ ≤ 1 / (3 * m)`, there exists an
explicit prime threshold `p₀` such that for every prime `p ≥ p₀`, every reciprocally
`m`-dissociative `A ⊆ ZMod p`, every `a₁ ∈ A`, every `A₂ ⊆ A` with `|A₂| ≥ p^(γ / 2)`, every
`Ω₂ ⊆ ZMod p × ZMod p` and `M₂ : ℕ` with `|Ω₂(a₂)| ≤ M₂` on `A₂` and `|A₂| * M₂ ≤ 2 √p`, every
`ψ : ZMod p → ZMod p → ℂ` with `‖ψ a₁ a₂‖ ≤ 1` for `a₂ ∈ A₂ \ {a₁}`, and every `B ⊆ ZMod p` with
`p^(1/2 - 6α) ≤ |B| ≤ √p` and `|B - B| ≤ p^(28α) |B|`,
`‖weightedQuadPhaseTrilinearSum ψ Ω₂ a₁ A₂ B‖ ≤ |B| * p^(1 / 2 - dispersionExp α γ m)`. -/
theorem exists_weightedQuadPhaseTrilinearSum_bound {m : ℕ} (hm_pos : 1 ≤ m) (hm_even : Even m)
    {α γ : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1 / 100)
    (hγ_pos : 0 < γ) (hγ_le_m : γ ≤ 1 / (3 * (m : ℝ))) :
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ (ψ : ZMod p → ZMod p → ℂ) (Ω₂ : Finset (ZMod p × ZMod p))
        (A A₂ B : Finset (ZMod p)) (a₁ : ZMod p) (M₂ : ℕ),
        (∀ a₂ ∈ A₂.erase a₁, ‖ψ a₁ a₂‖ ≤ 1) →
        IsReciprocalDissociative A m →
        a₁ ∈ A →
        A₂ ⊆ A →
        (p : ℝ) ^ (γ / 2) ≤ (A₂.card : ℝ) →
        (∀ a₂ ∈ A₂, (paramSlice Ω₂ a₂).card ≤ M₂) →
        (A₂.card : ℝ) * (M₂ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) →
        (p : ℝ) ^ (1 / 2 - 6 * α) ≤ (B.card : ℝ) →
        (B.card : ℝ) ≤ Real.sqrt (p : ℝ) →
        ((B - B).card : ℝ) ≤ (p : ℝ) ^ (28 * α) * (B.card : ℝ) →
        ‖weightedQuadPhaseTrilinearSum ψ Ω₂ a₁ A₂ B‖ ≤
          (B.card : ℝ) * (p : ℝ) ^ (1 / 2 - dispersionExp α γ m) := by
  obtain ⟨k, hk_eq⟩ := even_iff_two_dvd.mp hm_even
  obtain ⟨C₁, hC₁_pos, hcor_all⟩ := exists_probMeasure_indicator_conv_l2_bound
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hmγ_le : (m : ℝ) * γ ≤ 1 / 3 :=
    (mul_le_mul_of_nonneg_left hγ_le_m hmR_pos.le).trans_eq (by field_simp [hmR_pos.ne'])
  let P₁ : ℕ := ⌈(2 : ℝ) ^ (1 / (γ / 2))⌉₊
  let P₂ : ℕ := ⌈(3 * Real.sqrt ((m.factorial : ℝ) * 2 ^ m)) ^ (1 / ((m : ℝ) * γ / 20))⌉₊
  let P₃ : ℕ := ⌈(3 : ℝ) ^ (1 / (13 / 300 : ℝ))⌉₊
  let P₄ : ℕ := ⌈((2 : ℝ) ^ (2 * m + k + 1) * (k.factorial : ℝ)) ^ (1 / (7 * (m : ℝ) * γ / 30))⌉₊
  let P₅ : ℕ := ⌈(C₁ ^ 2 * (2 : ℝ) ^ (8 * m + 4)) ^ (1 / (72 * α))⌉₊
  refine ⟨max 3 (max P₁ (max P₂ (max P₃ (max P₄ P₅)))), ?_⟩
  intro p _ hp_ge ψ Ω₂ A A₂ B a₁ M₂ hψ hdiss ha₁ hA₂_sub hA₂_ge hslice hbal hB_ge hB_le hBB_le
  have hp3 : 3 ≤ p := (le_max_left _ _).trans hp_ge
  have hp2 : p ≠ 2 := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_rpow_ge : ∀ {C e : ℝ}, 0 ≤ C → 0 < e → ⌈C ^ (1 / e)⌉₊ ≤ p → C ≤ (p : ℝ) ^ e := by
    intro C e hC he hceil
    have hpR : C ^ (1 / e) ≤ (p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have h1 := Real.rpow_le_rpow (by positivity) hpR he.le
    rwa [← Real.rpow_mul hC, one_div_mul_cancel he.ne', Real.rpow_one] at h1
  have hp_γ2 : (2 : ℝ) ≤ (p : ℝ) ^ (γ / 2) :=
    hp_rpow_ge (by positivity) (by positivity)
      (((le_max_left _ _).trans (le_max_right _ _)).trans hp_ge)
  have hp_lam : 3 * Real.sqrt ((m.factorial : ℝ) * 2 ^ m) ≤ (p : ℝ) ^ ((m : ℝ) * γ / 20) :=
    hp_rpow_ge (by positivity) (by positivity)
      (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hp_ge)
  have hp_small : (3 : ℝ) ≤ (p : ℝ) ^ (13 / 300 : ℝ) :=
    hp_rpow_ge (by positivity) (by positivity) (((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hp_ge)
  have hp_t1 : (2 : ℝ) ^ (2 * m + k + 1) * (k.factorial : ℝ) ≤
      (p : ℝ) ^ (7 * (m : ℝ) * γ / 30) :=
    hp_rpow_ge (by positivity) (by positivity) (((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hp_ge)
  have hp_t2 : C₁ ^ 2 * (2 : ℝ) ^ (8 * m + 4) ≤ (p : ℝ) ^ (72 * α) :=
    hp_rpow_ge (by positivity) (by positivity) (((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hp_ge)
  let A₂' : Finset (ZMod p) := A₂.erase a₁
  have hA₂'_ge : (1 / 2 : ℝ) * (p : ℝ) ^ (γ / 2) ≤ (A₂'.card : ℝ) := by
    have hcard_er : (A₂.card : ℝ) - 1 ≤ (A₂'.card : ℝ) := by
      by_cases hmem : a₁ ∈ A₂
      · have hcast : (A₂'.card : ℝ) + 1 = (A₂.card : ℝ) :=
          by exact_mod_cast Finset.card_erase_add_one hmem
        linarith
      · rw [show A₂' = A₂ from Finset.erase_eq_of_notMem hmem]; linarith
    linarith
  have hA₂'_ne : A₂'.Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hA₂'_ge))
  have hB_ne : B.Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hB_ge))
  have hBB_plus : ((B + B).card : ℝ) ≤ (p : ℝ) ^ (56 * α) * (B.card : ℝ) := by
    have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
    calc ((B + B).card : ℝ) ≤ ((B - B).card : ℝ) ^ 2 / (B.card : ℝ) :=
          PaperLib.card_add_self_le_sq_card_sub_div hB_ne
      _ ≤ ((p : ℝ) ^ (28 * α) * (B.card : ℝ)) ^ 2 / (B.card : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hBB_le 2) hB_pos.le
      _ = ((p : ℝ) ^ (28 * α)) ^ 2 * (B.card : ℝ) := by field_simp [hB_pos.ne']
      _ = (p : ℝ) ^ (56 * α) * (B.card : ℝ) := by
          rw [← Real.rpow_natCast ((p : ℝ) ^ (28 * α)) 2, ← Real.rpow_mul hp_pos.le]
          congr 2; ring
  have hMA_le : (M₂ : ℝ) * (A₂'.card : ℝ) ≤ 2 * Real.sqrt (p : ℝ) :=
    (mul_comm (M₂ : ℝ) _).trans_le ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset a₁ A₂)))
      (Nat.cast_nonneg _)).trans hbal)
  have hcs := cs_trilinear_to_bilinear hp2 ψ Ω₂ a₁ A₂ B hm_pos hψ hslice hbal
  have hmom := moment_sum_le_reciprocalDiff Ω₂ a₁ A₂' B
    (k := k) (fun a₂ ha₂ ↦ hslice a₂ (Finset.erase_subset a₁ A₂ ha₂))
  rw [← hk_eq] at hmom
  have hdiss2k : IsReciprocalDissociative A (2 * k) := hk_eq ▸ hdiss
  have hA₂'_sub : A₂' ⊆ A.erase a₁ := Finset.erase_subset_erase a₁ hA₂_sub
  let E_exp : ℝ := (m : ℝ) / 2 - (bourgainExp / 10) * (m : ℝ) * γ + 84 * α
  have hsum_m : (∑ y ∈ B - B, ∑ x ∈ B + B, ‖shiftedDiffSum p Ω₂ a₁ A₂' x y‖ ^ m) ≤
      (1 / 2 ^ m : ℝ) * (B.card : ℝ) ^ 2 * (p : ℝ) ^ E_exp := by
    rw [mul_add] at hmom
    have ht1 := zero_fiber_term_le hk_eq hdiss2k ha₁ hA₂'_sub hA₂'_ge hMA_le hBB_le hBB_plus hp_t1
    have ht2 := nonzero_fiber_term_le hp2 hk_eq hα_lt hmγ_le hC₁_pos (hcor_all p) hdiss2k ha₁
      hA₂'_sub hA₂'_ne hA₂'_ge hMA_le hB_ge hB_le hBB_le hBB_plus hp_lam hp_small hp_t2
    refine hmom.trans ((add_le_add ht1 ht2).trans_eq ?_)
    dsimp only [E_exp]
    have hhalf : (1 / 2 ^ (m + 1) : ℝ) + 1 / 2 ^ (m + 1) = 1 / 2 ^ m := by rw [pow_succ]; ring
    rw [← add_mul, ← add_mul, hhalf]
  have hpow2m : ‖weightedQuadPhaseTrilinearSum ψ Ω₂ a₁ A₂ B‖ ^ (2 * m) ≤
      ((B.card : ℝ) * (p : ℝ) ^ (1 / 2 - dispersionExp α γ m)) ^ (2 * m) := by
    calc _ ≤ (2 * Real.sqrt (p : ℝ)) ^ m * (B.card : ℝ) ^ (2 * m - 2) *
            ((1 / 2 ^ m : ℝ) * (B.card : ℝ) ^ 2 * (p : ℝ) ^ E_exp) :=
          hcs.trans (mul_le_mul_of_nonneg_left hsum_m (by positivity))
      _ = (B.card : ℝ) ^ (2 * m) * ((Real.sqrt (p : ℝ)) ^ m * (p : ℝ) ^ E_exp) := by
          have hb_exp : (B.card : ℝ) ^ (2 * m - 2) * (B.card : ℝ) ^ 2 = (B.card : ℝ) ^ (2 * m) := by
            rw [← pow_add]; congr 1; omega
          have h2m : (2 : ℝ) ^ m * (1 / 2 ^ m : ℝ) = 1 := mul_one_div_cancel (by positivity)
          rw [mul_pow]
          calc ((2 : ℝ) ^ m * (Real.sqrt (p : ℝ)) ^ m) * (B.card : ℝ) ^ (2 * m - 2) *
                ((1 / 2 ^ m : ℝ) * (B.card : ℝ) ^ 2 * (p : ℝ) ^ E_exp)
              = ((2 : ℝ) ^ m * (1 / 2 ^ m : ℝ)) *
                  ((B.card : ℝ) ^ (2 * m - 2) * (B.card : ℝ) ^ 2) *
                  ((Real.sqrt (p : ℝ)) ^ m * (p : ℝ) ^ E_exp) := by ring
            _ = _ := by rw [h2m, one_mul, hb_exp]
      _ = ((B.card : ℝ) * (p : ℝ) ^ (1 / 2 - dispersionExp α γ m)) ^ (2 * m) := by
          rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((p : ℝ) ^ (1 / 2 : ℝ)) m,
            ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos,
            ← Real.rpow_natCast ((p : ℝ) ^ _) (2 * m), ← Real.rpow_mul hp_pos.le]
          congr 2
          dsimp [E_exp, dispersionExp]; push_cast; field_simp [hmR_pos.ne']; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by omega : 2 * m ≠ 0)).mp hpow2m

/-- **High-Moment Trilinear Quadratic-Phase Dispersion Bound (Legendre Weight)**:
specialization of `exists_weightedQuadPhaseTrilinearSum_bound` to the quadratic character
`(a₁ - a₂ | p)`. -/
theorem exists_quadPhaseTrilinearSum_bound {m : ℕ} (hm_pos : 1 ≤ m) (hm_even : Even m)
    {α γ : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1 / 100)
    (hγ_pos : 0 < γ) (hγ_le_m : γ ≤ 1 / (3 * (m : ℝ))) :
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ (Ω₂ : Finset (ZMod p × ZMod p))
        (A A₂ B : Finset (ZMod p)) (a₁ : ZMod p) (M₂ : ℕ),
        IsReciprocalDissociative A m →
        a₁ ∈ A →
        A₂ ⊆ A →
        (p : ℝ) ^ (γ / 2) ≤ (A₂.card : ℝ) →
        (∀ a₂ ∈ A₂, (paramSlice Ω₂ a₂).card ≤ M₂) →
        (A₂.card : ℝ) * (M₂ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) →
        (p : ℝ) ^ (1 / 2 - 6 * α) ≤ (B.card : ℝ) →
        (B.card : ℝ) ≤ Real.sqrt (p : ℝ) →
        ((B - B).card : ℝ) ≤ (p : ℝ) ^ (28 * α) * (B.card : ℝ) →
        ‖quadPhaseTrilinearSum Ω₂ a₁ A₂ B‖ ≤
          (B.card : ℝ) * (p : ℝ) ^ (1 / 2 - dispersionExp α γ m) := by
  obtain ⟨p₀, hp₀⟩ := exists_weightedQuadPhaseTrilinearSum_bound hm_pos hm_even
    hα_pos hα_lt hγ_pos hγ_le_m
  refine ⟨p₀, fun p _ hp Ω₂ A A₂ B a₁ M₂ hd ha₁ hA₂_sub hA₂_ge hsl hbal hBg hBl hBB ↦ ?_⟩
  rw [quadPhaseTrilinearSum_eq_weighted]
  refine hp₀ p hp _ Ω₂ A A₂ B a₁ M₂ (fun a₂ ha₂ ↦ ?_) hd ha₁ hA₂_sub hA₂_ge hsl hbal hBg hBl hBB
  have hne : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase ha₂))
  rcases quadraticChar_dichotomy hne with h1 | hm1
  · simp [h1]
  · simp [hm1]

/-- Concrete non-vacuity witness on `ZMod 5` verifying slice membership and dispersion-exponent
evaluation. -/
theorem quadraticDispersion_witness :
    (1 : ZMod 5) ∈ paramSlice ({((0 : ZMod 5), (1 : ZMod 5))} : Finset (ZMod 5 × ZMod 5)) 0 ∧
      dispersionExp (1 / 200) (1 / 200) 600000 = bourgainExp / 4000 - 42 / 120000000 := by
  refine ⟨by simp, ?_⟩
  rw [dispersionExp]
  ring

end MainDispersionTheorems

end FlatExponentialSum
