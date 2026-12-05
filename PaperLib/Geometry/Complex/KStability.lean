module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Donaldson–Futaki Invariant, Graded Weight Asymptotics, and K-Stability

Numerical, combinatorial, and asymptotic foundations of polarized and conical K-stability in
`PaperLib.Geometry.Complex.KStability` on finitely supported integer weight multiplicities
`ℤ →₀ ℕ` and asymptotic triples in `ℝ × ℝ × ℝ`.

## Main definitions

- `PaperLib.AlgebraicGeometry.weightSectionDim`, `PaperLib.AlgebraicGeometry.weightTotal`,
  `PaperLib.AlgebraicGeometry.weightCenteredL1`: total section dimension $N(W)$, total
  $\mathbb{C}^\times$-weight $\Omega(W)$, and centered $L^1$ weight deviation $\Lambda_1(W)$.
- `PaperLib.AlgebraicGeometry.shiftWeightMap`, `PaperLib.AlgebraicGeometry.invertWeightMap`:
  character-linear weight shifts $w \mapsto w + c m$ and weight inversion $w \mapsto -w$.
- `PaperLib.AlgebraicGeometry.HasEquivariantWeightAsymptotics`: two-term equivariant
  Hilbert–Samuel and centered $L^1$-norm asymptotic expansion.
- `PaperLib.AlgebraicGeometry.donaldsonFutakiInvariant`,
  `PaperLib.AlgebraicGeometry.logDonaldsonFutakiInvariant`: normalized algebraic and conical log
  Donaldson–Futaki invariants.
- `PaperLib.AlgebraicGeometry.IsKSemistableOn`, `PaperLib.AlgebraicGeometry.IsKStableOn`,
  `PaperLib.AlgebraicGeometry.IsUniformlyKStableOn`: polarized K-stability hierarchy on families
  of asymptotic triples.
- `PaperLib.AlgebraicGeometry.p1AnticanonicalWeights`,
  `PaperLib.AlgebraicGeometry.p1AnticanonicalTriples`,
  `PaperLib.AlgebraicGeometry.twoStepWeights`, `PaperLib.AlgebraicGeometry.twoStepTriples`,
  `PaperLib.AlgebraicGeometry.nonUniformKStableTriples`: explicit weight spectra and separation
  families.

## Main results

- `PaperLib.AlgebraicGeometry.HasEquivariantWeightAsymptotics.unique`,
  `PaperLib.AlgebraicGeometry.HasEquivariantWeightAsymptotics.l1Norm_nonneg`: uniqueness of
  $(b_0, b_1, \nu_1)$ and nonnegativity $\nu_1 \ge 0$.
- `PaperLib.AlgebraicGeometry.HasEquivariantWeightAsymptotics.shiftWeightMap`,
  `PaperLib.AlgebraicGeometry.donaldsonFutakiInvariant_shift`,
  `PaperLib.AlgebraicGeometry.HasEquivariantWeightAsymptotics.invertWeightMap`,
  `PaperLib.AlgebraicGeometry.donaldsonFutakiInvariant_neg`: exact behavior under character shifts
  and weight inversion.
- `PaperLib.AlgebraicGeometry.donaldsonFutakiInvariant_lt_zero_of_log_nonpos`,
  `PaperLib.AlgebraicGeometry.logDonaldsonFutakiInvariant_pos_of_Ioo`: conical log destabilization
  and cone-angle interpolation.
- `PaperLib.AlgebraicGeometry.IsUniformlyKStableOn.isKStableOn`,
  `PaperLib.AlgebraicGeometry.IsKStableOn.isKSemistableOn`,
  `PaperLib.AlgebraicGeometry.IsKSemistableOn.donaldsonFutakiInvariant_eq_zero_of_neg_mem`,
  `PaperLib.AlgebraicGeometry.IsKStableOn.l1Norm_eq_zero_of_neg_mem`: stability hierarchy and
  inversion vanishing.
- `PaperLib.AlgebraicGeometry.hasEquivariantWeightAsymptotics_p1AnticanonicalWeights`,
  `PaperLib.AlgebraicGeometry.isKSemistableOn_p1AnticanonicalTriples`,
  `PaperLib.AlgebraicGeometry.not_isKStableOn_p1AnticanonicalTriples`,
  `PaperLib.AlgebraicGeometry.isUniformlyKStableOn_twoStepTriples`,
  `PaperLib.AlgebraicGeometry.isKStableOn_and_not_isUniformlyKStableOn_nonUniform`: explicit
  spectrum of $(\mathbb{CP}^1, \mathcal{O}(2))$ and separation of K-stability notions.

## References

- S. K. Donaldson, *Scalar curvature and stability of toric varieties*,
  J. Differential Geom. 62 (2002), 289–349, doi:10.4310/jdg/1090950195.
- G. Tian, *Kähler–Einstein metrics with positive scalar curvature*,
  Invent. Math. 130 (1997), 1–37, doi:10.1007/s002220050176.
- S. Boucksom, T. Hisamoto, and M. Jonsson, *Uniform K-stability, Duistermaat–Heckman measures
  and singularities of pairs*, Ann. Inst. Fourier 67 (2017), 743–841, doi:10.5802/aif.3096.
- K. Fujita, *A valuative criterion for uniform K-stability of $\mathbb{Q}$-Fano varieties*,
  J. Reine Angew. Math. 751 (2019), 309–338, doi:10.1515/crelle-2016-0055.
- G. Székelyhidi, *An Introduction to Extremal Kähler Metrics*,
  Graduate Studies in Mathematics 152, AMS, 2014, doi:10.1090/gsm/152.
-/

public section

namespace PaperLib.AlgebraicGeometry

section WeightFunctionals

/-- Total section dimension $N(W) = \sum_{w \in \mathbb{Z}} W(w)$ of `W : ℤ →₀ ℕ`. -/
def weightSectionDim (W : ℤ →₀ ℕ) : ℕ := W.sum fun _ d ↦ d

/-- Explicit sum formula for `PaperLib.AlgebraicGeometry.weightSectionDim`. -/
theorem weightSectionDim_def (W : ℤ →₀ ℕ) : weightSectionDim W = W.sum fun _ d ↦ d := by rfl

/-- The zero weight configuration has total section dimension `0`. -/
@[simp, grind =] theorem weightSectionDim_zero : weightSectionDim 0 = 0 := by
  simp [weightSectionDim_def]

/-- A single-weight configuration `Finsupp.single w d` has total section dimension `d`. -/
@[simp, grind =] theorem weightSectionDim_single (w : ℤ) (d : ℕ) :
    weightSectionDim (Finsupp.single w d) = d := by simp [weightSectionDim_def]

/-- Total section dimension is additive in the weight configuration. -/
@[simp, grind =] theorem weightSectionDim_add (W₁ W₂ : ℤ →₀ ℕ) :
    weightSectionDim (W₁ + W₂) = weightSectionDim W₁ + weightSectionDim W₂ :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Total section dimension commutes with finite sums of weight configurations. -/
theorem weightSectionDim_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ →₀ ℕ) :
    weightSectionDim (∑ i ∈ s, f i) = ∑ i ∈ s, weightSectionDim (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, weightSectionDim_add, ih]

/-- Total section dimension vanishes if and only if the weight configuration is `0`. -/
@[simp, grind =] theorem weightSectionDim_eq_zero_iff (W : ℤ →₀ ℕ) :
    weightSectionDim W = 0 ↔ W = 0 := by
  rw [weightSectionDim_def, Finsupp.sum, Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ Finsupp.support_eq_empty.mp (Finset.eq_empty_iff_forall_notMem.mpr ?_),
    fun h ↦ by simp [h]⟩
  exact fun w hw ↦ Finsupp.mem_support_iff.mp hw (h w hw)

/-- Total $\mathbb{C}^\times$-weight $\Omega(W) = \sum_{w \in \mathbb{Z}} w\,W(w)$ of `W`. -/
def weightTotal (W : ℤ →₀ ℕ) : ℤ := W.sum fun w d ↦ w * (d : ℤ)

/-- Explicit sum formula for `PaperLib.AlgebraicGeometry.weightTotal`. -/
theorem weightTotal_def (W : ℤ →₀ ℕ) : weightTotal W = W.sum fun w d ↦ w * (d : ℤ) := by rfl

/-- The zero weight configuration has total weight `0`. -/
@[simp, grind =] theorem weightTotal_zero : weightTotal 0 = 0 := by simp [weightTotal_def]

/-- A single-weight configuration `Finsupp.single w d` has total weight `w * d`. -/
@[simp, grind =] theorem weightTotal_single (w : ℤ) (d : ℕ) :
    weightTotal (Finsupp.single w d) = w * (d : ℤ) := by
  rw [weightTotal_def, Finsupp.sum_single_index (mul_zero _)]

/-- Total weight is additive in the weight configuration. -/
@[simp, grind =] theorem weightTotal_add (W₁ W₂ : ℤ →₀ ℕ) :
    weightTotal (W₁ + W₂) = weightTotal W₁ + weightTotal W₂ :=
  Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ by push_cast; ring)

/-- Total weight commutes with finite sums of weight configurations. -/
theorem weightTotal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ →₀ ℕ) :
    weightTotal (∑ i ∈ s, f i) = ∑ i ∈ s, weightTotal (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, weightTotal_add, ih]

/-- Centered $L^1$ weight deviation
$\Lambda_1(W) = \sum_{w \in \mathbb{Z}} \lvert w\,N(W) - \Omega(W) \rvert\,W(w)$ of `W : ℤ →₀ ℕ`. -/
def weightCenteredL1 (W : ℤ →₀ ℕ) : ℕ :=
  W.sum fun w d ↦ (w * (weightSectionDim W : ℤ) - weightTotal W).natAbs * d

/-- Explicit sum formula for `PaperLib.AlgebraicGeometry.weightCenteredL1`. -/
theorem weightCenteredL1_def (W : ℤ →₀ ℕ) :
    weightCenteredL1 W =
      W.sum fun w d ↦ (w * (weightSectionDim W : ℤ) - weightTotal W).natAbs * d := by rfl

/-- The zero weight configuration has centered $L^1$ deviation `0`. -/
@[simp, grind =] theorem weightCenteredL1_zero : weightCenteredL1 0 = 0 := by
  simp [weightCenteredL1_def]

/-- Any single-weight configuration has centered $L^1$ deviation `0`. -/
@[simp, grind =] theorem weightCenteredL1_single (w : ℤ) (d : ℕ) :
    weightCenteredL1 (Finsupp.single w d) = 0 := by
  rw [weightCenteredL1_def, weightSectionDim_single, weightTotal_single,
    Finsupp.sum_single_index (by simp)]; simp

/-- Centered $L^1$ deviation vanishes iff every active weight satisfies $w\,N(W) = \Omega(W)$. -/
theorem weightCenteredL1_eq_zero_iff (W : ℤ →₀ ℕ) :
    weightCenteredL1 W = 0 ↔ ∀ w ∈ W.support, w * (weightSectionDim W : ℤ) = weightTotal W := by
  rw [weightCenteredL1_def, Finsupp.sum, Finset.sum_eq_zero_iff]
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ by rw [h w hw, sub_self, Int.natAbs_zero, zero_mul]⟩
  have habs : (w * (weightSectionDim W : ℤ) - weightTotal W).natAbs = 0 :=
    (Nat.mul_eq_zero.mp (h w hw)).resolve_right (Finsupp.mem_support_iff.mp hw)
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp habs)

/-- Character-linear shift $w \mapsto w + c m$ at tensor power $m$ on `ℤ →₀ ℕ`. -/
noncomputable def shiftWeightMap (c : ℤ) (m : ℕ) (W : ℤ →₀ ℕ) : ℤ →₀ ℕ :=
  W.mapDomain (· + c * (m : ℤ))

/-- Explicit `Finsupp.mapDomain` formula for `PaperLib.AlgebraicGeometry.shiftWeightMap`. -/
theorem shiftWeightMap_def (c : ℤ) (m : ℕ) (W : ℤ →₀ ℕ) :
    shiftWeightMap c m W = W.mapDomain (· + c * (m : ℤ)) := by rfl

/-- Shifting the zero weight configuration gives `0`. -/
@[simp, grind =] theorem shiftWeightMap_zero (c : ℤ) (m : ℕ) : shiftWeightMap c m 0 = 0 := by
  simp [shiftWeightMap_def]

/-- Shifting with character slope `c = 0` leaves `W` unchanged. -/
@[simp, grind =] theorem shiftWeightMap_zero_left (m : ℕ) (W : ℤ →₀ ℕ) :
    shiftWeightMap 0 m W = W := by simp [shiftWeightMap_def]

/-- Shifting at tensor power `m = 0` leaves `W` unchanged. -/
@[simp, grind =] theorem shiftWeightMap_zero_right (c : ℤ) (W : ℤ →₀ ℕ) :
    shiftWeightMap c 0 W = W := by simp [shiftWeightMap_def]

/-- Character-shifting a single-weight configuration adds `c * m` to its weight. -/
@[simp, grind =] theorem shiftWeightMap_single (c : ℤ) (m : ℕ) (w : ℤ) (d : ℕ) :
    shiftWeightMap c m (Finsupp.single w d) = Finsupp.single (w + c * (m : ℤ)) d := by
  simp [shiftWeightMap_def]

/-- Character-shifting distributes over addition of weight configurations. -/
@[simp, grind =] theorem shiftWeightMap_add (c : ℤ) (m : ℕ) (W₁ W₂ : ℤ →₀ ℕ) :
    shiftWeightMap c m (W₁ + W₂) = shiftWeightMap c m W₁ + shiftWeightMap c m W₂ := by
  simp [shiftWeightMap_def, Finsupp.mapDomain_add]

/-- Composing two character shifts at the same tensor power `m` adds their slopes. -/
@[simp, grind =] theorem shiftWeightMap_shiftWeightMap (c₁ c₂ : ℤ) (m : ℕ) (W : ℤ →₀ ℕ) :
    shiftWeightMap c₂ m (shiftWeightMap c₁ m W) = shiftWeightMap (c₁ + c₂) m W := by
  rw [shiftWeightMap_def, shiftWeightMap_def, shiftWeightMap_def, ← Finsupp.mapDomain_comp]
  congr 1; ext w; simp only [Function.comp_apply]; ring

/-- Character-shifting preserves the total section dimension $N(W)$. -/
@[simp, grind =] theorem weightSectionDim_shiftWeightMap (c : ℤ) (m : ℕ) (W : ℤ →₀ ℕ) :
    weightSectionDim (shiftWeightMap c m W) = weightSectionDim W := by
  rw [weightSectionDim_def, shiftWeightMap_def,
    Finsupp.sum_mapDomain_index_inj (fun _ _ h ↦ add_right_cancel h), ← weightSectionDim_def]

/-- Character-shifting by $c m$ shifts total weight by $\Omega(W) \mapsto \Omega(W) + c m\,N(W)$. -/
@[simp, grind =] theorem weightTotal_shiftWeightMap (c : ℤ) (m : ℕ) (W : ℤ →₀ ℕ) :
    weightTotal (shiftWeightMap c m W) =
      weightTotal W + c * (m : ℤ) * (weightSectionDim W : ℤ) := by
  rw [weightTotal_def, shiftWeightMap_def,
    Finsupp.sum_mapDomain_index_inj (fun _ _ h ↦ add_right_cancel h)]
  have hlin : W.sum (fun w d ↦ (w + c * (m : ℤ)) * (d : ℤ)) =
      W.sum (fun w d ↦ w * (d : ℤ)) + c * (m : ℤ) * (W.sum fun _ d ↦ (d : ℤ)) := by
    simp only [Finsupp.sum, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  rw [hlin, show (W.sum fun _ d ↦ (d : ℤ)) = (weightSectionDim W : ℤ) by
    simp [weightSectionDim_def, Finsupp.sum], ← weightTotal_def]

/-- Character-shifting preserves the centered $L^1$ weight deviation $\Lambda_1(W)$. -/
@[simp, grind =] theorem weightCenteredL1_shiftWeightMap (c : ℤ) (m : ℕ) (W : ℤ →₀ ℕ) :
    weightCenteredL1 (shiftWeightMap c m W) = weightCenteredL1 W := by
  rw [weightCenteredL1_def, weightSectionDim_shiftWeightMap, weightTotal_shiftWeightMap,
    shiftWeightMap_def, Finsupp.sum_mapDomain_index_inj (fun _ _ h ↦ add_right_cancel h),
    weightCenteredL1_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  dsimp only
  rw [show (w + c * (m : ℤ)) * (weightSectionDim W : ℤ) -
    (weightTotal W + c * (m : ℤ) * (weightSectionDim W : ℤ)) =
    w * (weightSectionDim W : ℤ) - weightTotal W by ring]

/-- Weight inversion $w \mapsto -w$ on a finitely supported weight configuration `W : ℤ →₀ ℕ`. -/
noncomputable def invertWeightMap (W : ℤ →₀ ℕ) : ℤ →₀ ℕ := W.mapDomain Neg.neg

/-- Explicit `Finsupp.mapDomain` formula for `PaperLib.AlgebraicGeometry.invertWeightMap`. -/
theorem invertWeightMap_def (W : ℤ →₀ ℕ) : invertWeightMap W = W.mapDomain Neg.neg := by rfl

/-- Inverting the zero weight configuration gives `0`. -/
@[simp, grind =] theorem invertWeightMap_zero : invertWeightMap 0 = 0 := by
  simp [invertWeightMap_def]

/-- Inverting a single-weight configuration negates its weight. -/
@[simp, grind =] theorem invertWeightMap_single (w : ℤ) (d : ℕ) :
    invertWeightMap (Finsupp.single w d) = Finsupp.single (-w) d := by simp [invertWeightMap_def]

/-- Weight inversion distributes over addition of weight configurations. -/
@[simp, grind =] theorem invertWeightMap_add (W₁ W₂ : ℤ →₀ ℕ) :
    invertWeightMap (W₁ + W₂) = invertWeightMap W₁ + invertWeightMap W₂ := by
  simp [invertWeightMap_def, Finsupp.mapDomain_add]

/-- Weight inversion is an involution on `ℤ →₀ ℕ`. -/
@[simp, grind =] theorem invertWeightMap_invertWeightMap (W : ℤ →₀ ℕ) :
    invertWeightMap (invertWeightMap W) = W := by
  rw [invertWeightMap_def, invertWeightMap_def, ← Finsupp.mapDomain_comp,
    show (Neg.neg ∘ Neg.neg : ℤ → ℤ) = id from funext neg_neg, Finsupp.mapDomain_id]

/-- Inverting a character-shifted weight configuration negates character slope $c \mapsto -c$. -/
theorem invertWeightMap_shiftWeightMap (c : ℤ) (m : ℕ) (W : ℤ →₀ ℕ) :
    invertWeightMap (shiftWeightMap c m W) = shiftWeightMap (-c) m (invertWeightMap W) := by
  rw [invertWeightMap_def, shiftWeightMap_def, shiftWeightMap_def, invertWeightMap_def,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1; ext w; simp only [Function.comp_apply]; ring

/-- Weight inversion preserves total section dimension $N(W)$. -/
@[simp, grind =] theorem weightSectionDim_invertWeightMap (W : ℤ →₀ ℕ) :
    weightSectionDim (invertWeightMap W) = weightSectionDim W := by
  rw [weightSectionDim_def, invertWeightMap_def,
    Finsupp.sum_mapDomain_index_inj neg_injective, ← weightSectionDim_def]

/-- Weight inversion negates total weight: $\Omega(\mathrm{inv}\,W) = -\Omega(W)$. -/
@[simp, grind =] theorem weightTotal_invertWeightMap (W : ℤ →₀ ℕ) :
    weightTotal (invertWeightMap W) = -weightTotal W := by
  rw [weightTotal_def, invertWeightMap_def,
    Finsupp.sum_mapDomain_index_inj neg_injective, weightTotal_def]
  simp [Finsupp.sum, Finset.sum_neg_distrib]

/-- Weight inversion preserves centered $L^1$ weight deviation $\Lambda_1(W)$. -/
@[simp, grind =] theorem weightCenteredL1_invertWeightMap (W : ℤ →₀ ℕ) :
    weightCenteredL1 (invertWeightMap W) = weightCenteredL1 W := by
  rw [weightCenteredL1_def, weightSectionDim_invertWeightMap, weightTotal_invertWeightMap,
    invertWeightMap_def, Finsupp.sum_mapDomain_index_inj neg_injective, weightCenteredL1_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  dsimp only
  rw [show -w * (weightSectionDim W : ℤ) - -weightTotal W =
    -(w * (weightSectionDim W : ℤ) - weightTotal W) by ring, Int.natAbs_neg]

end WeightFunctionals

section EquivariantWeightAsymptotics

/-- Two-term equivariant Hilbert–Samuel and centered $L^1$-norm asymptotic expansion for a graded
weight sequence $W_\bullet : \mathbb{N} \to (\mathbb{Z} \to_0 \mathbb{N})$ of complex dimension
$n \ge 1$ relative to $(a_0, a_1)$ with $a_0 > 0$. -/
def HasEquivariantWeightAsymptotics (n : ℕ) (a₀ a₁ : ℝ) (W : ℕ → (ℤ →₀ ℕ))
    (b₀ b₁ ν₁ : ℝ) : Prop :=
  1 ≤ n ∧ 0 < a₀ ∧ ∃ C_N ≥ (0 : ℝ), ∃ C_Ω ≥ (0 : ℝ), ∃ C_Λ ≥ (0 : ℝ), ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∀ m : ℕ, m₀ ≤ m →
      (m : ℝ) * |(weightSectionDim (W m) : ℝ) - (a₀ * (m : ℝ) ^ n + a₁ * (m : ℝ) ^ (n - 1))| ≤
        C_N * (m : ℝ) ^ (n - 1) ∧
      |(weightTotal (W m) : ℝ) - (b₀ * (m : ℝ) ^ (n + 1) + b₁ * (m : ℝ) ^ n)| ≤
        C_Ω * (m : ℝ) ^ (n - 1) ∧
      |(weightCenteredL1 (W m) : ℝ) - ν₁ * a₀ ^ 2 * (m : ℝ) ^ (2 * n + 1)| ≤
        C_Λ * (m : ℝ) ^ (2 * n)

/-- Unfolding characterization of `PaperLib.AlgebraicGeometry.HasEquivariantWeightAsymptotics`. -/
theorem hasEquivariantWeightAsymptotics_iff {n : ℕ} {a₀ a₁ : ℝ}
    {W : ℕ → (ℤ →₀ ℕ)} {b₀ b₁ ν₁ : ℝ} :
    HasEquivariantWeightAsymptotics n a₀ a₁ W b₀ b₁ ν₁ ↔
      1 ≤ n ∧ 0 < a₀ ∧ ∃ C_N ≥ (0 : ℝ), ∃ C_Ω ≥ (0 : ℝ), ∃ C_Λ ≥ (0 : ℝ), ∃ m₀ : ℕ, 1 ≤ m₀ ∧
        ∀ m : ℕ, m₀ ≤ m →
          (m : ℝ) * |(weightSectionDim (W m) : ℝ) - (a₀ * (m : ℝ) ^ n + a₁ * (m : ℝ) ^ (n - 1))| ≤
            C_N * (m : ℝ) ^ (n - 1) ∧
          |(weightTotal (W m) : ℝ) - (b₀ * (m : ℝ) ^ (n + 1) + b₁ * (m : ℝ) ^ n)| ≤
            C_Ω * (m : ℝ) ^ (n - 1) ∧
          |(weightCenteredL1 (W m) : ℝ) - ν₁ * a₀ ^ 2 * (m : ℝ) ^ (2 * n + 1)| ≤
            C_Λ * (m : ℝ) ^ (2 * n) := by rfl

private lemma nonpos_of_eventually_mul_nat_le {c K : ℝ} {m₀ : ℕ}
    (hc : ∀ m : ℕ, m₀ ≤ m → c * (m : ℝ) ≤ K) : c ≤ 0 := by
  by_contra hlt; push Not at hlt
  obtain ⟨M, hM⟩ := exists_nat_gt ((max K 0 + 1) / c)
  let m := max m₀ (M + 1)
  have h3 : c * (M : ℝ) < c * (m : ℝ) :=
    mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (Nat.lt_of_succ_le (le_max_right _ _))) hlt
  linarith [hc m (le_max_left _ _), (div_lt_iff₀ hlt).mp hM, le_max_left K 0]

private lemma eq_zero_of_eventually_abs_mul_nat_le {c K : ℝ} {m₀ : ℕ}
    (hc : ∀ m : ℕ, m₀ ≤ m → |c| * (m : ℝ) ≤ K) : c = 0 :=
  abs_nonpos_iff.mp (nonpos_of_eventually_mul_nat_le hc)

section AsymptoticProps

variable {n : ℕ} {a₀ a₁ : ℝ} {W : ℕ → (ℤ →₀ ℕ)} {b₀ b₁ ν₁ b₀' b₁' ν₁' : ℝ}

/-- Dimension positivity $1 \le n$ extracted from `HasEquivariantWeightAsymptotics`. -/
theorem HasEquivariantWeightAsymptotics.one_le_dim
    (h : HasEquivariantWeightAsymptotics n a₀ a₁ W b₀ b₁ ν₁) : 1 ≤ n := h.1

/-- Leading volume positivity $0 < a_0$ extracted from `HasEquivariantWeightAsymptotics`. -/
theorem HasEquivariantWeightAsymptotics.a₀_pos
    (h : HasEquivariantWeightAsymptotics n a₀ a₁ W b₀ b₁ ν₁) : 0 < a₀ := h.2.1

private lemma weight_coeffs_unique_of_asymptotics
    (h : HasEquivariantWeightAsymptotics n a₀ a₁ W b₀ b₁ ν₁)
    (h' : HasEquivariantWeightAsymptotics n a₀ a₁ W b₀' b₁' ν₁') : b₀ = b₀' ∧ b₁ = b₁' := by
  obtain ⟨hn, _, _, _, C_Ω, _, _, _, m₀, hm₀, hbd⟩ := h
  obtain ⟨_, _, _, _, C_Ω', _, _, _, m₀', _, hbd'⟩ := h'
  let M₀ := max m₀ m₀'
  have hM₀ : 1 ≤ M₀ := hm₀.trans (le_max_left m₀ m₀')
  have hq : ∀ m : ℕ, M₀ ≤ m → |(b₀ - b₀') * (m : ℝ) ^ 2 + (b₁ - b₁') * (m : ℝ)| ≤ C_Ω + C_Ω' := by
    intro m hm
    have hp : (0 : ℝ) < (m : ℝ) ^ (n - 1) := pow_pos (Nat.cast_pos.mpr (hM₀.trans hm)) _
    have hpow_n : (m : ℝ) ^ n = (m : ℝ) * (m : ℝ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      rw [pow_succ']
    have hpow_s : (m : ℝ) ^ (n + 1) = (m : ℝ) ^ 2 * (m : ℝ) ^ (n - 1) := by
      rw [pow_succ', hpow_n]; ring
    have h1 := (hbd m ((le_max_left _ _).trans hm)).2.1
    have h2 := (hbd' m ((le_max_right _ _).trans hm)).2.1
    have hcomb : |((b₀ - b₀') * (m : ℝ) ^ 2 + (b₁ - b₁') * (m : ℝ)) * (m : ℝ) ^ (n - 1)| ≤
        (C_Ω + C_Ω') * (m : ℝ) ^ (n - 1) := by
      rw [show ((b₀ - b₀') * (m : ℝ) ^ 2 + (b₁ - b₁') * (m : ℝ)) * (m : ℝ) ^ (n - 1) =
        ((weightTotal (W m) : ℝ) - (b₀' * (m : ℝ) ^ (n + 1) + b₁' * (m : ℝ) ^ n)) -
          ((weightTotal (W m) : ℝ) - (b₀ * (m : ℝ) ^ (n + 1) + b₁ * (m : ℝ) ^ n)) by
        rw [hpow_s, hpow_n]; ring]
      exact (abs_sub _ _).trans (by linarith)
    rw [abs_mul, abs_of_pos hp] at hcomb
    exact (mul_le_mul_iff_left₀ hp).mp hcomb
  have hb₀ : b₀ - b₀' = 0 := by
    refine eq_zero_of_eventually_abs_mul_nat_le (K := 3 * (C_Ω + C_Ω')) (m₀ := M₀) fun m hm ↦ ?_
    have h1 := abs_le.mp (hq m hm); have h2 := abs_le.mp (hq (2 * m) (by omega)); push_cast at h2
    have h3 : |2 * (b₀ - b₀') * (m : ℝ) ^ 2| ≤ 3 * (C_Ω + C_Ω') :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (sq_nonneg (m : ℝ))] at h3
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (hM₀.trans hm)
    nlinarith [abs_nonneg (b₀ - b₀'), sq_nonneg ((m : ℝ) - 1)]
  refine ⟨sub_eq_zero.mp hb₀, sub_eq_zero.mp
    (eq_zero_of_eventually_abs_mul_nat_le (K := C_Ω + C_Ω') (m₀ := M₀) fun m hm ↦ ?_)⟩
  have h1 := hq m hm
  rwa [hb₀, zero_mul, zero_add, abs_mul,
    show |(m : ℝ)| = m from abs_of_nonneg (Nat.cast_nonneg m)] at h1

/-- Asymptotic uniqueness of the leading equivariant weight coefficient $b_0$. -/
theorem HasEquivariantWeightAsymptotics.b₀_unique
    (h : HasEquivariantWeightAsymptotics n a₀ a₁ W b₀ b₁ ν₁)
    (h' : HasEquivariantWeightAsymptotics n a₀ a₁ W b₀' b₁' ν₁') : b₀ = b₀' :=
  (weight_coeffs_unique_of_asymptotics h h').1

/-- Asymptotic uniqueness of the subleading equivariant weight coefficient $b_1$. -/
theorem HasEquivariantWeightAsymptotics.b₁_unique
    (h : HasEquivariantWeightAsymptotics n a₀ a₁ W b₀ b₁ ν₁)
    (h' : HasEquivariantWeightAsymptotics n a₀ a₁ W b₀' b₁' ν₁') : b₁ = b₁' :=
  (weight_coeffs_unique_of_asymptotics h h').2

/-- Asymptotic uniqueness of the normalized $L^1$ weight norm $\nu_1$. -/
theorem HasEquivariantWeightAsymptotics.l1Norm_unique
    (h : HasEquivariantWeightAsymptotics n a₀ a₁ W b₀ b₁ ν₁)
    (h' : HasEquivariantWeightAsymptotics n a₀ a₁ W b₀' b₁' ν₁') : ν₁ = ν₁' := by
  obtain ⟨_, ha₀, _, _, _, _, C_Λ, _, m₀, hm₀, hbd⟩ := h
  obtain ⟨_, _, _, _, _, _, C_Λ', _, m₀', _, hbd'⟩ := h'
  have hprod : (ν₁ - ν₁') * a₀ ^ 2 = 0 := by
    refine eq_zero_of_eventually_abs_mul_nat_le (K := C_Λ + C_Λ') (m₀ := max m₀ m₀') fun m hm ↦ ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (hm₀.trans ((le_max_left _ _).trans hm))
    have hp : (0 : ℝ) < (m : ℝ) ^ (2 * n) := pow_pos hm_pos _
    have h1 := (hbd m ((le_max_left _ _).trans hm)).2.2
    have h2 := (hbd' m ((le_max_right _ _).trans hm)).2.2
    have hcomb : |((ν₁ - ν₁') * a₀ ^ 2 * (m : ℝ)) * (m : ℝ) ^ (2 * n)| ≤
        (C_Λ + C_Λ') * (m : ℝ) ^ (2 * n) := by
      rw [show ((ν₁ - ν₁') * a₀ ^ 2 * (m : ℝ)) * (m : ℝ) ^ (2 * n) =
        ((weightCenteredL1 (W m) : ℝ) - ν₁' * a₀ ^ 2 * (m : ℝ) ^ (2 * n + 1)) -
        ((weightCenteredL1 (W m) : ℝ) - ν₁ * a₀ ^ 2 * (m : ℝ) ^ (2 * n + 1)) by
        rw [pow_succ']; ring]
      exact (abs_sub _ _).trans (by linarith)
    rw [abs_mul, abs_mul, abs_of_pos hm_pos, abs_of_pos hp] at hcomb
    exact (mul_le_mul_iff_left₀ hp).mp hcomb
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (pow_ne_zero 2 ha₀.ne'))

/-- Joint uniqueness of $(b_0, b_1, \nu_1)$ for a weight sequence $W_\bullet$. -/
theorem HasEquivariantWeightAsymptotics.unique
    (h : HasEquivariantWeightAsymptotics n a₀ a₁ W b₀ b₁ ν₁)
    (h' : HasEquivariantWeightAsymptotics n a₀ a₁ W b₀' b₁' ν₁') :
    (b₀, b₁, ν₁) = (b₀', b₁', ν₁') :=
  Prod.ext (h.b₀_unique h') (Prod.ext (h.b₁_unique h') (h.l1Norm_unique h'))

/-- Nonnegativity $\nu_1 \ge 0$ of the asymptotic centered $L^1$ norm. -/
theorem HasEquivariantWeightAsymptotics.l1Norm_nonneg
    (h : HasEquivariantWeightAsymptotics n a₀ a₁ W b₀ b₁ ν₁) : 0 ≤ ν₁ := by
  obtain ⟨_, ha₀, _, _, _, _, C_Λ, _, m₀, hm₀, hbd⟩ := h
  have hle : (-ν₁ * a₀ ^ 2) ≤ 0 := by
    refine nonpos_of_eventually_mul_nat_le (K := C_Λ) (m₀ := m₀) fun m hm ↦ ?_
    have hp : (0 : ℝ) < (m : ℝ) ^ (2 * n) := pow_pos (Nat.cast_pos.mpr (hm₀.trans hm)) _
    have hup := (abs_le.mp (hbd m hm).2.2).2
    have hΛ : (0 : ℝ) ≤ (weightCenteredL1 (W m) : ℝ) := Nat.cast_nonneg _
    have hmul : (-ν₁ * a₀ ^ 2 * (m : ℝ)) * (m : ℝ) ^ (2 * n) ≤ C_Λ * (m : ℝ) ^ (2 * n) := by
      have hid : ν₁ * a₀ ^ 2 * (m : ℝ) ^ (2 * n + 1) =
          (ν₁ * a₀ ^ 2 * (m : ℝ)) * (m : ℝ) ^ (2 * n) := by rw [pow_succ']; ring
      rw [hid] at hup; linarith
    exact (mul_le_mul_iff_left₀ hp).mp hmul
  nlinarith [pow_pos ha₀ 2]

/-- Character-shifting $W_m$ by $w \mapsto w + c m$ transforms equivariant asymptotics by
$(b_0, b_1, \nu_1) \mapsto (b_0 + c a_0, b_1 + c a_1, \nu_1)$. -/
theorem HasEquivariantWeightAsymptotics.shiftWeightMap
    (h : HasEquivariantWeightAsymptotics n a₀ a₁ W b₀ b₁ ν₁) (c : ℤ) :
    HasEquivariantWeightAsymptotics n a₀ a₁ (fun m ↦ shiftWeightMap c m (W m))
      (b₀ + (c : ℝ) * a₀) (b₁ + (c : ℝ) * a₁) ν₁ := by
  obtain ⟨hn, ha₀, C_N, hCN, C_Ω, hCΩ, C_Λ, hCΛ, m₀, hm₀, hbd⟩ := h
  refine ⟨hn, ha₀, C_N, hCN, C_Ω + |(c : ℝ)| * C_N,
    add_nonneg hCΩ (mul_nonneg (abs_nonneg _) hCN), C_Λ, hCΛ, m₀, hm₀, fun m hm ↦ ?_⟩
  obtain ⟨hN, hΩ, hΛ⟩ := hbd m hm
  refine ⟨by simpa using hN, ?_, by simpa using hΛ⟩
  rw [weightTotal_shiftWeightMap]; push_cast
  have hpow_n : (m : ℝ) ^ n = (m : ℝ) * (m : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_succ']
  have hterm₂ : |(c : ℝ) * ((m : ℝ) * ((weightSectionDim (W m) : ℝ) -
      (a₀ * (m : ℝ) ^ n + a₁ * (m : ℝ) ^ (n - 1))))| ≤
      |(c : ℝ)| * (C_N * (m : ℝ) ^ (n - 1)) := by
    rw [abs_mul, abs_mul, show |(m : ℝ)| = m from abs_of_nonneg (Nat.cast_nonneg m)]
    exact mul_le_mul_of_nonneg_left hN (abs_nonneg _)
  rw [show (weightTotal (W m) : ℝ) + (c : ℝ) * (m : ℝ) * (weightSectionDim (W m) : ℝ) -
    ((b₀ + (c : ℝ) * a₀) * (m : ℝ) ^ (n + 1) + (b₁ + (c : ℝ) * a₁) * (m : ℝ) ^ n) =
    ((weightTotal (W m) : ℝ) - (b₀ * (m : ℝ) ^ (n + 1) + b₁ * (m : ℝ) ^ n)) +
      (c : ℝ) * ((m : ℝ) * ((weightSectionDim (W m) : ℝ) -
        (a₀ * (m : ℝ) ^ n + a₁ * (m : ℝ) ^ (n - 1)))) by rw [pow_succ' _ n, hpow_n]; ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- Equivalence of `HasEquivariantWeightAsymptotics` under character shift $c \in \mathbb{Z}$. -/
theorem hasEquivariantWeightAsymptotics_shiftWeightMap_iff (c : ℤ) :
    HasEquivariantWeightAsymptotics n a₀ a₁ (fun m ↦ shiftWeightMap c m (W m))
      (b₀ + (c : ℝ) * a₀) (b₁ + (c : ℝ) * a₁) ν₁ ↔
      HasEquivariantWeightAsymptotics n a₀ a₁ W b₀ b₁ ν₁ :=
  ⟨fun h ↦ by simpa [Int.cast_neg, add_assoc] using h.shiftWeightMap (-c),
    fun h ↦ h.shiftWeightMap c⟩

/-- Weight inversion $w \mapsto -w$ transforms equivariant asymptotics by
$(b_0, b_1, \nu_1) \mapsto (-b_0, -b_1, \nu_1)$. -/
theorem HasEquivariantWeightAsymptotics.invertWeightMap
    (h : HasEquivariantWeightAsymptotics n a₀ a₁ W b₀ b₁ ν₁) :
    HasEquivariantWeightAsymptotics n a₀ a₁ (fun m ↦ invertWeightMap (W m)) (-b₀) (-b₁) ν₁ := by
  obtain ⟨hn, ha₀, C_N, hCN, C_Ω, hCΩ, C_Λ, hCΛ, m₀, hm₀, hbd⟩ := h
  refine ⟨hn, ha₀, C_N, hCN, C_Ω, hCΩ, C_Λ, hCΛ, m₀, hm₀, fun m hm ↦ ?_⟩
  obtain ⟨hN, hΩ, hΛ⟩ := hbd m hm
  refine ⟨by simpa using hN, ?_, by simpa using hΛ⟩
  rw [weightTotal_invertWeightMap, Int.cast_neg,
    show |-(weightTotal (W m) : ℝ) - (-b₀ * (m : ℝ) ^ (n + 1) + -b₁ * (m : ℝ) ^ n)| =
      |(weightTotal (W m) : ℝ) - (b₀ * (m : ℝ) ^ (n + 1) + b₁ * (m : ℝ) ^ n)| by
      rw [← abs_neg]; congr 1; ring]
  exact hΩ

/-- Equivalence of `HasEquivariantWeightAsymptotics` under weight inversion $w \mapsto -w$. -/
theorem hasEquivariantWeightAsymptotics_invertWeightMap_iff :
    HasEquivariantWeightAsymptotics n a₀ a₁ (fun m ↦ invertWeightMap (W m)) (-b₀) (-b₁) ν₁ ↔
      HasEquivariantWeightAsymptotics n a₀ a₁ W b₀ b₁ ν₁ :=
  ⟨fun h ↦ by simpa using h.invertWeightMap, HasEquivariantWeightAsymptotics.invertWeightMap⟩

end AsymptoticProps

end EquivariantWeightAsymptotics

section DonaldsonFutakiAndConicalLog

/-- Normalized algebraic Donaldson–Futaki invariant
$\mathrm{DF}(a_0, a_1; b_0, b_1) = \frac{2(a_0 b_1 - a_1 b_0)}{a_0^2}$. -/
noncomputable def donaldsonFutakiInvariant (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  2 * (a₀ * b₁ - a₁ * b₀) / a₀ ^ 2

/-- Explicit formula for `PaperLib.AlgebraicGeometry.donaldsonFutakiInvariant`. -/
theorem donaldsonFutakiInvariant_def (a₀ a₁ b₀ b₁ : ℝ) :
    donaldsonFutakiInvariant a₀ a₁ b₀ b₁ = 2 * (a₀ * b₁ - a₁ * b₀) / a₀ ^ 2 := by rfl

/-- The Donaldson–Futaki invariant vanishes when `(b₀, b₁) = (0, 0)`. -/
@[simp, grind =] theorem donaldsonFutakiInvariant_zero_right (a₀ a₁ : ℝ) :
    donaldsonFutakiInvariant a₀ a₁ 0 0 = 0 := by simp [donaldsonFutakiInvariant_def]

/-- Clearing the denominator $a_0^2 > 0$ in `donaldsonFutakiInvariant`. -/
theorem mul_sq_donaldsonFutakiInvariant {a₀ : ℝ} (ha₀ : 0 < a₀) (a₁ b₀ b₁ : ℝ) :
    a₀ ^ 2 * donaldsonFutakiInvariant a₀ a₁ b₀ b₁ = 2 * (a₀ * b₁ - a₁ * b₀) := by
  rw [donaldsonFutakiInvariant_def, mul_div_cancel₀ _ (pow_pos ha₀ 2).ne']

/-- For $a_0 > 0$, $\mathrm{DF}(a_0, a_1; b_0, b_1) = 0$ if and only if $a_0 b_1 = a_1 b_0$. -/
theorem donaldsonFutakiInvariant_eq_zero_iff {a₀ : ℝ} (ha₀ : 0 < a₀) {a₁ b₀ b₁ : ℝ} :
    donaldsonFutakiInvariant a₀ a₁ b₀ b₁ = 0 ↔ a₀ * b₁ = a₁ * b₀ := by
  rw [donaldsonFutakiInvariant_def, div_eq_zero_iff]
  have ha₀_sq : a₀ ^ 2 ≠ 0 := (pow_pos ha₀ 2).ne'
  exact ⟨fun h ↦ by have h0 := h.resolve_right ha₀_sq; linarith, fun h ↦ Or.inl (by linarith)⟩

/-- For $a_0 > 0$, $\mathrm{DF}(a_0, a_1; b_0, b_1) \ge 0$ if and only if $a_1 b_0 \le a_0 b_1$. -/
theorem donaldsonFutakiInvariant_nonneg_iff {a₀ : ℝ} (ha₀ : 0 < a₀) {a₁ b₀ b₁ : ℝ} :
    0 ≤ donaldsonFutakiInvariant a₀ a₁ b₀ b₁ ↔ a₁ * b₀ ≤ a₀ * b₁ := by
  rw [donaldsonFutakiInvariant_def, div_nonneg_iff]
  have ha₀_sq : 0 < a₀ ^ 2 := pow_pos ha₀ 2
  exact ⟨fun h ↦ by rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith,
    fun h ↦ Or.inl ⟨by linarith, ha₀_sq.le⟩⟩

/-- For $a_0 > 0$, $\mathrm{DF}(a_0, a_1; b_0, b_1) > 0$ if and only if $a_1 b_0 < a_0 b_1$. -/
theorem donaldsonFutakiInvariant_pos_iff {a₀ : ℝ} (ha₀ : 0 < a₀) {a₁ b₀ b₁ : ℝ} :
    0 < donaldsonFutakiInvariant a₀ a₁ b₀ b₁ ↔ a₁ * b₀ < a₀ * b₁ := by
  rw [donaldsonFutakiInvariant_def, div_pos_iff_of_pos_right (pow_pos ha₀ 2)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $a_0 > 0$, $\mathrm{DF}(a_0, a_1; b_0, b_1) < 0$ if and only if $a_0 b_1 < a_1 b_0$. -/
theorem donaldsonFutakiInvariant_lt_zero_iff {a₀ : ℝ} (ha₀ : 0 < a₀) {a₁ b₀ b₁ : ℝ} :
    donaldsonFutakiInvariant a₀ a₁ b₀ b₁ < 0 ↔ a₀ * b₁ < a₁ * b₀ := by
  rw [donaldsonFutakiInvariant_def, div_neg_iff]
  have ha₀_sq : 0 < a₀ ^ 2 := pow_pos ha₀ 2
  exact ⟨fun h ↦ by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith,
    fun h ↦ Or.inr ⟨by linarith, ha₀_sq⟩⟩

/-- Character-twist invariance of the Donaldson–Futaki invariant. -/
@[simp, grind =] theorem donaldsonFutakiInvariant_shift (a₀ a₁ b₀ b₁ c : ℝ) :
    donaldsonFutakiInvariant a₀ a₁ (b₀ + c * a₀) (b₁ + c * a₁) =
      donaldsonFutakiInvariant a₀ a₁ b₀ b₁ := by simp only [donaldsonFutakiInvariant_def]; ring

/-- Weight-inversion antisymmetry of the Donaldson–Futaki invariant. -/
@[simp, grind =] theorem donaldsonFutakiInvariant_neg (a₀ a₁ b₀ b₁ : ℝ) :
    donaldsonFutakiInvariant a₀ a₁ (-b₀) (-b₁) = -donaldsonFutakiInvariant a₀ a₁ b₀ b₁ := by
  simp only [donaldsonFutakiInvariant_def]; ring

/-- Homogeneity of degree $1$ of `donaldsonFutakiInvariant` in $(b_0, b_1)$. -/
theorem donaldsonFutakiInvariant_mul_right (a₀ a₁ b₀ b₁ t : ℝ) :
    donaldsonFutakiInvariant a₀ a₁ (t * b₀) (t * b₁) =
      t * donaldsonFutakiInvariant a₀ a₁ b₀ b₁ := by simp only [donaldsonFutakiInvariant_def]; ring

/-- Well-definedness of `donaldsonFutakiInvariant` across asymptotic triples of $W_\bullet$. -/
theorem HasEquivariantWeightAsymptotics.donaldsonFutakiInvariant_eq {n : ℕ} {a₀ a₁ : ℝ}
    {W : ℕ → (ℤ →₀ ℕ)} {b₀ b₁ ν₁ b₀' b₁' ν₁' : ℝ}
    (h : HasEquivariantWeightAsymptotics n a₀ a₁ W b₀ b₁ ν₁)
    (h' : HasEquivariantWeightAsymptotics n a₀ a₁ W b₀' b₁' ν₁') :
    donaldsonFutakiInvariant a₀ a₁ b₀ b₁ = donaldsonFutakiInvariant a₀ a₁ b₀' b₁' := by
  rw [h.b₀_unique h', h.b₁_unique h']

/-- Conical log Donaldson–Futaki invariant
$\mathrm{DF}_\beta(a_0, a_1; b_0, b_1; d_\partial) = \mathrm{DF}(a_0, a_1; b_0, b_1) +
(1 - \beta)\,d_\partial$. -/
noncomputable def logDonaldsonFutakiInvariant (a₀ a₁ b₀ b₁ β d_bdry : ℝ) : ℝ :=
  donaldsonFutakiInvariant a₀ a₁ b₀ b₁ + (1 - β) * d_bdry

/-- Explicit formula for `PaperLib.AlgebraicGeometry.logDonaldsonFutakiInvariant`. -/
theorem logDonaldsonFutakiInvariant_def (a₀ a₁ b₀ b₁ β d_bdry : ℝ) :
    logDonaldsonFutakiInvariant a₀ a₁ b₀ b₁ β d_bdry =
      donaldsonFutakiInvariant a₀ a₁ b₀ b₁ + (1 - β) * d_bdry := by rfl

/-- At cone angle $\beta = 1$, the conical log Donaldson–Futaki invariant reduces to
`donaldsonFutakiInvariant`. -/
@[simp, grind =] theorem logDonaldsonFutakiInvariant_one (a₀ a₁ b₀ b₁ d_bdry : ℝ) :
    logDonaldsonFutakiInvariant a₀ a₁ b₀ b₁ 1 d_bdry =
      donaldsonFutakiInvariant a₀ a₁ b₀ b₁ := by simp [logDonaldsonFutakiInvariant_def]

/-- For vanishing boundary term $d_\partial = 0$, the conical log Donaldson–Futaki invariant
reduces to `donaldsonFutakiInvariant`. -/
@[simp, grind =] theorem logDonaldsonFutakiInvariant_zero_bdry (a₀ a₁ b₀ b₁ β : ℝ) :
    logDonaldsonFutakiInvariant a₀ a₁ b₀ b₁ β 0 =
      donaldsonFutakiInvariant a₀ a₁ b₀ b₁ := by simp [logDonaldsonFutakiInvariant_def]

/-- Character-twist invariance of the conical log Donaldson–Futaki invariant. -/
@[simp, grind =] theorem logDonaldsonFutakiInvariant_shift (a₀ a₁ b₀ b₁ c β d_bdry : ℝ) :
    logDonaldsonFutakiInvariant a₀ a₁ (b₀ + c * a₀) (b₁ + c * a₁) β d_bdry =
      logDonaldsonFutakiInvariant a₀ a₁ b₀ b₁ β d_bdry := by
  simp [logDonaldsonFutakiInvariant_def]

/-- Affine cone-angle interpolation identity for `logDonaldsonFutakiInvariant`. -/
theorem logDonaldsonFutakiInvariant_affine_comb (a₀ a₁ b₀ b₁ β₀ β₁ d_bdry t : ℝ) :
    logDonaldsonFutakiInvariant a₀ a₁ b₀ b₁ ((1 - t) * β₀ + t * β₁) d_bdry =
      (1 - t) * logDonaldsonFutakiInvariant a₀ a₁ b₀ b₁ β₀ d_bdry +
        t * logDonaldsonFutakiInvariant a₀ a₁ b₀ b₁ β₁ d_bdry := by
  simp only [logDonaldsonFutakiInvariant_def]; ring

/-- Conical log destabilization: if $\beta < 1$, $d_\partial > 0$, and
$\mathrm{DF}_\beta(a_0, a_1; b_0, b_1; d_\partial) \le 0$, then
$\mathrm{DF}(a_0, a_1; b_0, b_1) < 0$. -/
theorem donaldsonFutakiInvariant_lt_zero_of_log_nonpos {a₀ a₁ b₀ b₁ β d_bdry : ℝ}
    (hβ : β < 1) (hd : 0 < d_bdry)
    (hlog : logDonaldsonFutakiInvariant a₀ a₁ b₀ b₁ β d_bdry ≤ 0) :
    donaldsonFutakiInvariant a₀ a₁ b₀ b₁ < 0 := by
  have hpos : 0 < (1 - β) * d_bdry := mul_pos (sub_pos.mpr hβ) hd
  rw [logDonaldsonFutakiInvariant_def] at hlog; linarith

/-- Guarded intersection-number form of conical log destabilization for $a_0 > 0$. -/
theorem mul_lt_of_logDonaldsonFutakiInvariant_nonpos {a₀ a₁ b₀ b₁ β d_bdry : ℝ}
    (ha₀ : 0 < a₀) (hβ : β < 1) (hd : 0 < d_bdry)
    (hlog : logDonaldsonFutakiInvariant a₀ a₁ b₀ b₁ β d_bdry ≤ 0) : a₀ * b₁ < a₁ * b₀ :=
  (donaldsonFutakiInvariant_lt_zero_iff ha₀).mp
    (donaldsonFutakiInvariant_lt_zero_of_log_nonpos hβ hd hlog)

/-- Conical log interpolation positivity on $\beta \in (0, 1)$ when $\mathrm{DF}_0 \ge 0$ and
$\mathrm{DF} > 0$. -/
theorem logDonaldsonFutakiInvariant_pos_of_Ioo {a₀ a₁ b₀ b₁ β d_bdry : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (h₀ : 0 ≤ logDonaldsonFutakiInvariant a₀ a₁ b₀ b₁ 0 d_bdry)
    (h₁ : 0 < donaldsonFutakiInvariant a₀ a₁ b₀ b₁) :
    0 < logDonaldsonFutakiInvariant a₀ a₁ b₀ b₁ β d_bdry := by
  have hcomb := logDonaldsonFutakiInvariant_affine_comb a₀ a₁ b₀ b₁ 0 1 d_bdry β
  simp only [mul_zero, zero_add, mul_one, logDonaldsonFutakiInvariant_one] at hcomb
  linarith [mul_nonneg (sub_pos.mpr hβ₁).le h₀, mul_pos hβ₀ h₁]

end DonaldsonFutakiAndConicalLog

section KStabilityHierarchy

/-- K-semistability of polarization parameters $(a_0, a_1)$ ($a_0 > 0$) on a family $T$ of
asymptotic triples $(b_0, b_1, \nu_1)$: $\mathrm{DF}(a_0, a_1; b_0, b_1) \ge 0$ across $T$. -/
def IsKSemistableOn (a₀ a₁ : ℝ) (T : Set (ℝ × ℝ × ℝ)) : Prop :=
  0 < a₀ ∧ ∀ t ∈ T, 0 ≤ donaldsonFutakiInvariant a₀ a₁ t.1 t.2.1

/-- Unpacked characterization of `PaperLib.AlgebraicGeometry.IsKSemistableOn`. -/
theorem isKSemistableOn_iff {a₀ a₁ : ℝ} {T : Set (ℝ × ℝ × ℝ)} :
    IsKSemistableOn a₀ a₁ T ↔
      0 < a₀ ∧ ∀ t ∈ T, 0 ≤ donaldsonFutakiInvariant a₀ a₁ t.1 t.2.1 := by rfl

/-- Division-free characterization of `IsKSemistableOn` via $a_1 b_0 \le a_0 b_1$. -/
theorem isKSemistableOn_iff_forall_mul_le {a₀ a₁ : ℝ} {T : Set (ℝ × ℝ × ℝ)} :
    IsKSemistableOn a₀ a₁ T ↔ 0 < a₀ ∧ ∀ t ∈ T, a₁ * t.1 ≤ a₀ * t.2.1 :=
  ⟨fun ⟨ha₀, h⟩ ↦ ⟨ha₀, fun t ht ↦ (donaldsonFutakiInvariant_nonneg_iff ha₀).mp (h t ht)⟩,
    fun ⟨ha₀, h⟩ ↦ ⟨ha₀, fun t ht ↦ (donaldsonFutakiInvariant_nonneg_iff ha₀).mpr (h t ht)⟩⟩

/-- Leading volume positivity $0 < a_0$ extracted from `IsKSemistableOn`. -/
theorem IsKSemistableOn.a₀_pos {a₀ a₁ : ℝ} {T : Set (ℝ × ℝ × ℝ)}
    (h : IsKSemistableOn a₀ a₁ T) : 0 < a₀ := h.1

/-- Antitonicity of `IsKSemistableOn` with respect to restriction of $T$. -/
theorem IsKSemistableOn.mono {a₀ a₁ : ℝ} {T₁ T₂ : Set (ℝ × ℝ × ℝ)}
    (hsub : T₁ ⊆ T₂) (h : IsKSemistableOn a₀ a₁ T₂) : IsKSemistableOn a₀ a₁ T₁ :=
  ⟨h.1, fun t ht ↦ h.2 t (hsub ht)⟩

/-- K-stability of $(a_0, a_1)$ on $T$: K-semistability plus $\mathrm{DF} > 0$ whenever
$\nu_1 > 0$. -/
def IsKStableOn (a₀ a₁ : ℝ) (T : Set (ℝ × ℝ × ℝ)) : Prop :=
  IsKSemistableOn a₀ a₁ T ∧
    ∀ t ∈ T, 0 < t.2.2 → 0 < donaldsonFutakiInvariant a₀ a₁ t.1 t.2.1

/-- Unpacked characterization of `PaperLib.AlgebraicGeometry.IsKStableOn`. -/
theorem isKStableOn_iff {a₀ a₁ : ℝ} {T : Set (ℝ × ℝ × ℝ)} :
    IsKStableOn a₀ a₁ T ↔ IsKSemistableOn a₀ a₁ T ∧
      ∀ t ∈ T, 0 < t.2.2 → 0 < donaldsonFutakiInvariant a₀ a₁ t.1 t.2.1 := by rfl

/-- K-stability implies K-semistability on the same family $T$. -/
theorem IsKStableOn.isKSemistableOn {a₀ a₁ : ℝ} {T : Set (ℝ × ℝ × ℝ)}
    (h : IsKStableOn a₀ a₁ T) : IsKSemistableOn a₀ a₁ T := h.1

/-- Antitonicity of `IsKStableOn` with respect to restriction of $T$. -/
theorem IsKStableOn.mono {a₀ a₁ : ℝ} {T₁ T₂ : Set (ℝ × ℝ × ℝ)}
    (hsub : T₁ ⊆ T₂) (h : IsKStableOn a₀ a₁ T₂) : IsKStableOn a₀ a₁ T₁ :=
  ⟨h.1.mono hsub, fun t ht hν ↦ h.2 t (hsub ht) hν⟩

/-- Uniform K-stability of $(a_0, a_1)$ ($a_0 > 0$) on $T$: there exists $\delta > 0$ such that
$\mathrm{DF}(a_0, a_1; b_0, b_1) \ge \delta\,\nu_1$ for all $(b_0, b_1, \nu_1) \in T$. -/
def IsUniformlyKStableOn (a₀ a₁ : ℝ) (T : Set (ℝ × ℝ × ℝ)) : Prop :=
  0 < a₀ ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ T, δ * t.2.2 ≤ donaldsonFutakiInvariant a₀ a₁ t.1 t.2.1

/-- Unpacked characterization of `PaperLib.AlgebraicGeometry.IsUniformlyKStableOn`. -/
theorem isUniformlyKStableOn_iff {a₀ a₁ : ℝ} {T : Set (ℝ × ℝ × ℝ)} :
    IsUniformlyKStableOn a₀ a₁ T ↔
      0 < a₀ ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ T, δ * t.2.2 ≤ donaldsonFutakiInvariant a₀ a₁ t.1 t.2.1 := by
  rfl

/-- Leading volume positivity $0 < a_0$ extracted from `IsUniformlyKStableOn`. -/
theorem IsUniformlyKStableOn.a₀_pos {a₀ a₁ : ℝ} {T : Set (ℝ × ℝ × ℝ)}
    (h : IsUniformlyKStableOn a₀ a₁ T) : 0 < a₀ := h.1

/-- Antitonicity of `IsUniformlyKStableOn` with respect to restriction of $T$. -/
theorem IsUniformlyKStableOn.mono {a₀ a₁ : ℝ} {T₁ T₂ : Set (ℝ × ℝ × ℝ)}
    (hsub : T₁ ⊆ T₂) (h : IsUniformlyKStableOn a₀ a₁ T₂) : IsUniformlyKStableOn a₀ a₁ T₁ := by
  obtain ⟨ha₀, δ, hδ, hle⟩ := h; exact ⟨ha₀, δ, hδ, fun t ht ↦ hle t (hsub ht)⟩

/-- Uniform K-stability implies K-stability on any family $T$ of triples with $\nu_1 \ge 0$. -/
theorem IsUniformlyKStableOn.isKStableOn {a₀ a₁ : ℝ} {T : Set (ℝ × ℝ × ℝ)}
    (hunif : IsUniformlyKStableOn a₀ a₁ T) (hν : ∀ t ∈ T, 0 ≤ t.2.2) :
    IsKStableOn a₀ a₁ T := by
  obtain ⟨ha₀, δ, hδ, hle⟩ := hunif
  exact ⟨⟨ha₀, fun t ht ↦ (mul_nonneg hδ.le (hν t ht)).trans (hle t ht)⟩,
    fun t ht hpos ↦ (mul_pos hδ hpos).trans_le (hle t ht)⟩

/-- Uniform K-stability implies K-semistability on any family $T$ of triples with $\nu_1 \ge 0$. -/
theorem IsUniformlyKStableOn.isKSemistableOn {a₀ a₁ : ℝ} {T : Set (ℝ × ℝ × ℝ)}
    (hunif : IsUniformlyKStableOn a₀ a₁ T) (hν : ∀ t ∈ T, 0 ≤ t.2.2) :
    IsKSemistableOn a₀ a₁ T :=
  (hunif.isKStableOn hν).isKSemistableOn

/-- Product / inversion vanishing: if both $(b_0, b_1, \nu_1)$ and $(-b_0, -b_1, \nu_1)$ belong to a
K-semistable family $T$, then $\mathrm{DF}(a_0, a_1; b_0, b_1) = 0$. -/
theorem IsKSemistableOn.donaldsonFutakiInvariant_eq_zero_of_neg_mem
    {a₀ a₁ b₀ b₁ ν₁ : ℝ} {T : Set (ℝ × ℝ × ℝ)} (hss : IsKSemistableOn a₀ a₁ T)
    (hmem : (b₀, b₁, ν₁) ∈ T) (hneg : (-b₀, -b₁, ν₁) ∈ T) :
    donaldsonFutakiInvariant a₀ a₁ b₀ b₁ = 0 := by
  have h₁ := hss.2 (b₀, b₁, ν₁) hmem
  have h₂ := hss.2 (-b₀, -b₁, ν₁) hneg
  rw [donaldsonFutakiInvariant_neg] at h₂; linarith

/-- Discrete-automorphism rigidity: if both $(b_0, b_1, \nu_1)$ and $(-b_0, -b_1, \nu_1)$ belong to
a K-stable family $T$ with $\nu_1 \ge 0$, then $\nu_1 = 0$. -/
theorem IsKStableOn.l1Norm_eq_zero_of_neg_mem {a₀ a₁ b₀ b₁ ν₁ : ℝ} {T : Set (ℝ × ℝ × ℝ)}
    (hst : IsKStableOn a₀ a₁ T) (hν : 0 ≤ ν₁)
    (hmem : (b₀, b₁, ν₁) ∈ T) (hneg : (-b₀, -b₁, ν₁) ∈ T) : ν₁ = 0 := by
  have hdf := hst.isKSemistableOn.donaldsonFutakiInvariant_eq_zero_of_neg_mem hmem hneg
  by_contra hne
  linarith [hst.2 (b₀, b₁, ν₁) hmem (lt_of_le_of_ne hν (Ne.symm hne))]

end KStabilityHierarchy

section P1AnticanonicalAndWitnesses

/-- Anticanonical weight configuration $W_m^{(k, c)} = \sum_{j=0}^{2m} \delta_{k(m - j) + c m}$ on
$H^0(\mathbb{CP}^1, \mathcal{O}(2m))$. -/
noncomputable def p1AnticanonicalWeights (k c : ℤ) (m : ℕ) : ℤ →₀ ℕ :=
  ∑ j ∈ Finset.range (2 * m + 1), Finsupp.single (k * ((m : ℤ) - (j : ℤ)) + c * (m : ℤ)) 1

/-- Explicit finite-sum formula for `PaperLib.AlgebraicGeometry.p1AnticanonicalWeights`. -/
theorem p1AnticanonicalWeights_def (k c : ℤ) (m : ℕ) :
    p1AnticanonicalWeights k c m =
      ∑ j ∈ Finset.range (2 * m + 1),
        Finsupp.single (k * ((m : ℤ) - (j : ℤ)) + c * (m : ℤ)) 1 := by rfl

/-- Character-shifting `p1AnticanonicalWeights k c m` by `d` adds `d` to the shift parameter `c`. -/
@[simp, grind =] theorem shiftWeightMap_p1AnticanonicalWeights (k c d : ℤ) (m : ℕ) :
    shiftWeightMap d m (p1AnticanonicalWeights k c m) = p1AnticanonicalWeights k (c + d) m := by
  simp only [p1AnticanonicalWeights_def, shiftWeightMap_def, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finsupp.mapDomain_single]; congr 1; ring

/-- Weight inversion of `p1AnticanonicalWeights k c m` negates both parameters `(k, c)`. -/
@[simp, grind =] theorem invertWeightMap_p1AnticanonicalWeights (k c : ℤ) (m : ℕ) :
    invertWeightMap (p1AnticanonicalWeights k c m) = p1AnticanonicalWeights (-k) (-c) m := by
  simp only [p1AnticanonicalWeights_def, invertWeightMap_def, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finsupp.mapDomain_single]; congr 1; ring

private lemma sum_range_centered_int_eq_zero (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 1), ((m : ℤ) - (j : ℤ)) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub, ih, Nat.cast_zero]; omega

private lemma sum_range_natAbs_centered_int (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 1), ((m : ℤ) - (j : ℤ)).natAbs = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub, ih, Nat.cast_zero, sub_zero]
    push_cast
    rw [show ((m : ℤ) + 1 - (2 * (m : ℤ) + 2)).natAbs = m + 1 by omega,
      show ((m : ℤ) + 1).natAbs = m + 1 by omega]; ring

/-- Closed form $N(W_m^{(k, c)}) = 2 m + 1$ for all $k, c \in \mathbb{Z}$ and $m \in \mathbb{N}$. -/
@[simp, grind =] theorem weightSectionDim_p1AnticanonicalWeights (k c : ℤ) (m : ℕ) :
    weightSectionDim (p1AnticanonicalWeights k c m) = 2 * m + 1 := by
  rw [p1AnticanonicalWeights_def, weightSectionDim_finset_sum]; simp

/-- Closed form $\Omega(W_m^{(k, c)}) = c m (2 m + 1)$ across all $k, c \in \mathbb{Z}$. -/
@[simp, grind =] theorem weightTotal_p1AnticanonicalWeights (k c : ℤ) (m : ℕ) :
    weightTotal (p1AnticanonicalWeights k c m) = c * (m : ℤ) * (2 * (m : ℤ) + 1) := by
  rw [p1AnticanonicalWeights_def, weightTotal_finset_sum]
  have hsingle : ∑ j ∈ Finset.range (2 * m + 1),
      weightTotal (Finsupp.single (k * ((m : ℤ) - (j : ℤ)) + c * (m : ℤ)) 1) =
      ∑ j ∈ Finset.range (2 * m + 1), (k * ((m : ℤ) - (j : ℤ)) + c * (m : ℤ)) :=
    Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hsingle, Finset.sum_add_distrib, ← Finset.mul_sum, sum_range_centered_int_eq_zero,
    mul_zero, zero_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- Closed form $\Lambda_1(W_m^{(k, c)}) = \lvert k\rvert m (m + 1) (2 m + 1)$ across all
$k, c \in \mathbb{Z}$. -/
@[simp, grind =] theorem weightCenteredL1_p1AnticanonicalWeights (k c : ℤ) (m : ℕ) :
    weightCenteredL1 (p1AnticanonicalWeights k c m) =
      k.natAbs * m * (m + 1) * (2 * m + 1) := by
  rw [weightCenteredL1_def, weightSectionDim_p1AnticanonicalWeights,
    weightTotal_p1AnticanonicalWeights, p1AnticanonicalWeights_def]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [← Finsupp.sum_finsetSum_index (fun _ ↦ mul_zero _) (fun _ _ _ ↦ by ring)]
  have hsum : ∑ j ∈ Finset.range (2 * m + 1),
      (Finsupp.single (k * ((m : ℤ) - (j : ℤ)) + c * (m : ℤ)) (1 : ℕ)).sum
        (fun w d ↦ (w * (2 * (m : ℤ) + 1) - c * (m : ℤ) * (2 * (m : ℤ) + 1)).natAbs * d) =
      ∑ j ∈ Finset.range (2 * m + 1), k.natAbs * (2 * m + 1) * ((m : ℤ) - (j : ℤ)).natAbs :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Finsupp.sum_single_index (mul_zero _), mul_one]
      rw [show (k * ((m : ℤ) - (j : ℤ)) + c * (m : ℤ)) * (2 * (m : ℤ) + 1) -
        c * (m : ℤ) * (2 * (m : ℤ) + 1) =
        (k * ((2 * m + 1 : ℕ) : ℤ)) * ((m : ℤ) - (j : ℤ)) by push_cast; ring,
        Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
  rw [hsum, ← Finset.mul_sum, sum_range_natAbs_centered_int]; ring

/-- `p1AnticanonicalWeights k c` has asymptotic triple $(2c, c, \lvert k\rvert / 2)$ relative to
$(n, a_0, a_1) = (1, 2, 1)$. -/
theorem hasEquivariantWeightAsymptotics_p1AnticanonicalWeights (k c : ℤ) :
    HasEquivariantWeightAsymptotics 1 2 1 (p1AnticanonicalWeights k c)
      (2 * (c : ℝ)) (c : ℝ) (|(k : ℝ)| / 2) := by
  refine ⟨le_rfl, zero_lt_two, 0, le_rfl, 0, le_rfl, 4 * |(k : ℝ)|,
    mul_nonneg (by norm_num) (abs_nonneg _), 1, le_rfl, fun m hm ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [weightSectionDim_p1AnticanonicalWeights]; push_cast
    rw [show (2 * (m : ℝ) + 1) - (2 * (m : ℝ) ^ 1 + 1 * (m : ℝ) ^ 0) = 0 by ring,
      abs_zero, mul_zero, zero_mul]
  · rw [weightTotal_p1AnticanonicalWeights]; push_cast
    rw [show (c : ℝ) * (m : ℝ) * (2 * (m : ℝ) + 1) -
      (2 * (c : ℝ) * (m : ℝ) ^ 2 + (c : ℝ) * (m : ℝ) ^ 1) = 0 by ring, abs_zero, zero_mul]
  · rw [weightCenteredL1_p1AnticanonicalWeights]
    have habs : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
      rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
    push_cast; rw [habs]
    have hdiff : |(k : ℝ)| * (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) -
        |(k : ℝ)| / 2 * (2 : ℝ) ^ 2 * (m : ℝ) ^ (2 * 1 + 1) =
        |(k : ℝ)| * (3 * (m : ℝ) ^ 2 + (m : ℝ)) := by ring
    have hpos : (0 : ℝ) ≤ 3 * (m : ℝ) ^ 2 + (m : ℝ) := by positivity
    rw [hdiff, abs_of_nonneg (mul_nonneg (abs_nonneg _) hpos)]
    have hm₁ : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    have hle : 3 * (m : ℝ) ^ 2 + (m : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hle (abs_nonneg (k : ℝ))]

/-- The Donaldson–Futaki invariant vanishes identically across $(b_0, b_1) = (2c, c)$. -/
@[simp, grind =] theorem donaldsonFutakiInvariant_p1AnticanonicalWeights (c : ℤ) :
    donaldsonFutakiInvariant 2 1 (2 * (c : ℝ)) (c : ℝ) = 0 := by
  simp only [donaldsonFutakiInvariant_def]; ring

/-- Asymptotic triple family $\{(2c, c, \lvert k\rvert / 2) \mid (k, c) \in \mathbb{Z}^2\}$ of torus
test configurations on $(\mathbb{CP}^1, \mathcal{O}(2))$. -/
noncomputable def p1AnticanonicalTriples : Set (ℝ × ℝ × ℝ) :=
  Set.range fun p : ℤ × ℤ ↦ (2 * (p.2 : ℝ), (p.2 : ℝ), |(p.1 : ℝ)| / 2)

/-- Membership characterization for `PaperLib.AlgebraicGeometry.p1AnticanonicalTriples`. -/
theorem mem_p1AnticanonicalTriples_iff {t : ℝ × ℝ × ℝ} :
    t ∈ p1AnticanonicalTriples ↔
      ∃ p : ℤ × ℤ, (2 * (p.2 : ℝ), (p.2 : ℝ), |(p.1 : ℝ)| / 2) = t := by rfl

/-- $(\mathbb{CP}^1, \mathcal{O}(2))$ is K-semistable on `p1AnticanonicalTriples`. -/
theorem isKSemistableOn_p1AnticanonicalTriples :
    IsKSemistableOn 2 1 p1AnticanonicalTriples := by
  refine ⟨zero_lt_two, ?_⟩; rintro _ ⟨⟨k, c⟩, rfl⟩; simp

/-- $(\mathbb{CP}^1, \mathcal{O}(2))$ is not strictly K-stable on `p1AnticanonicalTriples`, because
$(k, c) = (1, 0)$ has $\nu_1 = 1 / 2 > 0$ while $\mathrm{DF} = 0$. -/
theorem not_isKStableOn_p1AnticanonicalTriples :
    ¬ IsKStableOn 2 1 p1AnticanonicalTriples := by
  intro ⟨_, hpos⟩
  have hmem : ((0 : ℝ), (0 : ℝ), (1 : ℝ) / 2) ∈ p1AnticanonicalTriples := ⟨(1, 0), by norm_num⟩
  have hdf := hpos ((0 : ℝ), (0 : ℝ), (1 : ℝ) / 2) hmem (by norm_num)
  simp at hdf

/-- $(\mathbb{CP}^1, \mathcal{O}(2))$ is not uniformly K-stable on `p1AnticanonicalTriples`. -/
theorem not_isUniformlyKStableOn_p1AnticanonicalTriples :
    ¬ IsUniformlyKStableOn 2 1 p1AnticanonicalTriples := fun hunif ↦
  not_isKStableOn_p1AnticanonicalTriples
    (hunif.isKStableOn (by rintro _ ⟨⟨k, c⟩, rfl⟩; positivity))

/-- Two-step filtered weight configuration $W_m^{[r]} = m\,\delta_0 + (m + 1)\,\delta_{r m}$ at
$(n, a_0, a_1) = (1, 2, 1)$, modeling strictly uniformly K-stable degenerations. -/
noncomputable def twoStepWeights (r : ℕ) (m : ℕ) : ℤ →₀ ℕ :=
  Finsupp.single 0 m + Finsupp.single ((r : ℤ) * (m : ℤ)) (m + 1)

/-- Explicit two-atom formula for `PaperLib.AlgebraicGeometry.twoStepWeights`. -/
theorem twoStepWeights_def (r m : ℕ) :
    twoStepWeights r m = Finsupp.single 0 m + Finsupp.single ((r : ℤ) * (m : ℤ)) (m + 1) := by rfl

/-- Total section dimension of `twoStepWeights r m` equals `2 * m + 1`. -/
@[simp, grind =] theorem weightSectionDim_twoStepWeights (r m : ℕ) :
    weightSectionDim (twoStepWeights r m) = 2 * m + 1 := by
  rw [twoStepWeights_def, weightSectionDim_add, weightSectionDim_single, weightSectionDim_single]
  omega

/-- Total weight of `twoStepWeights r m` equals `r * m * (m + 1)`. -/
@[simp, grind =] theorem weightTotal_twoStepWeights (r m : ℕ) :
    weightTotal (twoStepWeights r m) = (r : ℤ) * (m : ℤ) * ((m : ℤ) + 1) := by
  rw [twoStepWeights_def, weightTotal_add, weightTotal_single, weightTotal_single]; push_cast; ring

/-- Centered $L^1$ deviation of `twoStepWeights r m` equals `2 * r * m ^ 2 * (m + 1)`. -/
@[simp, grind =] theorem weightCenteredL1_twoStepWeights (r m : ℕ) :
    weightCenteredL1 (twoStepWeights r m) = 2 * r * m ^ 2 * (m + 1) := by
  rw [weightCenteredL1_def, weightSectionDim_twoStepWeights, weightTotal_twoStepWeights,
    twoStepWeights_def, Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _),
    Finsupp.sum_single_index (mul_zero _), Finsupp.sum_single_index (mul_zero _)]
  rw [show ((0 : ℤ) * ((2 * m + 1 : ℕ) : ℤ) - (r : ℤ) * (m : ℤ) * ((m : ℤ) + 1)).natAbs =
      r * m * (m + 1) by
    rw [show (0 : ℤ) * ((2 * m + 1 : ℕ) : ℤ) - (r : ℤ) * (m : ℤ) * ((m : ℤ) + 1) =
      -((r * m * (m + 1) : ℕ) : ℤ) by push_cast; ring, Int.natAbs_neg, Int.natAbs_natCast]]
  rw [show ((r : ℤ) * (m : ℤ) * ((2 * m + 1 : ℕ) : ℤ) - (r : ℤ) * (m : ℤ) * ((m : ℤ) + 1)).natAbs =
      r * m ^ 2 by
    rw [show (r : ℤ) * (m : ℤ) * ((2 * m + 1 : ℕ) : ℤ) - (r : ℤ) * (m : ℤ) * ((m : ℤ) + 1) =
      ((r * m ^ 2 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]]
  ring

/-- `twoStepWeights r` has asymptotics $(r, r, r / 2)$ at $(n, a_0, a_1) = (1, 2, 1)$. -/
theorem hasEquivariantWeightAsymptotics_twoStepWeights (r : ℕ) :
    HasEquivariantWeightAsymptotics 1 2 1 (twoStepWeights r) (r : ℝ) (r : ℝ) ((r : ℝ) / 2) := by
  refine ⟨le_rfl, zero_lt_two, 0, le_rfl, 0, le_rfl, 2 * (r : ℝ), by positivity, 1, le_rfl,
    fun m _ ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [weightSectionDim_twoStepWeights]; push_cast
    rw [show (2 * (m : ℝ) + 1) - (2 * (m : ℝ) ^ 1 + 1 * (m : ℝ) ^ 0) = 0 by ring,
      abs_zero, mul_zero, zero_mul]
  · rw [weightTotal_twoStepWeights]; push_cast
    rw [show (r : ℝ) * (m : ℝ) * ((m : ℝ) + 1) -
      ((r : ℝ) * (m : ℝ) ^ 2 + (r : ℝ) * (m : ℝ) ^ 1) = 0 by ring, abs_zero, zero_mul]
  · rw [weightCenteredL1_twoStepWeights]; push_cast
    rw [show 2 * (r : ℝ) * (m : ℝ) ^ 2 * ((m : ℝ) + 1) -
      (r : ℝ) / 2 * (2 : ℝ) ^ 2 * (m : ℝ) ^ (2 * 1 + 1) =
      2 * (r : ℝ) * (m : ℝ) ^ (2 * 1) by ring, abs_of_nonneg (by positivity)]

/-- Infinite family $\{(r, r, r / 2) \mid r \in \mathbb{N}\}$ realized by `twoStepWeights`. -/
noncomputable def twoStepTriples : Set (ℝ × ℝ × ℝ) :=
  Set.range fun r : ℕ ↦ ((r : ℝ), (r : ℝ), (r : ℝ) / 2)

/-- Membership characterization for `PaperLib.AlgebraicGeometry.twoStepTriples`. -/
theorem mem_twoStepTriples_iff {t : ℝ × ℝ × ℝ} :
    t ∈ twoStepTriples ↔ ∃ r : ℕ, ((r : ℝ), (r : ℝ), (r : ℝ) / 2) = t := by rfl

/-- Strict uniform K-stability witness: $(a_0, a_1) = (2, 1)$ is uniformly K-stable on
`twoStepTriples` with coercivity constant $\delta = 1 > 0$ and strictly positive $\nu_1 > 0$. -/
theorem isUniformlyKStableOn_twoStepTriples :
    IsUniformlyKStableOn 2 1 twoStepTriples ∧ ∃ t ∈ twoStepTriples, 0 < t.2.2 := by
  refine ⟨⟨zero_lt_two, 1, zero_lt_one, ?_⟩, ⟨(1, 1, 1 / 2), ⟨1, by norm_num⟩, by norm_num⟩⟩
  rintro _ ⟨r, rfl⟩; simp only [donaldsonFutakiInvariant_def]; linarith

/-- Family $\{(0, \frac{1}{k + 1}, 1) \mid k \in \mathbb{N}\}$ separating strict K-stability from
uniform K-stability. -/
noncomputable def nonUniformKStableTriples : Set (ℝ × ℝ × ℝ) :=
  Set.range fun k : ℕ ↦ ((0 : ℝ), 1 / ((k : ℝ) + 1), (1 : ℝ))

/-- Membership characterization for `PaperLib.AlgebraicGeometry.nonUniformKStableTriples`. -/
theorem mem_nonUniformKStableTriples_iff {t : ℝ × ℝ × ℝ} :
    t ∈ nonUniformKStableTriples ↔
      ∃ k : ℕ, ((0 : ℝ), 1 / ((k : ℝ) + 1), (1 : ℝ)) = t := by rfl

/-- `nonUniformKStableTriples` is strictly K-stable for $(a_0, a_1) = (2, 1)$ yet fails to be
uniformly K-stable. -/
theorem isKStableOn_and_not_isUniformlyKStableOn_nonUniform :
    IsKStableOn 2 1 nonUniformKStableTriples ∧
      ¬ IsUniformlyKStableOn 2 1 nonUniformKStableTriples := by
  have hdf : ∀ k : ℕ,
      donaldsonFutakiInvariant 2 1 0 (1 / ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := fun k ↦ by
    simp only [donaldsonFutakiInvariant_def]; ring
  refine ⟨⟨⟨zero_lt_two, ?_⟩, ?_⟩, ?_⟩
  · rintro _ ⟨k, rfl⟩; rw [hdf]; positivity
  · rintro _ ⟨k, rfl⟩ _; rw [hdf]; positivity
  · rintro ⟨_, δ, hδ, hle⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    have h1 := hle ((0 : ℝ), 1 / ((k : ℝ) + 1), (1 : ℝ)) ⟨k, rfl⟩
    rw [hdf, mul_one] at h1
    have h2 : δ * ((k : ℝ) + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    linarith [(div_lt_iff₀ hδ).mp hk]

/-- Destabilized witness: $(-1, -1, 1/2)$ has $\mathrm{DF} = -1/2 < 0$, not K-semistable. -/
theorem not_isKSemistableOn_invertedTwoStep :
    ¬ IsKSemistableOn 2 1 {((-1 : ℝ), (-1 : ℝ), (1 : ℝ) / 2)} := by
  intro ⟨_, h⟩
  have h0 := h ((-1 : ℝ), (-1 : ℝ), (1 : ℝ) / 2) rfl
  norm_num [donaldsonFutakiInvariant_def] at h0

/-- Negative witness for `HasEquivariantWeightAsymptotics`: `p1AnticanonicalWeights 1 0` cannot have
$\nu_1 = 0$. -/
theorem not_hasEquivariantWeightAsymptotics_p1_zero_l1Norm :
    ¬ HasEquivariantWeightAsymptotics 1 2 1 (p1AnticanonicalWeights 1 0) 0 0 0 := by
  intro h
  have htrue := hasEquivariantWeightAsymptotics_p1AnticanonicalWeights 1 0
  simp only [Int.cast_zero, mul_zero, Int.cast_one, abs_one] at htrue
  have heq := h.l1Norm_unique htrue
  norm_num at heq

end P1AnticanonicalAndWitnesses

end PaperLib.AlgebraicGeometry
