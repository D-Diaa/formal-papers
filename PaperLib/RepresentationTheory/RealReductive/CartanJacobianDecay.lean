module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-!
# Cartan Jacobian Decay and Spherical Product Integrability on Codimension-One Unitary Pairs
This file develops the Cartan radial decomposition, restricted root-multiplicity half-sums,
exact hyperbolic-sine root-product Jacobian bounds, and polynomial-weighted spherical product
convergence for codimension-one indefinite unitary pairs `U(p₀, q₀) ≤ U(p₁, q₁)`, following
N. R. Wallach (*Real Reductive Groups I*, Section 2.4, and *II*, Section 7.1) and
R. Beuzart-Plessis (*Astérisque* 418, Section 2.4 and Proposition 2.4.1).
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.CartanJacobianDecay

open scoped Matrix ENNReal
/-! ### Section 1: Split Rank, Weyl Chambers, and Codimension-One Cartan Embedding -/
/-- Real split rank `r = min p q` of the indefinite unitary group `U(p, q)`. -/
def cjdSplitRank (p q : ℕ) : ℕ := min p q
/-- Anisotropic signature defect `max p q - min p q` guarded by `min p q ≤ max p q`. -/
def cjdAnisoDiff (p q : ℕ) : ℕ := max p q - min p q
/-- Positive indivisible restricted root count `r ^ 2` in split rank `r`. -/
def cjdIndivisibleDeg (r : ℕ) : ℕ := r ^ 2
/-- Finset of strictly ordered index pairs `(i, j)` with `i < j` in `Fin r`. -/
def cjdStrictPairs (r : ℕ) : Finset (Fin r × Fin r) :=
  Finset.filter (fun ij : Fin r × Fin r => ij.1 < ij.2) Finset.univ
/-- Real dimension `dim N` of the positive restricted root nilpotent subalgebra of `U(p, q)`. -/
def cjdNilpotentDim (p q : ℕ) : ℕ :=
  min p q * (2 * cjdAnisoDiff p q + 1) + 4 * (cjdStrictPairs (min p q)).card
/-- Coordinate `L¹` radial norm `∑ i, |H i|` on the split Cartan subalgebra `Fin r → ℝ`. -/
def cjdL1Norm {r : ℕ} (H : Fin r → ℝ) : ℝ := ∑ i : Fin r, |H i|
/-- Nonnegative coordinate orthant `{H | ∀ i, 0 ≤ H i}` in `Fin r → ℝ`. -/
def cjdNonnegOrthant (r : ℕ) : Set (Fin r → ℝ) := Set.pi Set.univ (fun _ => Set.Ici (0 : ℝ))
/-- Closed positive Weyl chamber `{H | (∀ i, 0 ≤ H i) ∧ Antitone H}` in split rank `r`. -/
def cjdClosedChamber (r : ℕ) : Set (Fin r → ℝ) := {H | (∀ i, 0 ≤ H i) ∧ Antitone H}
/-- Open positive Weyl chamber `{H | (∀ i, 0 < H i) ∧ StrictAnti H}` in split rank `r`. -/
def cjdOpenChamber (r : ℕ) : Set (Fin r → ℝ) := {H | (∀ i, 0 < H i) ∧ StrictAnti H}
/-- Codimension-one unitary pair predicate `U(p₀, q₀) ≤ U(p₁, q₁)`. -/
def IsCodimOneUnitaryPair (p₀ q₀ p₁ q₁ : ℕ) : Prop :=
  (p₁ = p₀ + 1 ∧ q₁ = q₀) ∨ (p₁ = p₀ ∧ q₁ = q₀ + 1)
/-- Incrementing the left signature entry produces a codimension-one unitary pair. -/
theorem cjd_codimOne_succ_left (p q : ℕ) : IsCodimOneUnitaryPair p q (p + 1) q :=
  Or.inl ⟨rfl, rfl⟩
/-- Canonical Cartan Lie-algebra embedding `(Fin r₀ → ℝ) → (Fin r₁ → ℝ)` extending by zero. -/
def cjdEmbedCartan (r₀ r₁ : ℕ) (H : Fin r₀ → ℝ) : Fin r₁ → ℝ :=
  fun j => if h : j.1 < r₀ then H ⟨j.1, h⟩ else 0
/-- Symmetry of the unitary split rank under exchanging `(p, q)`. -/
@[scoped simp] theorem cjd_splitRank_symm (p q : ℕ) : cjdSplitRank p q = cjdSplitRank q p :=
  Nat.min_comm p q
/-- The `L¹` radial norm vanishes at the origin of `Fin r → ℝ`. -/
@[scoped simp] theorem cjd_l1Norm_zero (r : ℕ) : cjdL1Norm (0 : Fin r → ℝ) = 0 := by
  simp [cjdL1Norm]
/-- Extending the zero Cartan vector produces the zero Cartan vector in target rank `r₁`. -/
@[scoped simp] theorem cjd_embedCartan_zero (r₀ r₁ : ℕ) : cjdEmbedCartan r₀ r₁ 0 = 0 :=
  funext (fun _ => by simp [cjdEmbedCartan])
private theorem cjd_priv_sum_dite_lt {M : Type*} [AddCommMonoid M] {r₀ r₁ : ℕ} (hr : r₀ ≤ r₁)
    (f : Fin r₀ → M) :
    (∑ j : Fin r₁, if h : j.1 < r₀ then f ⟨j.1, h⟩ else 0) = ∑ i : Fin r₀, f i := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.filter (fun j : Fin r₁ => j.1 < r₀)
    Finset.univ)) (fun _ _ hj => by simp_all)]
  exact (Finset.sum_bij (fun (i : Fin r₀) _ => (⟨i.1, lt_of_lt_of_le i.2 hr⟩ : Fin r₁))
    (fun i _ => by simp [i.2]) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ => by simp [i.2])).symm
/-- Guarded arithmetic identities relating `min p q`, `max p q`, and `cjdAnisoDiff p q`. -/
theorem cjd_anisoDiff_identities (p q : ℕ) : min p q ≤ max p q ∧ 2 * min p q + cjdAnisoDiff p q =
    p + q ∧ (cjdAnisoDiff p q : ℝ) = |(p : ℝ) - (q : ℝ)| := by
  unfold cjdAnisoDiff
  refine ⟨min_le_max, by omega, ?_⟩
  rcases le_total p q with hpq | hqp
  · rw [min_eq_left hpq, max_eq_right hpq, Nat.cast_sub hpq, abs_of_nonpos (sub_nonpos.mpr
      (Nat.cast_le.mpr hpq))]
    ring
  · rw [min_eq_right hqp, max_eq_left hqp, Nat.cast_sub hqp, abs_of_nonneg (sub_nonneg.mpr
      (Nat.cast_le.mpr hqp))]
/-- Exact combinatorial identity `r + 2 * #{(i, j) | i < j} = r ^ 2` for `cjdIndivisibleDeg r`. -/
theorem cjd_indivisibleDeg_card (r : ℕ) :
    r + 2 * (cjdStrictPairs r).card = cjdIndivisibleDeg r := by
  unfold cjdIndivisibleDeg cjdStrictPairs
  have huniv : (Finset.univ : Finset (Fin r × Fin r)).card = r ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin r × Fin r))) (fun ij => ij.1 = ij.2)
  have hdiag : (Finset.filter (fun ij : Fin r × Fin r => ij.1 = ij.2) Finset.univ).card = r := by
    rw [show Finset.filter (fun ij : Fin r × Fin r => ij.1 = ij.2) Finset.univ =
      Finset.image (fun i : Fin r => (i, i)) Finset.univ from Finset.ext (fun ⟨_, _⟩ => by
        simp [eq_comm]), Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    simp
  have hoff : (Finset.filter (fun ij : Fin r × Fin r => ¬ ij.1 = ij.2) Finset.univ).card =
      (Finset.filter (fun ij : Fin r × Fin r => ij.1 < ij.2) Finset.univ).card +
        (Finset.filter (fun ij : Fin r × Fin r => ij.2 < ij.1) Finset.univ).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun ⟨_, _⟩ h1 h2 => lt_asymm
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2))]
    refine congrArg Finset.card (Finset.ext (fun ⟨_, _⟩ => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ne_iff_lt_or_gt
  have hswap : (Finset.filter (fun ij : Fin r × Fin r => ij.2 < ij.1) Finset.univ).card =
      (Finset.filter (fun ij : Fin r × Fin r => ij.1 < ij.2) Finset.univ).card :=
    Finset.card_bij (fun ij _ => (ij.2, ij.1)) (fun ⟨_, _⟩ h => by simpa using h)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun ⟨a, b⟩ h => ⟨(b, a), by simpa using h, rfl⟩)
  omega
/-- Nonnegativity, subadditivity, orthant sum simplification, and continuity of `cjdL1Norm`. -/
theorem cjd_l1Norm_props {r : ℕ} (H₁ H₂ : Fin r → ℝ) : 0 ≤ cjdL1Norm H₁ ∧ cjdL1Norm (H₁ + H₂) ≤
    cjdL1Norm H₁ + cjdL1Norm H₂ ∧ (H₁ ∈ cjdNonnegOrthant r → cjdL1Norm H₁ = ∑ i : Fin r, H₁ i) ∧
    Continuous (cjdL1Norm (r := r)) := by
  refine ⟨Finset.sum_nonneg (fun i _ => abs_nonneg (H₁ i)), ?_, fun hH => Finset.sum_congr rfl
    (fun i _ => abs_of_nonneg (hH i (Set.mem_univ i))), ?_⟩
  · unfold cjdL1Norm
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => abs_add_le (H₁ i) (H₂ i))
  · unfold cjdL1Norm
    fun_prop
/-- Inclusion hierarchy and orthant Borel measurability on `Fin r → ℝ`. -/
theorem cjd_chamber_inclusions (r : ℕ) : cjdOpenChamber r ⊆ cjdClosedChamber r ∧
    cjdClosedChamber r ⊆ cjdNonnegOrthant r ∧ MeasurableSet (cjdNonnegOrthant r) :=
  ⟨fun _ hH => ⟨fun i => le_of_lt (hH.1 i), hH.2.antitone⟩, fun _ hH i _ => hH.1 i,
    MeasurableSet.univ_pi (fun _ => measurableSet_Ici)⟩
/-- Topological closedness and Borel measurability of `cjdClosedChamber r`. -/
theorem cjd_measurableSet_closedChamber (r : ℕ) :
    IsClosed (cjdClosedChamber r) ∧ MeasurableSet (cjdClosedChamber r) := by
  have hclosed : IsClosed (cjdClosedChamber r) := by
    rw [show cjdClosedChamber r = (⋂ i : Fin r, {H : Fin r → ℝ | 0 ≤ H i}) ∩
      ⋂ i : Fin r, ⋂ j : Fin r, {H : Fin r → ℝ | i ≤ j → H j ≤ H i} from
      Set.ext (fun _ => by simp [cjdClosedChamber, Antitone])]
    refine IsClosed.inter (isClosed_iInter (fun i => isClosed_le continuous_const
      (continuous_apply i))) (isClosed_iInter (fun i => isClosed_iInter (fun j => ?_)))
    by_cases hij : i ≤ j
    · simp only [hij, forall_true_left]
      exact isClosed_le (continuous_apply j) (continuous_apply i)
    · rw [show {H : Fin r → ℝ | i ≤ j → H j ≤ H i} = Set.univ from Set.ext (fun _ => by simp [hij])]
      exact isClosed_univ
  exact ⟨hclosed, hclosed.measurableSet⟩
/-- Topological openness and Borel measurability of `cjdOpenChamber r`. -/
theorem cjd_measurableSet_openChamber (r : ℕ) :
    IsOpen (cjdOpenChamber r) ∧ MeasurableSet (cjdOpenChamber r) := by
  have hopen : IsOpen (cjdOpenChamber r) := by
    rw [show cjdOpenChamber r = (⋂ i : Fin r, {H : Fin r → ℝ | 0 < H i}) ∩
      ⋂ i : Fin r, ⋂ j : Fin r, {H : Fin r → ℝ | i < j → H j < H i} from
      Set.ext (fun _ => by simp [cjdOpenChamber, StrictAnti])]
    refine IsOpen.inter (isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const
      (continuous_apply i))) (isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite
      (fun j => ?_)))
    by_cases hij : i < j
    · simp only [hij, forall_true_left]
      exact isOpen_lt (continuous_apply j) (continuous_apply i)
    · rw [show {H : Fin r → ℝ | i < j → H j < H i} = Set.univ from Set.ext (fun _ => by simp [hij])]
      exact isOpen_univ
  exact ⟨hopen, hopen.measurableSet⟩
/-- Dimension and split-rank bounds for every codimension-one unitary pair. -/
theorem cjd_codimOne_dim_and_rank {p₀ q₀ p₁ q₁ : ℕ} (hPair : IsCodimOneUnitaryPair p₀ q₀ p₁ q₁) :
    p₁ + q₁ = p₀ + q₀ + 1 ∧ cjdSplitRank p₀ q₀ ≤ cjdSplitRank p₁ q₁ ∧
      cjdSplitRank p₁ q₁ ≤ cjdSplitRank p₀ q₀ + 1 := by
  unfold cjdSplitRank
  rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by omega, by omega, by omega⟩
  · exact ⟨by omega, by omega, by omega⟩
/-- Chamber preservation under `cjdEmbedCartan`. -/
theorem cjd_embedCartan_closedChamber (r₀ r₁ : ℕ) {H : Fin r₀ → ℝ} (hH : H ∈ cjdClosedChamber r₀) :
    cjdEmbedCartan r₀ r₁ H ∈ cjdClosedChamber r₁ := by
  refine ⟨fun j => ?_, fun j₁ j₂ hj₁₂ => ?_⟩
  · unfold cjdEmbedCartan
    split_ifs with hj
    · exact hH.1 ⟨j.1, hj⟩
    · exact le_rfl
  · unfold cjdEmbedCartan
    split_ifs with h₂ h₁ h₁'
    · exact hH.2 (Fin.mk_le_mk.mpr hj₁₂)
    · exact False.elim (h₁ (lt_of_le_of_lt hj₁₂ h₂))
    · exact hH.1 ⟨j₁.1, h₁'⟩
    · exact le_rfl
/-- Norm preservation and continuity of `cjdEmbedCartan` when `r₀ ≤ r₁`. -/
theorem cjd_embedCartan_norm_and_cont {r₀ r₁ : ℕ} (hr : r₀ ≤ r₁) : Continuous (cjdEmbedCartan r₀
    r₁) ∧ Measurable (cjdEmbedCartan r₀ r₁) ∧
    ∀ H : Fin r₀ → ℝ, cjdL1Norm (cjdEmbedCartan r₀ r₁ H) = cjdL1Norm H := by
  have hcont : Continuous (cjdEmbedCartan r₀ r₁) := by
    refine continuous_pi (fun j => ?_)
    unfold cjdEmbedCartan
    split_ifs with hj
    · exact continuous_apply (⟨j.1, hj⟩ : Fin r₀)
    · exact continuous_const
  refine ⟨hcont, hcont.measurable, fun H => ?_⟩
  unfold cjdL1Norm cjdEmbedCartan
  rw [show (∑ j : Fin r₁, |if h : j.1 < r₀ then H ⟨j.1, h⟩ else 0|) =
    ∑ j : Fin r₁, if h : j.1 < r₀ then |H ⟨j.1, h⟩| else 0 from
    Finset.sum_congr rfl (fun _ _ => by
      split_ifs
      · rfl
      · exact abs_zero)]
  exact cjd_priv_sum_dite_lt hr (fun i => |H i|)
/-! ### Section 2: Restricted Half-Sums, Root Multiplicities, and Codimension-One Excess -/
/-- Restricted positive-root half-sum linear functional `ρ_{p,q}` on `Fin r → ℝ` defined in `ℝ`. -/
def cjdHalfSumRho (p q r : ℕ) : (Fin r → ℝ) →ₗ[ℝ] ℝ where
  toFun H := ∑ i : Fin r, (((p : ℝ) + (q : ℝ) - 1 - 2 * (i.1 : ℝ)) * H i)
  map_add' _ _ := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
/-- Restricted positive root-multiplicity sum `∑_{α ∈ Σ⁺} m_α α(H)` on `U(p, q)`. -/
def cjdRootMultSum (p q : ℕ) (H : Fin (min p q) → ℝ) : ℝ :=
  (∑ i : Fin (min p q), (2 * |(p : ℝ) - (q : ℝ)| * H i + 2 * H i)) +
    ∑ ij ∈ cjdStrictPairs (min p q), (2 * (H ij.1 - H ij.2) + 2 * (H ij.1 + H ij.2))
/-- Characteristic-zero field half-sum linear functional `(2 : K)⁻¹ * ∑ m_α α(H)`. -/
noncomputable def cjdHalfSumField {K : Type*} [Field K] [CharZero K] (p q : ℕ) :
    (Fin (min p q) → K) →ₗ[K] K where
  toFun H := (((Units.mk0 (2 : K) two_ne_zero)⁻¹ : Kˣ) : K) *
    ((∑ i : Fin (min p q), (2 * ((cjdAnisoDiff p q : ℕ) : K) * H i + 2 * H i)) +
      ∑ ij ∈ cjdStrictPairs (min p q), (2 * (H ij.1 - H ij.2) + 2 * (H ij.1 + H ij.2)))
  map_add' _ _ := by
    simp only [Pi.add_apply]
    rw [← mul_add, add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact congrArg _ (congrArg₂ (· + ·) (Finset.sum_congr rfl (fun _ _ => by ring))
      (Finset.sum_congr rfl (fun _ _ => by ring)))
  map_smul' c H := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_left_comm c, mul_add c, Finset.mul_sum, Finset.mul_sum]
    exact congrArg _ (congrArg₂ (· + ·) (Finset.sum_congr rfl (fun _ _ => by ring))
      (Finset.sum_congr rfl (fun _ _ => by ring)))
/-- Evaluation simp rule for `cjdHalfSumRho`. -/
@[scoped simp] theorem cjd_halfSumRho_apply (p q r : ℕ) (H : Fin r → ℝ) :
    cjdHalfSumRho p q r H = ∑ i : Fin r, (((p : ℝ) + (q : ℝ) - 1 - 2 * (i.1 : ℝ)) * H i) := rfl
private theorem cjd_priv_medium_root_sum {R : Type*} [CommRing R] (r : ℕ) (H : Fin r → R) :
    (∑ ij ∈ cjdStrictPairs r, (2 * (H ij.1 - H ij.2) + 2 * (H ij.1 + H ij.2))) =
      ∑ i : Fin r, 4 * ((r : R) - 1 - (i.1 : R)) * H i := by
  unfold cjdStrictPairs
  rw [Finset.sum_filter, show (∑ ij : Fin r × Fin r,
    if ij.1 < ij.2 then 2 * (H ij.1 - H ij.2) + 2 * (H ij.1 + H ij.2) else 0) =
    ∑ ij : Fin r × Fin r, if ij.1 < ij.2 then 4 * H ij.1 else 0 from
    Finset.sum_congr rfl (fun _ _ => by
      split_ifs
      · ring
      · rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only
  rw [← Finset.sum_filter, show Finset.filter (fun j : Fin r => i < j) Finset.univ = Finset.Ioi i
    from Finset.ext (fun _ => by simp), Finset.sum_const, nsmul_eq_mul, Fin.card_Ioi,
    show r - 1 - i.1 = r - (i.1 + 1) by omega, Nat.cast_sub i.2]
  push_cast
  ring
/-- Exact root-multiplicity identity `2 * ρ_{p,q}(H) = ∑_{α ∈ Σ⁺} m_α α(H)` on `U(p, q)`. -/
theorem cjd_two_mul_halfSumRho_eq_roots (p q : ℕ) (H : Fin (min p q) → ℝ) :
    2 * cjdHalfSumRho p q (min p q) H = cjdRootMultSum p q H := by
  unfold cjdRootMultSum
  rw [cjd_halfSumRho_apply, cjd_priv_medium_root_sum (min p q) H,
    ← (cjd_anisoDiff_identities p q).2.2, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hpq := congrArg (Nat.cast (R := ℝ)) (cjd_anisoDiff_identities p q).2.1
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hpq
  exact Finset.sum_congr rfl (fun i _ => by linear_combination (2 * H i) * hpq.symm)
/-- Generic characteristic-zero field half-sum identity exercising `[CharZero K]` on `(2 : K)⁻¹`. -/
theorem cjd_halfSumField_eq_formula {K : Type*} [Field K] [CharZero K] (p q : ℕ)
    (H : Fin (min p q) → K) : cjdHalfSumField p q H =
      ∑ i : Fin (min p q), (((p : K) + (q : K) - 1 - 2 * (i.1 : K)) * H i) ∧
    (2 : K)⁻¹ * ((∑ i : Fin (min p q), (2 * ((cjdAnisoDiff p q : ℕ) : K) * H i + 2 * H i)) +
      ∑ ij ∈ cjdStrictPairs (min p q), (2 * (H ij.1 - H ij.2) + 2 * (H ij.1 + H ij.2))) =
      cjdHalfSumField p q H := by
  have hval : cjdHalfSumField p q H = (2 : K)⁻¹ * ((∑ i : Fin (min p q),
      (2 * ((cjdAnisoDiff p q : ℕ) : K) * H i + 2 * H i)) +
      ∑ ij ∈ cjdStrictPairs (min p q), (2 * (H ij.1 - H ij.2) + 2 * (H ij.1 + H ij.2))) := by
    simp [cjdHalfSumField]
  refine ⟨?_, hval.symm⟩
  rw [hval, cjd_priv_medium_root_sum (min p q) H, ← Finset.sum_add_distrib]
  have hpq := congrArg (Nat.cast (R := K)) (cjd_anisoDiff_identities p q).2.1
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hpq
  rw [show (∑ x : Fin (min p q), ((2 * ((cjdAnisoDiff p q : ℕ) : K) * H x + 2 * H x) +
      4 * (((min p q : ℕ) : K) - 1 - (x.1 : K)) * H x)) =
    2 * ∑ i : Fin (min p q), (((p : K) + (q : K) - 1 - 2 * (i.1 : K)) * H i) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by linear_combination (2 * H i) * hpq),
    ← mul_assoc, inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0), one_mul]
/-- Beuzart-Plessis's exact codimension-one half-sum restriction identities in both forms. -/
theorem cjd_halfSumRho_sub_restrict {p₀ q₀ p₁ q₁ r₀ r₁ : ℕ} (hdim : p₁ + q₁ = p₀ + q₀ + 1)
    (hr : r₀ ≤ r₁) (H : Fin r₀ → ℝ) : cjdHalfSumRho p₁ q₁ r₁ (cjdEmbedCartan r₀ r₁ H) -
    cjdHalfSumRho p₀ q₀ r₀ H = ∑ i : Fin r₀, H i ∧ cjdHalfSumRho p₁ q₁ r₁
    (cjdEmbedCartan r₀ r₁ H) + cjdHalfSumRho p₀ q₀ r₀ H - 2 * cjdHalfSumRho p₀ q₀ r₀ H =
    ∑ i : Fin r₀, H i := by
  have hsub : cjdHalfSumRho p₁ q₁ r₁ (cjdEmbedCartan r₀ r₁ H) - cjdHalfSumRho p₀ q₀ r₀ H =
      ∑ i : Fin r₀, H i := by
    rw [cjd_halfSumRho_apply, cjd_halfSumRho_apply]
    unfold cjdEmbedCartan
    rw [show (∑ j : Fin r₁, (((p₁ : ℝ) + (q₁ : ℝ) - 1 - 2 * (j.1 : ℝ)) *
        if h : j.1 < r₀ then H ⟨j.1, h⟩ else 0)) = ∑ j : Fin r₁, if h : j.1 < r₀ then
        (((p₁ : ℝ) + (q₁ : ℝ) - 1 - 2 * (j.1 : ℝ)) * H ⟨j.1, h⟩) else 0 from
      Finset.sum_congr rfl (fun _ _ => by
        split_ifs
        · rfl
        · exact mul_zero _),
      cjd_priv_sum_dite_lt hr (fun i => ((p₁ : ℝ) + (q₁ : ℝ) - 1 - 2 * (i.1 : ℝ)) * H i),
      ← Finset.sum_sub_distrib]
    have hcast := congrArg (Nat.cast (R := ℝ)) hdim
    simp only [Nat.cast_add, Nat.cast_one] at hcast
    exact Finset.sum_congr rfl (fun i _ => by linear_combination (H i) * hcast)
  exact ⟨hsub, by linarith⟩
/-- Specialization of the exact half-sum restriction excess to `IsCodimOneUnitaryPair`. -/
theorem cjd_codimOne_halfSum_excess {p₀ q₀ p₁ q₁ : ℕ} (hPair : IsCodimOneUnitaryPair p₀ q₀ p₁ q₁)
    (H : Fin (min p₀ q₀) → ℝ) : cjdHalfSumRho p₁ q₁ (min p₁ q₁) (cjdEmbedCartan (min p₀ q₀)
    (min p₁ q₁) H) + cjdHalfSumRho p₀ q₀ (min p₀ q₀) H - 2 * cjdHalfSumRho p₀ q₀ (min p₀ q₀) H =
    ∑ i : Fin (min p₀ q₀), H i :=
  (cjd_halfSumRho_sub_restrict (cjd_codimOne_dim_and_rank hPair).1
    (cjd_codimOne_dim_and_rank hPair).2.1 H).2
/-- Strict positivity of the restriction excess `∑ i, H i` on Weyl chamber vectors. -/
theorem cjd_chamber_excess_pos {r₀ : ℕ} (H : Fin r₀ → ℝ) :
    (H ∈ cjdClosedChamber r₀ → H ≠ 0 → 0 < ∑ i : Fin r₀, H i) ∧
      (1 ≤ r₀ → H ∈ cjdOpenChamber r₀ → 0 < ∑ i : Fin r₀, H i) := by
  refine ⟨fun hH hne => ?_, fun hr₀ hOpen => Finset.sum_pos' (fun i _ => le_of_lt (hOpen.1 i))
    ⟨⟨0, hr₀⟩, Finset.mem_univ _, hOpen.1 ⟨0, hr₀⟩⟩⟩
  by_contra hnp
  exact hne (funext (fun i => le_antisymm (le_of_not_gt (fun hi =>
    hnp (Finset.sum_pos' (fun j _ => hH.1 j) ⟨i, Finset.mem_univ i, hi⟩))) (hH.1 i)))
/-! ### Section 3: Block-Unitary Matrix Embedding and Hyperbolic Cartan Boosts -/
/-- Diagonal Hermitian signature matrix with `p` entries `+1` and `q` entries `-1`. -/
def cjdSignatureMat (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) ℂ :=
  Matrix.diagonal (fun i : Fin (p + q) => if i.1 < p then (1 : ℂ) else (-1 : ℂ))
/-- Indefinite Hermitian unitary invariance predicate `Mᴴ * I_{p,q} * M = I_{p,q}`. -/
def IsCjdIndefUnitary (p q : ℕ) (M : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) : Prop :=
  Mᴴ * cjdSignatureMat p q * M = cjdSignatureMat p q
/-- Hyperbolic Cartan boost matrix `exp(H) ∈ U(p, q)` coupling `k < min p q` with `p + k`. -/
noncomputable def cjdCartanBoost (p q : ℕ) (H : Fin (min p q) → ℝ) :
    Matrix (Fin (p + q)) (Fin (p + q)) ℂ := fun a b =>
  let θ : ℝ := if ha : a.1 < min p q then H ⟨a.1, ha⟩ else if hp : p ≤ a.1 ∧ a.1 < p + min p q
    then H ⟨a.1 - p, Nat.sub_lt_left_of_lt_add hp.1 hp.2⟩ else 0
  let pa : Fin (p + q) := if ha : a.1 < min p q then ⟨p + a.1, Nat.add_lt_add_left
    (lt_of_lt_of_le ha (min_le_right p q)) p⟩ else if hp : p ≤ a.1 ∧ a.1 < p + min p q then
    ⟨a.1 - p, lt_of_lt_of_le (Nat.sub_lt_left_of_lt_add hp.1 hp.2) (le_trans (min_le_left p q)
      (Nat.le_add_right p q))⟩ else a
  (if a = b then (Real.cosh θ : ℂ) else 0) + (if pa = b then (Real.sinh θ : ℂ) else 0)
/-- Block-unitary matrix embedding extending by `1` at the extra anisotropic coordinate `p₀`. -/
def cjdEmbedUnitaryMat (p₀ q₀ : ℕ) (M : Matrix (Fin (p₀ + q₀)) (Fin (p₀ + q₀)) ℂ) :
    Matrix (Fin (p₀ + 1 + q₀)) (Fin (p₀ + 1 + q₀)) ℂ := fun a b =>
  if ha : a.1 = p₀ then (if b.1 = p₀ then 1 else 0) else if hb : b.1 = p₀ then 0
  else M (if ha' : a.1 < p₀ then ⟨a.1, by omega⟩ else ⟨a.1 - 1, by omega⟩)
    (if hb' : b.1 < p₀ then ⟨b.1, by omega⟩ else ⟨b.1 - 1, by omega⟩)
private def cjd_priv_boostAngle (p q : ℕ) (H : Fin (min p q) → ℝ) (a : Fin (p + q)) : ℝ :=
  if ha : a.1 < min p q then H ⟨a.1, ha⟩ else if hp : p ≤ a.1 ∧ a.1 < p + min p q then
    H ⟨a.1 - p, Nat.sub_lt_left_of_lt_add hp.1 hp.2⟩ else 0
private def cjd_priv_boostPartner (p q : ℕ) (a : Fin (p + q)) : Fin (p + q) :=
  if ha : a.1 < min p q then ⟨p + a.1, Nat.add_lt_add_left (lt_of_lt_of_le ha (min_le_right p q)) p⟩
  else if hp : p ≤ a.1 ∧ a.1 < p + min p q then ⟨a.1 - p, lt_of_lt_of_le
    (Nat.sub_lt_left_of_lt_add hp.1 hp.2) (le_trans (min_le_left p q) (Nat.le_add_right p q))⟩
  else a
private theorem cjd_priv_boost_eq (p q : ℕ) (H : Fin (min p q) → ℝ) (a b : Fin (p + q)) :
    cjdCartanBoost p q H a b =
      (if a = b then (Real.cosh (cjd_priv_boostAngle p q H a) : ℂ) else 0) +
      (if cjd_priv_boostPartner p q a = b then (Real.sinh (cjd_priv_boostAngle p q H a) : ℂ) else 0)
    := rfl
private def cjd_priv_idxLift (p₀ q₀ : ℕ) (u : Fin (p₀ + q₀)) : Fin (p₀ + 1 + q₀) :=
  if u.1 < p₀ then ⟨u.1, by omega⟩ else ⟨u.1 + 1, by omega⟩
private theorem cjd_priv_idxLift_props (p₀ q₀ : ℕ) : Function.Injective (cjd_priv_idxLift p₀ q₀) ∧
    (∀ u, (cjd_priv_idxLift p₀ q₀ u).1 ≠ p₀) ∧
    ∀ a : Fin (p₀ + 1 + q₀), a = ⟨p₀, by omega⟩ ∨ ∃ u, a = cjd_priv_idxLift p₀ q₀ u := by
  refine ⟨fun u v huv => ?_, fun u => ?_, fun a => ?_⟩
  · unfold cjd_priv_idxLift at huv
    split_ifs at huv with hu hv
    · exact Fin.ext (Fin.mk.inj huv)
    · exact absurd (Fin.mk.inj huv) (by omega)
    · exact absurd (Fin.mk.inj huv) (by omega)
    · have hval := Fin.mk.inj huv
      exact Fin.ext (by omega)
  · by_cases hu : u.1 < p₀
    · simp [cjd_priv_idxLift, hu, Nat.ne_of_lt hu]
    · simp [cjd_priv_idxLift, hu, show u.1 + 1 ≠ p₀ by omega]
  · by_cases ha : a.1 = p₀
    · exact Or.inl (Fin.ext ha)
    · right
      by_cases halt : a.1 < p₀
      · exact ⟨⟨a.1, by omega⟩, by simp [cjd_priv_idxLift, halt]⟩
      · refine ⟨⟨a.1 - 1, by omega⟩, ?_⟩
        simp only [cjd_priv_idxLift, show ¬ (a.1 - 1 < p₀) by omega, ↓reduceIte]
        exact Fin.ext (Nat.sub_add_cancel (by omega)).symm
private theorem cjd_priv_mat_ext {p₀ q₀ : ℕ} {X Y : Matrix (Fin (p₀ + 1 + q₀)) (Fin (p₀ + 1 + q₀))
    ℂ} (hmm : X ⟨p₀, by omega⟩ ⟨p₀, by omega⟩ = Y ⟨p₀, by omega⟩ ⟨p₀, by omega⟩) (hmv : ∀ v, X ⟨p₀,
    by omega⟩ (cjd_priv_idxLift p₀ q₀ v) = Y ⟨p₀, by omega⟩ (cjd_priv_idxLift p₀ q₀ v)) (hum : ∀ u,
    X (cjd_priv_idxLift p₀ q₀ u) ⟨p₀, by omega⟩ = Y (cjd_priv_idxLift p₀ q₀ u) ⟨p₀, by omega⟩)
    (huv : ∀ u v, X (cjd_priv_idxLift p₀ q₀ u) (cjd_priv_idxLift p₀ q₀ v) =
      Y (cjd_priv_idxLift p₀ q₀ u) (cjd_priv_idxLift p₀ q₀ v)) : X = Y := by
  have hl := (cjd_priv_idxLift_props p₀ q₀).2.2
  ext a b
  rcases hl a with rfl | ⟨u, rfl⟩
  · rcases hl b with rfl | ⟨v, rfl⟩
    · exact hmm
    · exact hmv v
  · rcases hl b with rfl | ⟨v, rfl⟩
    · exact hum u
    · exact huv u v
private theorem cjd_priv_embed_entries (p₀ q₀ : ℕ) (M : Matrix (Fin (p₀ + q₀)) (Fin (p₀ + q₀)) ℂ) :
    (∀ u v, cjdEmbedUnitaryMat p₀ q₀ M (cjd_priv_idxLift p₀ q₀ u) (cjd_priv_idxLift p₀ q₀ v) =
      M u v) ∧ (∀ b, cjdEmbedUnitaryMat p₀ q₀ M ⟨p₀, by omega⟩ b = if b.1 = p₀ then 1 else 0) ∧
    (∀ a, cjdEmbedUnitaryMat p₀ q₀ M a ⟨p₀, by omega⟩ = if a.1 = p₀ then 1 else 0) := by
  have hl := (cjd_priv_idxLift_props p₀ q₀).2.1
  have hproj : ∀ (u : Fin (p₀ + q₀)) (hne : ¬ (cjd_priv_idxLift p₀ q₀ u).1 = p₀),
      (if h : (cjd_priv_idxLift p₀ q₀ u).1 < p₀ then (⟨(cjd_priv_idxLift p₀ q₀ u).1, by omega⟩ :
        Fin (p₀ + q₀)) else ⟨(cjd_priv_idxLift p₀ q₀ u).1 - 1, by omega⟩) = u := by
    intro u _
    unfold cjd_priv_idxLift
    by_cases hu : u.1 < p₀
    · simp [hu]
    · simp [hu, show ¬ (u.1 + 1 < p₀) by omega]
  refine ⟨fun u v => ?_, fun b => by simp [cjdEmbedUnitaryMat], fun a => ?_⟩
  · simp only [cjdEmbedUnitaryMat, hl u, hl v, ↓reduceDIte]
    exact congrArg₂ M (hproj u (hl u)) (hproj v (hl v))
  · by_cases ha : a.1 = p₀
    · simp [cjdEmbedUnitaryMat, ha]
    · simp [cjdEmbedUnitaryMat, ha]
/-- Algebraic homomorphism properties of `cjdEmbedUnitaryMat`. -/
theorem cjd_embedUnitaryMat_algebra (p₀ q₀ : ℕ) (A B : Matrix (Fin (p₀ + q₀)) (Fin (p₀ + q₀)) ℂ) :
    cjdEmbedUnitaryMat p₀ q₀ 1 = 1 ∧ cjdEmbedUnitaryMat p₀ q₀ (A * B) = cjdEmbedUnitaryMat p₀ q₀ A
    * cjdEmbedUnitaryMat p₀ q₀ B ∧ (cjdEmbedUnitaryMat p₀ q₀ A)ᴴ = cjdEmbedUnitaryMat p₀ q₀ Aᴴ ∧
    Function.Injective (cjdEmbedUnitaryMat p₀ q₀) := by
  have hl := cjd_priv_idxLift_props p₀ q₀
  have hlm : ∀ u, cjd_priv_idxLift p₀ q₀ u ≠ ⟨p₀, by omega⟩ :=
    fun u h => hl.2.1 u (congrArg Fin.val h)
  have he1 := cjd_priv_embed_entries p₀ q₀ 1
  have heA := cjd_priv_embed_entries p₀ q₀ A
  have heB := cjd_priv_embed_entries p₀ q₀ B
  have heAB := cjd_priv_embed_entries p₀ q₀ (A * B)
  have heAH := cjd_priv_embed_entries p₀ q₀ Aᴴ
  have hsplit : ∀ f : Fin (p₀ + 1 + q₀) → ℂ, (∑ c : Fin (p₀ + 1 + q₀), f c) =
      f ⟨p₀, by omega⟩ + ∑ w : Fin (p₀ + q₀), f (cjd_priv_idxLift p₀ q₀ w) := fun f => by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (⟨p₀, by omega⟩ : Fin _))]
    refine congrArg (f _ + ·) (Finset.sum_bij (fun w _ => cjd_priv_idxLift p₀ q₀ w) (fun w _ =>
      Finset.mem_erase.mpr ⟨hlm w, Finset.mem_univ _⟩) (fun _ _ _ _ h => hl.1 h) (fun c hc => ?_)
      (fun _ _ => rfl)).symm
    rcases hl.2.2 c with rfl | ⟨w, rfl⟩
    · exact False.elim ((Finset.mem_erase.mp hc).1 rfl)
    · exact ⟨w, Finset.mem_univ w, rfl⟩
  refine ⟨cjd_priv_mat_ext (by simp [he1.2.1]) (fun v => by simp [he1.2.1, hl.2.1 v, (hlm v).symm])
      (fun u => by simp [he1.2.2, hl.2.1 u, hlm u])
      (fun u v => by simp [he1.1, Matrix.one_apply, hl.1.eq_iff]),
    cjd_priv_mat_ext (by simp [Matrix.mul_apply, hsplit, heAB.2.1, heA.2.1, heB.2.2, hl.2.1])
      (fun v => by simp [Matrix.mul_apply, hsplit, heAB.2.1, heA.2.1, heB.2.1, hl.2.1])
      (fun u => by simp [Matrix.mul_apply, hsplit, heAB.2.2, heA.2.2, heB.2.2, hl.2.1])
      (fun u v => by
        rw [Matrix.mul_apply, hsplit, heAB.1, heA.2.2,
          show (if (cjd_priv_idxLift p₀ q₀ u).1 = p₀ then (1 : ℂ) else 0) = 0 by simp [hl.2.1 u],
          zero_mul, zero_add, Matrix.mul_apply]
        exact Finset.sum_congr rfl (fun _ _ => by rw [heA.1, heB.1])),
    cjd_priv_mat_ext (by simp [Matrix.conjTranspose_apply, heA.2.1, heAH.2.1])
      (fun v => by simp [Matrix.conjTranspose_apply, heA.2.2, heAH.2.1, hl.2.1 v])
      (fun u => by simp [Matrix.conjTranspose_apply, heA.2.1, heAH.2.2, hl.2.1 u])
      (fun u v => by rw [Matrix.conjTranspose_apply, heA.1, heAH.1, Matrix.conjTranspose_apply]),
    fun M₁ M₂ hEq => Matrix.ext (fun u v => by
      have h := congrFun (congrFun hEq (cjd_priv_idxLift p₀ q₀ u)) (cjd_priv_idxLift p₀ q₀ v)
      rwa [(cjd_priv_embed_entries p₀ q₀ M₁).1 u v, (cjd_priv_embed_entries p₀ q₀ M₂).1 u v] at h)⟩
/-- Signature preservation and indefinite-unitary equivalence under `cjdEmbedUnitaryMat`. -/
theorem cjd_embedUnitaryMat_indefUnitary (p₀ q₀ : ℕ)
    (M : Matrix (Fin (p₀ + q₀)) (Fin (p₀ + q₀)) ℂ) :
    cjdEmbedUnitaryMat p₀ q₀ (cjdSignatureMat p₀ q₀) = cjdSignatureMat (p₀ + 1) q₀ ∧
      (IsCjdIndefUnitary (p₀ + 1) q₀ (cjdEmbedUnitaryMat p₀ q₀ M) ↔ IsCjdIndefUnitary p₀ q₀ M) := by
  have hl := cjd_priv_idxLift_props p₀ q₀
  have hlm : ∀ u, cjd_priv_idxLift p₀ q₀ u ≠ ⟨p₀, by omega⟩ :=
    fun u h => hl.2.1 u (congrArg Fin.val h)
  have heS := cjd_priv_embed_entries p₀ q₀ (cjdSignatureMat p₀ q₀)
  have hsig : cjdEmbedUnitaryMat p₀ q₀ (cjdSignatureMat p₀ q₀) = cjdSignatureMat (p₀ + 1) q₀ :=
    cjd_priv_mat_ext (by
        rw [heS.2.1]
        simp [cjdSignatureMat])
      (fun v => by
        rw [heS.2.1]
        simp [hl.2.1 v, cjdSignatureMat, Matrix.diagonal_apply_ne _ (hlm v).symm])
      (fun u => by
        rw [heS.2.2]
        simp [hl.2.1 u, cjdSignatureMat, Matrix.diagonal_apply_ne _ (hlm u)])
      (fun u v => by
        rw [heS.1]
        by_cases huv : u = v
        · subst huv
          unfold cjdSignatureMat cjd_priv_idxLift
          split_ifs with hu
          · simp only [Matrix.diagonal_apply_eq, hu, show u.1 < p₀ + 1 by omega, ↓reduceIte]
          · simp only [Matrix.diagonal_apply_eq, hu, show ¬ (u.1 + 1 < p₀ + 1) by omega, ↓reduceIte]
        · simp [cjdSignatureMat, Matrix.diagonal_apply_ne _ huv, Matrix.diagonal_apply_ne _
            (fun h => huv (hl.1 h))])
  refine ⟨hsig, ?_⟩
  unfold IsCjdIndefUnitary
  rw [← hsig, (cjd_embedUnitaryMat_algebra p₀ q₀ M M).2.2.1,
    ← (cjd_embedUnitaryMat_algebra p₀ q₀ Mᴴ (cjdSignatureMat p₀ q₀)).2.1,
    ← (cjd_embedUnitaryMat_algebra p₀ q₀ (Mᴴ * cjdSignatureMat p₀ q₀) M).2.1]
  exact (cjd_embedUnitaryMat_algebra p₀ q₀ M M).2.2.2.eq_iff
private theorem cjd_priv_boost_involution (p q : ℕ) (H : Fin (min p q) → ℝ) (a : Fin (p + q)) :
    cjd_priv_boostPartner p q (cjd_priv_boostPartner p q a) = a ∧
      cjd_priv_boostAngle p q H (cjd_priv_boostPartner p q a) = cjd_priv_boostAngle p q H a := by
  have hm1 : min p q ≤ p := min_le_left p q
  have hm2 : min p q ≤ q := min_le_right p q
  by_cases ha : a.1 < min p q
  · simp only [cjd_priv_boostPartner, cjd_priv_boostAngle, ha, ↓reduceDIte,
      show ¬ (p + a.1 < min p q) by omega, show p ≤ p + a.1 ∧ p + a.1 < p + min p q by omega,
      and_self]
    exact ⟨Fin.ext (Nat.add_sub_cancel_left p a.1),
      congrArg H (Fin.ext (Nat.add_sub_cancel_left p a.1))⟩
  · by_cases hp : p ≤ a.1 ∧ a.1 < p + min p q
    · simp only [cjd_priv_boostPartner, cjd_priv_boostAngle, ha, hp, and_self, ↓reduceDIte,
        show a.1 - p < min p q by omega]
      exact ⟨Fin.ext (Nat.add_sub_of_le hp.1), trivial⟩
    · simp [cjd_priv_boostPartner, cjd_priv_boostAngle, ha, hp]
private theorem cjd_priv_boost_sig_flip (p q : ℕ) (H : Fin (min p q) → ℝ) (a : Fin (p + q)) :
    (if (cjd_priv_boostPartner p q a).1 < p then (1 : ℂ) else -1) *
      (Real.sinh (cjd_priv_boostAngle p q H a) : ℂ) =
    -(if a.1 < p then (1 : ℂ) else -1) * (Real.sinh (cjd_priv_boostAngle p q H a) : ℂ) := by
  have hm1 : min p q ≤ p := min_le_left p q
  unfold cjd_priv_boostPartner cjd_priv_boostAngle
  by_cases ha : a.1 < min p q
  · simp [ha, show a.1 < p from lt_of_lt_of_le ha hm1, show ¬ (p + a.1 < p) by omega]
  · by_cases hp : p ≤ a.1 ∧ a.1 < p + min p q
    · simp [ha, hp, show ¬ (a.1 < p) by omega,
        show a.1 - p < p from lt_of_lt_of_le (Nat.sub_lt_left_of_lt_add hp.1 hp.2) hm1]
    · simp [ha, hp]
/-- Hyperbolic Cartan boost identity at `0`, self-adjointness, and `U(p, q)` membership. -/
theorem cjd_cartanBoost_unitary (p q : ℕ) (H : Fin (min p q) → ℝ) : cjdCartanBoost p q 0 = 1 ∧
    (cjdCartanBoost p q H)ᴴ = cjdCartanBoost p q H ∧ IsCjdIndefUnitary p q (cjdCartanBoost p q H)
    := by
  have hconj : (cjdCartanBoost p q H)ᴴ = cjdCartanBoost p q H := by
    ext a b
    rw [Matrix.conjTranspose_apply, cjd_priv_boost_eq, cjd_priv_boost_eq, star_add]
    have hiff : (cjd_priv_boostPartner p q b = a) ↔ (cjd_priv_boostPartner p q a = b) :=
      ⟨fun h => by rw [← h, (cjd_priv_boost_involution p q H b).1],
       fun h => by rw [← h, (cjd_priv_boost_involution p q H a).1]⟩
    congr 1
    · by_cases hab : b = a
      · simp [hab, -Complex.ofReal_cosh]
      · simp [hab, Ne.symm hab]
    · by_cases hpart : cjd_priv_boostPartner p q a = b
      · have hang : cjd_priv_boostAngle p q H b = cjd_priv_boostAngle p q H a := by
          rw [← hpart, (cjd_priv_boost_involution p q H a).2]
        simp [hpart, hiff.mpr hpart, hang, -Complex.ofReal_sinh]
      · simp [hpart, show cjd_priv_boostPartner p q b ≠ a from fun h => hpart (hiff.mp h)]
  refine ⟨Matrix.ext (fun _ _ => by
      simp [cjd_priv_boost_eq, cjd_priv_boostAngle, Matrix.one_apply]), hconj, ?_⟩
  unfold IsCjdIndefUnitary
  rw [hconj]
  ext a b
  rw [Matrix.mul_apply]
  simp_rw [show ∀ x, (cjdCartanBoost p q H * cjdSignatureMat p q) a x = cjdCartanBoost p q H a x *
    (if x.1 < p then (1 : ℂ) else -1) from fun x => Matrix.mul_diagonal _ _ a x, cjd_priv_boost_eq,
    add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
  simp only [↓reduceIte]
  rw [(cjd_priv_boost_involution p q H a).1, (cjd_priv_boost_involution p q H a).2]
  have hflip := cjd_priv_boost_sig_flip p q H a
  have hcsC : (Real.cosh (cjd_priv_boostAngle p q H a) : ℂ) ^ 2 -
      (Real.sinh (cjd_priv_boostAngle p q H a) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq (cjd_priv_boostAngle p q H a)
  by_cases hab : a = b
  · subst hab
    by_cases hpa : cjd_priv_boostPartner p q a = a
    · have hθ0 : cjd_priv_boostAngle p q H a = 0 := by
        unfold cjd_priv_boostAngle
        unfold cjd_priv_boostPartner at hpa
        split_ifs at hpa ⊢
        · exact absurd (show p + a.1 = a.1 from congrArg Fin.val hpa) (by omega)
        · exact absurd (show a.1 - p = a.1 from congrArg Fin.val hpa) (by omega)
        · rfl
      rw [hθ0]
      simp [hpa, cjdSignatureMat]
    · simp only [↓reduceIte, hpa, cjdSignatureMat, Matrix.diagonal_apply_eq]
      linear_combination (Real.sinh (cjd_priv_boostAngle p q H a) : ℂ) * hflip +
        (if a.1 < p then (1 : ℂ) else -1) * hcsC
  · simp only [hab, ↓reduceIte, cjdSignatureMat, Matrix.diagonal_apply_ne _ hab]
    by_cases hpb : cjd_priv_boostPartner p q a = b
    · subst hpb
      simp only [↓reduceIte]
      linear_combination (Real.cosh (cjd_priv_boostAngle p q H a) : ℂ) * hflip
    · simp [hpb]
/-- Exact Cartan boost intertwining theorem between `cjdEmbedUnitaryMat` and `cjdEmbedCartan`. -/
theorem cjd_embedUnitaryMat_cartanBoost (p₀ q₀ : ℕ) (H : Fin (min p₀ q₀) → ℝ) : cjdEmbedUnitaryMat
    p₀ q₀ (cjdCartanBoost p₀ q₀ H) = cjdCartanBoost (p₀ + 1) q₀ (cjdEmbedCartan (min p₀ q₀) (min
    (p₀ + 1) q₀) H) := by
  have hl := cjd_priv_idxLift_props p₀ q₀
  have hlm : ∀ u, cjd_priv_idxLift p₀ q₀ u ≠ ⟨p₀, by omega⟩ :=
    fun u h => hl.2.1 u (congrArg Fin.val h)
  have heB := cjd_priv_embed_entries p₀ q₀ (cjdCartanBoost p₀ q₀ H)
  have hmid : cjd_priv_boostAngle (p₀ + 1) q₀ (cjdEmbedCartan (min p₀ q₀) (min (p₀ + 1) q₀) H)
      ⟨p₀, by omega⟩ = 0 := by
    unfold cjd_priv_boostAngle cjdEmbedCartan
    by_cases hm : p₀ < min (p₀ + 1) q₀
    · simp [hm, not_lt.mpr (min_le_left p₀ q₀)]
    · simp [hm]
  have hlift : ∀ u : Fin (p₀ + q₀), cjd_priv_boostAngle (p₀ + 1) q₀ (cjdEmbedCartan (min p₀ q₀)
      (min (p₀ + 1) q₀) H) (cjd_priv_idxLift p₀ q₀ u) = cjd_priv_boostAngle p₀ q₀ H u ∧
      (cjd_priv_boostAngle p₀ q₀ H u ≠ 0 → cjd_priv_boostPartner (p₀ + 1) q₀
        (cjd_priv_idxLift p₀ q₀ u) = cjd_priv_idxLift p₀ q₀ (cjd_priv_boostPartner p₀ q₀ u)) :=
    fun u => by
      unfold cjd_priv_boostAngle cjd_priv_boostPartner cjd_priv_idxLift cjdEmbedCartan
      by_cases hu_p : u.1 < p₀
      · simp only [hu_p, ↓reduceIte]
        by_cases hu_m : u.1 < min p₀ q₀
        · simp only [hu_m, show u.1 < min (p₀ + 1) q₀ by omega, ↓reduceDIte,
            show ¬ (p₀ + u.1 < p₀) by omega, ↓reduceIte]
          exact ⟨trivial, fun _ => Fin.ext (Nat.add_right_comm p₀ 1 u.1)⟩
        · simp only [hu_m, show ¬ (u.1 < min (p₀ + 1) q₀) by omega,
            show ¬ (p₀ ≤ u.1 ∧ u.1 < p₀ + min p₀ q₀) by omega,
            show ¬ (p₀ + 1 ≤ u.1 ∧ u.1 < p₀ + 1 + min (p₀ + 1) q₀) by omega, ↓reduceDIte]
          exact ⟨trivial, fun h => False.elim (h rfl)⟩
      · simp only [hu_p, ↓reduceIte, show ¬ (u.1 + 1 < min (p₀ + 1) q₀) by omega,
          show ¬ (u.1 < min p₀ q₀) by omega, ↓reduceDIte]
        by_cases hp0 : p₀ ≤ u.1 ∧ u.1 < p₀ + min p₀ q₀
        · have hp1 : p₀ + 1 ≤ u.1 + 1 ∧ u.1 + 1 < p₀ + 1 + min (p₀ + 1) q₀ := by omega
          have hlt0 : u.1 + 1 - (p₀ + 1) < min p₀ q₀ := by omega
          simp only [hp0, hp1, and_self, hlt0, ↓reduceDIte, show u.1 - p₀ < p₀ by omega, ↓reduceIte]
          exact ⟨congrArg H (Fin.ext (Nat.succ_sub_succ_eq_sub u.1 p₀)),
            fun _ => Fin.ext (Nat.succ_sub_succ_eq_sub u.1 p₀)⟩
        · simp only [hp0, ↓reduceDIte]
          by_cases hp1 : p₀ + 1 ≤ u.1 + 1 ∧ u.1 + 1 < p₀ + 1 + min (p₀ + 1) q₀
          · simp only [hp1, and_self, show ¬ (u.1 + 1 - (p₀ + 1) < min p₀ q₀) by omega, ↓reduceDIte]
            exact ⟨trivial, fun h => False.elim (h rfl)⟩
          · simp only [hp1, ↓reduceDIte]
            exact ⟨trivial, fun h => False.elim (h rfl)⟩
  refine cjd_priv_mat_ext (by simp [heB.2.1, cjd_priv_boost_eq, hmid])
    (fun v => by simp [heB.2.1, cjd_priv_boost_eq, hmid, hl.2.1 v, (hlm v).symm])
    (fun u => ?_) (fun u v => ?_)
  · rw [heB.2.2, cjd_priv_boost_eq, (hlift u).1]
    simp only [hl.2.1 u, hlm u, ↓reduceIte, zero_add]
    by_cases h0 : cjd_priv_boostAngle p₀ q₀ H u = 0
    · simp [h0]
    · simp [(hlift u).2 h0, hlm]
  · rw [heB.1, cjd_priv_boost_eq, cjd_priv_boost_eq, (hlift u).1]
    simp only [hl.1.eq_iff]
    congr 1
    by_cases h0 : cjd_priv_boostAngle p₀ q₀ H u = 0
    · simp [h0]
    · rw [(hlift u).2 h0]
      simp only [hl.1.eq_iff]
/-! ### Section 4: Exact `sinh` Root-Product Jacobian and `K₀ A₀⁺ K₀` Integral Formula -/
/-- Exact hyperbolic-sine root-product Cartan Jacobian `J₀(exp H)` for `U(p₀, q₀)`. -/
noncomputable def cjdSinhJacobian (p₀ q₀ : ℕ) (H : Fin (min p₀ q₀) → ℝ) : ℝ :=
  (∏ i : Fin (min p₀ q₀), Real.sinh (H i) ^ (2 * cjdAnisoDiff p₀ q₀) * Real.sinh (2 * H i)) *
    ∏ ij ∈ cjdStrictPairs (min p₀ q₀),
      Real.sinh (H ij.1 - H ij.2) ^ 2 * Real.sinh (H ij.1 + H ij.2) ^ 2
/-- Uncurried Cartan multiplication map `((k₁, k₂), H) ↦ cartanMul k₁ H k₂`. -/
def cjdCartanTupleMap {K₀ G₀ : Type*} (p₀ q₀ : ℕ) (cartanMul : K₀ → (Fin (min p₀ q₀) → ℝ) → K₀ →
    G₀) (z : (K₀ × K₀) × (Fin (min p₀ q₀) → ℝ)) : G₀ := cartanMul z.1.1 z.2 z.1.2
/-- Evaluation formula for `cjdCartanTupleMap` on a pair-and-chamber tuple. -/
@[scoped simp] theorem cjd_cartanTupleMap_apply {K₀ G₀ : Type*} (p₀ q₀ : ℕ)
    (cartanMul : K₀ → (Fin (min p₀ q₀) → ℝ) → K₀ → G₀) (k₁ k₂ : K₀)
    (H : Fin (min p₀ q₀) → ℝ) :
    cjdCartanTupleMap p₀ q₀ cartanMul ((k₁, k₂), H) = cartanMul k₁ H k₂ := rfl
/-- Radial Weyl-chamber measure weighted by `c₀ * J₀(exp H)` on `cjdClosedChamber`. -/
noncomputable def cjdRadialMeasure (p₀ q₀ : ℕ) (c₀ : ℝ) :
    MeasureTheory.Measure (Fin (min p₀ q₀) → ℝ) :=
  (MeasureTheory.volume.restrict (cjdClosedChamber (min p₀ q₀))).withDensity
    (fun H => ENNReal.ofReal (c₀ * cjdSinhJacobian p₀ q₀ H))
/-- Sigma-finiteness of the Jacobian-weighted radial Weyl-chamber measure. -/
scoped instance instSigmaFiniteCjdRadial (p₀ q₀ : ℕ) (c₀ : ℝ) :
    MeasureTheory.SigmaFinite (cjdRadialMeasure p₀ q₀ c₀) :=
  MeasureTheory.SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
/-- Concrete Cartan `K₀ A₀⁺ K₀` Haar measure on `G₀`. -/
noncomputable def cjdHaarMeasure {K₀ G₀ : Type*} [MeasurableSpace K₀] [MeasurableSpace G₀]
    (p₀ q₀ : ℕ) (μK : MeasureTheory.Measure K₀)
    (cartanMul : K₀ → (Fin (min p₀ q₀) → ℝ) → K₀ → G₀) (c₀ : ℝ) : MeasureTheory.Measure G₀ :=
  MeasureTheory.Measure.map (cjdCartanTupleMap p₀ q₀ cartanMul)
    ((μK.prod μK).prod (cjdRadialMeasure p₀ q₀ c₀))
/-- Nonnegativity, open-chamber positivity, continuity, and measurability of `cjdSinhJacobian`. -/
theorem cjd_sinhJacobian_sign_and_meas (p₀ q₀ : ℕ) : (∀ H ∈ cjdClosedChamber (min p₀ q₀), 0 ≤
    cjdSinhJacobian p₀ q₀ H) ∧ (∀ H ∈ cjdOpenChamber (min p₀ q₀), 0 < cjdSinhJacobian p₀ q₀ H) ∧
    Continuous (cjdSinhJacobian p₀ q₀) ∧ Measurable (cjdSinhJacobian p₀ q₀) := by
  have hcont : Continuous (cjdSinhJacobian p₀ q₀) := by
    unfold cjdSinhJacobian
    fun_prop
  refine ⟨fun H hH => mul_nonneg (Finset.prod_nonneg (fun i _ => mul_nonneg (pow_nonneg
    (Real.sinh_nonneg_iff.mpr (hH.1 i)) _) (Real.sinh_nonneg_iff.mpr (by linarith [hH.1 i]))))
    (Finset.prod_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))), fun H hH => mul_pos
    (Finset.prod_pos (fun i _ => mul_pos (pow_pos (Real.sinh_pos_iff.mpr (hH.1 i)) _)
    (Real.sinh_pos_iff.mpr (by linarith [hH.1 i])))) (Finset.prod_pos (fun ij hij => ?_)), hcont,
    hcont.measurable⟩
  simp only [cjdStrictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij
  exact mul_pos (pow_pos (Real.sinh_pos_iff.mpr (sub_pos.mpr (hH.2 hij))) 2) (pow_pos
    (Real.sinh_pos_iff.mpr (add_pos (hH.1 ij.1) (hH.1 ij.2))) 2)
/-- Root-hyperplane vanishing and open-chamber characterization of `cjdSinhJacobian`. -/
theorem cjd_sinhJacobian_hyperplanes (p₀ q₀ : ℕ) (H : Fin (min p₀ q₀) → ℝ) : (∀ i : Fin (min p₀
    q₀), H i = 0 → cjdSinhJacobian p₀ q₀ H = 0) ∧ (∀ i j : Fin (min p₀ q₀), i < j → H i = H j →
    cjdSinhJacobian p₀ q₀ H = 0) ∧ (H ∈ cjdClosedChamber (min p₀ q₀) → (0 < cjdSinhJacobian p₀ q₀ H
    ↔ H ∈ cjdOpenChamber (min p₀ q₀))) := by
  have hz₁ : ∀ i : Fin (min p₀ q₀), H i = 0 → cjdSinhJacobian p₀ q₀ H = 0 := fun i hi => by
    unfold cjdSinhJacobian
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
  have hz₂ : ∀ i j : Fin (min p₀ q₀), i < j → H i = H j → cjdSinhJacobian p₀ q₀ H = 0 :=
    fun i j hij heq => by
      unfold cjdSinhJacobian
      rw [Finset.prod_eq_zero (i := (i, j)) (by simp [cjdStrictPairs, hij]) (by simp [heq]),
        mul_zero]
  refine ⟨hz₁, hz₂, fun hClosed => ⟨fun hPos => ?_, (cjd_sinhJacobian_sign_and_meas p₀ q₀).2.1 H⟩⟩
  exact ⟨fun i => lt_of_le_of_ne (hClosed.1 i) (fun h0 => (ne_of_gt hPos) (hz₁ i h0.symm)), fun i j
    hij => lt_of_le_of_ne (hClosed.2 (le_of_lt hij)) (fun heq => (ne_of_gt hPos) (hz₂ i j hij
    heq.symm))⟩
private theorem cjd_priv_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f
    i) (hfg : ∀ i ∈ s, f i ≤ g i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s)) (ih (fun i hi => hf i
      (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))) (le_trans (hf a
      (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))
private theorem cjd_priv_prod_le_exp_sum {ι : Type*} (s : Finset ι) {f b : ι → ℝ} (m : ℕ) (hf : ∀ i
    ∈ s, 0 ≤ f i) (hfb : ∀ i ∈ s, (2 : ℝ) ^ m * f i ≤ Real.exp (b i)) : (2 : ℝ) ^ (m * s.card) *
    (∏ i ∈ s, f i) ≤ Real.exp (∑ i ∈ s, b i) := by
  rw [pow_mul, ← Finset.prod_const, ← Finset.prod_mul_distrib, Real.exp_sum]
  exact cjd_priv_prod_le_prod s (fun i hi => mul_nonneg (by positivity) (hf i hi)) hfb
private theorem cjd_priv_two_sinh_le_exp {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 2 * Real.sinh x ∧ 2 * Real.sinh x ≤ Real.exp x := by
  refine ⟨mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr hx), ?_⟩
  rw [Real.sinh_eq]
  linarith [Real.exp_pos (-x)]
/-- Sharpened Wallach Jacobian upper bound `J₀(exp H) ≤ 2^{-dim N₀} * e^{2 ρ₀(H)}`. -/
theorem cjd_sinhJacobian_sharp_le_exp (p₀ q₀ : ℕ) {H : Fin (min p₀ q₀) → ℝ} (hH : H ∈
    cjdClosedChamber (min p₀ q₀)) : cjdSinhJacobian p₀ q₀ H ≤ ((2 : ℝ) ^ cjdNilpotentDim p₀ q₀)⁻¹ *
    Real.exp (2 * cjdHalfSumRho p₀ q₀ (min p₀ q₀) H) := by
  let δ₀ := cjdAnisoDiff p₀ q₀
  have hpow₁ : (2 : ℝ) ^ ((2 * δ₀ + 1) * (Finset.univ : Finset (Fin (min p₀ q₀))).card) *
      (∏ i : Fin (min p₀ q₀), Real.sinh (H i) ^ (2 * δ₀) * Real.sinh (2 * H i)) ≤
      Real.exp (∑ i : Fin (min p₀ q₀), (2 * |(p₀ : ℝ) - (q₀ : ℝ)| * H i + 2 * H i)) := by
    refine cjd_priv_prod_le_exp_sum Finset.univ (2 * δ₀ + 1) (fun i _ => mul_nonneg (pow_nonneg
      (Real.sinh_nonneg_iff.mpr (hH.1 i)) _) (Real.sinh_nonneg_iff.mpr (by linarith [hH.1 i])))
      (fun i _ => ?_)
    have hs1 := cjd_priv_two_sinh_le_exp (hH.1 i)
    have hs2 := cjd_priv_two_sinh_le_exp (by linarith [hH.1 i] : 0 ≤ 2 * H i)
    have hexp_pow : (Real.exp (H i)) ^ (2 * δ₀) = Real.exp (2 * (δ₀ : ℝ) * H i) := by
      rw [← Real.exp_nat_mul]
      push_cast
      ring
    rw [pow_succ, ← mul_assoc, mul_right_comm ((2 : ℝ) ^ (2 * δ₀)), ← mul_pow, mul_assoc,
      ← (cjd_anisoDiff_identities p₀ q₀).2.2, Real.exp_add, ← hexp_pow]
    exact mul_le_mul (pow_le_pow_left₀ hs1.1 hs1.2 _) hs2.2 hs2.1 (by positivity)
  have hpow₂ : (2 : ℝ) ^ (4 * (cjdStrictPairs (min p₀ q₀)).card) * (∏ ij ∈ cjdStrictPairs
      (min p₀ q₀), Real.sinh (H ij.1 - H ij.2) ^ 2 * Real.sinh (H ij.1 + H ij.2) ^ 2) ≤
      Real.exp (∑ ij ∈ cjdStrictPairs (min p₀ q₀), (2 * (H ij.1 - H ij.2) +
        2 * (H ij.1 + H ij.2))) := by
    refine cjd_priv_prod_le_exp_sum (cjdStrictPairs (min p₀ q₀)) 4 (fun _ _ => mul_nonneg
      (sq_nonneg _) (sq_nonneg _)) (fun ij hij => ?_)
    simp only [cjdStrictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    have h1 := cjd_priv_two_sinh_le_exp (sub_nonneg.mpr (hH.2 (le_of_lt hij)))
    have h2 := cjd_priv_two_sinh_le_exp (add_nonneg (hH.1 ij.1) (hH.1 ij.2))
    rw [show (2 : ℝ) ^ 4 * (Real.sinh (H ij.1 - H ij.2) ^ 2 * Real.sinh (H ij.1 + H ij.2) ^ 2) =
      (2 * Real.sinh (H ij.1 - H ij.2)) ^ 2 * (2 * Real.sinh (H ij.1 + H ij.2)) ^ 2 by ring,
      Real.exp_add, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_nat_mul]
    exact mul_le_mul (pow_le_pow_left₀ h1.1 h1.2 2) (pow_le_pow_left₀ h2.1 h2.2 2)
      (pow_nonneg h2.1 2) (by positivity)
  rw [Finset.card_univ, Fintype.card_fin, Nat.mul_comm] at hpow₁
  have hmul : (2 : ℝ) ^ cjdNilpotentDim p₀ q₀ * cjdSinhJacobian p₀ q₀ H ≤
      Real.exp (2 * cjdHalfSumRho p₀ q₀ (min p₀ q₀) H) := by
    rw [cjd_two_mul_halfSumRho_eq_roots, cjdRootMultSum, Real.exp_add, show (2 : ℝ) ^
      cjdNilpotentDim p₀ q₀ * cjdSinhJacobian p₀ q₀ H = ((2 : ℝ) ^ (min p₀ q₀ * (2 * δ₀ + 1)) *
      ∏ i : Fin (min p₀ q₀), Real.sinh (H i) ^ (2 * δ₀) * Real.sinh (2 * H i)) *
      ((2 : ℝ) ^ (4 * (cjdStrictPairs (min p₀ q₀)).card) * ∏ ij ∈ cjdStrictPairs (min p₀ q₀),
        Real.sinh (H ij.1 - H ij.2) ^ 2 * Real.sinh (H ij.1 + H ij.2) ^ 2) by
          unfold cjdNilpotentDim cjdSinhJacobian
          rw [pow_add]
          ring]
    exact mul_le_mul hpow₁ hpow₂ (mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)))) (by positivity)
  exact le_of_eq_of_le (by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul])
    (mul_le_mul_of_nonneg_left hmul (by positivity))
/-- Wallach's exponential Jacobian upper bound `cjdSinhJacobian p₀ q₀ H ≤ exp(2 * ρ_{U₀}(H))`. -/
theorem cjd_sinhJacobian_le_exp (p₀ q₀ : ℕ) {H : Fin (min p₀ q₀) → ℝ} (hH : H ∈ cjdClosedChamber
    (min p₀ q₀)) : cjdSinhJacobian p₀ q₀ H ≤ Real.exp (2 * cjdHalfSumRho p₀ q₀ (min p₀ q₀) H) :=
  le_trans (cjd_sinhJacobian_sharp_le_exp p₀ q₀ hH) (mul_le_of_le_one_left
    (le_of_lt (Real.exp_pos _)) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))))
/-- Wallach's concrete Cartan `K₀ A₀⁺ K₀` integral decomposition theorem. -/
theorem cjd_cartan_integral_eq {K₀ G₀ : Type*} [MeasurableSpace K₀] [MeasurableSpace G₀] (p₀ q₀ :
    ℕ) (μK : MeasureTheory.Measure K₀) [MeasureTheory.IsProbabilityMeasure μK] (cartanMul : K₀ →
    (Fin (min p₀ q₀) → ℝ) → K₀ → G₀) (hMul : Measurable (cjdCartanTupleMap p₀ q₀ cartanMul)) {c₀ :
    ℝ} (hc₀ : 0 < c₀) {f : G₀ → ℝ} (hf : MeasureTheory.Integrable f (cjdHaarMeasure p₀ q₀ μK
    cartanMul c₀)) : ∫ h, f h ∂(cjdHaarMeasure p₀ q₀ μK cartanMul c₀) = c₀ * ∫ H in
    cjdClosedChamber (min p₀ q₀), (∫ kk : K₀ × K₀, f (cartanMul kk.1 H kk.2) ∂(μK.prod μK)) *
    cjdSinhJacobian p₀ q₀ H := by
  unfold cjdHaarMeasure
  rw [MeasureTheory.integral_map hMul.aemeasurable hf.aestronglyMeasurable,
    MeasureTheory.integral_prod_symm (fun z => f (cjdCartanTupleMap p₀ q₀ cartanMul z))
    ((MeasureTheory.integrable_map_measure hf.aestronglyMeasurable hMul.aemeasurable).mp hf)]
  unfold cjdRadialMeasure
  have hw_meas : Measurable (fun H => ENNReal.ofReal (c₀ * cjdSinhJacobian p₀ q₀ H)) :=
    (measurable_const.mul (cjd_sinhJacobian_sign_and_meas p₀ q₀).2.2.2).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hw_meas (Filter.Eventually.of_forall (fun _ =>
    ENNReal.ofReal_lt_top)), MeasureTheory.setIntegral_congr_fun
    (cjd_measurableSet_closedChamber (min p₀ q₀)).2 (fun H hH => show
      (ENNReal.ofReal (c₀ * cjdSinhJacobian p₀ q₀ H)).toReal •
        (∫ kk : K₀ × K₀, f (cjdCartanTupleMap p₀ q₀ cartanMul (kk, H)) ∂(μK.prod μK)) =
      c₀ * ((∫ kk : K₀ × K₀, f (cartanMul kk.1 H kk.2) ∂(μK.prod μK)) * cjdSinhJacobian p₀ q₀ H) by
        have hJ := mul_nonneg (le_of_lt hc₀) ((cjd_sinhJacobian_sign_and_meas p₀ q₀).1 H hH)
        simp only [smul_eq_mul, ENNReal.toReal_ofReal hJ, cjdCartanTupleMap]
        ring), MeasureTheory.integral_const_mul]
/-- Radial reduction of the `K₀ A₀⁺ K₀` integral for `K₀`-bi-invariant functions. -/
theorem cjd_cartan_integral_biInv {K₀ G₀ : Type*} [MeasurableSpace K₀] [MeasurableSpace G₀] (p₀ q₀
    : ℕ) (μK : MeasureTheory.Measure K₀) [MeasureTheory.IsProbabilityMeasure μK] (cartanMul : K₀ →
    (Fin (min p₀ q₀) → ℝ) → K₀ → G₀) (hMul : Measurable (cjdCartanTupleMap p₀ q₀ cartanMul)) {c₀ :
    ℝ} (hc₀ : 0 < c₀) {f : G₀ → ℝ} {F : (Fin (min p₀ q₀) → ℝ) → ℝ} (hf : MeasureTheory.Integrable f
    (cjdHaarMeasure p₀ q₀ μK cartanMul c₀)) (hBi : ∀ k₁ H k₂, f (cartanMul k₁ H k₂) = F H) : ∫ h, f
    h ∂(cjdHaarMeasure p₀ q₀ μK cartanMul c₀) = c₀ * ∫ H in cjdClosedChamber (min p₀ q₀), F H *
    cjdSinhJacobian p₀ q₀ H := by
  rw [cjd_cartan_integral_eq p₀ q₀ μK cartanMul hMul hc₀ hf]
  refine congrArg (c₀ * ·) (MeasureTheory.setIntegral_congr_fun (cjd_measurableSet_closedChamber
    (min p₀ q₀)).2 (fun H _ => ?_))
  simp_rw [hBi]
  rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
/-! ### Section 5: Polynomial-Exponential Chamber Integrability and Explicit `Ξ_{U(p,q)}` -/
/-- One-dimensional polynomial-exponential Lebesgue integrability on `[0, ∞)` with Gamma bound. -/
theorem cjd_poly_exp_Ici_integrable (k : ℕ) : MeasureTheory.IntegrableOn (fun x : ℝ => (1 + x) ^ k
    * Real.exp (-x)) (Set.Ici (0 : ℝ)) MeasureTheory.volume ∧ (∫ x in Set.Ici (0 : ℝ), (1 + x) ^ k
    * Real.exp (-x)) ≤ Real.exp 1 * (Nat.factorial k : ℝ) := by
  have hs_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hgamma_conv : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ k)
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
    (Real.GammaIntegral_convergent hs_pos).congr_fun (fun _ _ => by
      dsimp only
      rw [add_sub_cancel_right, Real.rpow_natCast]) measurableSet_Ioi
  have hgamma_val : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ k) = (Nat.factorial k : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial k, Real.Gamma_eq_integral hs_pos]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun _ _ => by
      rw [add_sub_cancel_right, Real.rpow_natCast])
  let g : ℝ → ℝ := Set.indicator (Set.Ioi (0 : ℝ)) (fun u => Real.exp (-u) * u ^ k)
  have hg_shift : MeasureTheory.Integrable (fun x : ℝ => Real.exp 1 * g (1 + x))
    MeasureTheory.volume := (((MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mpr
    hgamma_conv).comp_add_left 1).const_mul (Real.exp 1)
  let f₀ : ℝ → ℝ := Set.indicator (Set.Ici (0 : ℝ)) (fun x => (1 + x) ^ k * Real.exp (-x))
  have hdom : ∀ x : ℝ, 0 ≤ f₀ x ∧ f₀ x ≤ Real.exp 1 * g (1 + x) := fun x => by
    unfold f₀ g
    by_cases hx : x ∈ Set.Ici (0 : ℝ)
    · have hx_le : (0 : ℝ) ≤ x := hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith) : 1 + x ∈
        Set.Ioi (0 : ℝ))]
      refine ⟨by positivity, le_of_eq ?_⟩
      rw [← mul_assoc, ← Real.exp_add, show (1 : ℝ) + -(1 + x) = -x by ring]
      ring
    · rw [Set.indicator_of_notMem hx]
      refine ⟨le_rfl, mul_nonneg (le_of_lt (Real.exp_pos 1)) (Set.indicator_nonneg
        (fun _ (hu : 0 < _) => by positivity) _)⟩
  have hf₀_int : MeasureTheory.Integrable f₀ MeasureTheory.volume :=
    hg_shift.mono' (Measurable.aestronglyMeasurable
      (Measurable.indicator (by fun_prop) measurableSet_Ici))
      (Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (hdom x).1]
        exact (hdom x).2))
  refine ⟨(MeasureTheory.integrable_indicator_iff measurableSet_Ici).mp hf₀_int, ?_⟩
  rw [← MeasureTheory.integral_indicator measurableSet_Ici]
  refine le_trans (MeasureTheory.integral_mono hf₀_int hg_shift (fun x => (hdom x).2)) (le_of_eq ?_)
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add_left_eq_self g 1,
    MeasureTheory.integral_indicator measurableSet_Ioi, hgamma_val]
private theorem cjd_priv_one_add_sum_le_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s,
    0 ≤ f i) : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem
      hi))
    nlinarith [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
/-- Multi-dimensional polynomial-exponential Lebesgue integrability on `cjdClosedChamber r`. -/
theorem cjd_chamber_poly_exp_integrable (r D : ℕ) : MeasureTheory.IntegrableOn (fun H : Fin r → ℝ
    => (1 + cjdL1Norm H) ^ D * Real.exp (-∑ i : Fin r, H i)) (cjdNonnegOrthant r)
    MeasureTheory.volume ∧ MeasureTheory.IntegrableOn (fun H : Fin r → ℝ => (1 + cjdL1Norm H) ^ D *
    Real.exp (-∑ i : Fin r, H i)) (cjdClosedChamber r) MeasureTheory.volume ∧ 0 ≤ (∫ H in
    cjdClosedChamber r, (1 + cjdL1Norm H) ^ D * Real.exp (-∑ i : Fin r, H i)) ∧ (∫ H in
    cjdClosedChamber r, (1 + cjdL1Norm H) ^ D * Real.exp (-∑ i : Fin r, H i)) ≤ (Real.exp 1 *
    (Nat.factorial D : ℝ)) ^ r := by
  let g₁ : ℝ → ℝ := Set.indicator (Set.Ici (0 : ℝ)) (fun x => (1 + x) ^ D * Real.exp (-x))
  have h1d := cjd_poly_exp_Ici_integrable D
  have hprod_int : MeasureTheory.Integrable (fun H : Fin r → ℝ => ∏ i : Fin r, g₁ (H i))
      MeasureTheory.volume := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fintype_prod (fun _ =>
      (MeasureTheory.integrable_indicator_iff measurableSet_Ici).mpr h1d.1)
  let F₀ : (Fin r → ℝ) → ℝ := Set.indicator (cjdNonnegOrthant r) (fun H => (1 + cjdL1Norm H) ^ D *
    Real.exp (-∑ i : Fin r, H i))
  have hF₀_meas : MeasureTheory.AEStronglyMeasurable F₀ MeasureTheory.volume := by
    refine Measurable.aestronglyMeasurable (Measurable.indicator ?_ (cjd_chamber_inclusions r).2.2)
    have hm := (cjd_l1Norm_props (0 : Fin r → ℝ) 0).2.2.2.measurable
    fun_prop
  have hF₀_dom : ∀ H : Fin r → ℝ, 0 ≤ F₀ H ∧ F₀ H ≤ ∏ i : Fin r, g₁ (H i) := fun H => by
    unfold F₀
    by_cases hH : H ∈ cjdNonnegOrthant r
    · simp only [Set.indicator_of_mem hH]
      have hnorm_nn := (cjd_l1Norm_props H H).1
      refine ⟨by positivity, le_of_le_of_eq (b := (∏ i : Fin r, (1 + H i) ^ D) *
        Real.exp (-∑ i : Fin r, H i)) ?_ ?_⟩
      · rw [Finset.prod_pow]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ D)
          (le_of_lt (Real.exp_pos _))
        rw [(cjd_l1Norm_props H H).2.2.1 hH]
        exact cjd_priv_one_add_sum_le_prod Finset.univ (fun i _ => hH i (Set.mem_univ i))
      · rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun i _ => (Set.indicator_of_mem (hH i (Set.mem_univ i))
          (fun x => (1 + x) ^ D * Real.exp (-x))).symm)
    · simp only [Set.indicator_of_notMem hH, le_refl, true_and]
      exact Finset.prod_nonneg (fun i _ => Set.indicator_nonneg (fun _ (hy : 0 ≤ _) =>
        by positivity) (H i))
  have hF₀_int : MeasureTheory.Integrable F₀ MeasureTheory.volume :=
    hprod_int.mono' hF₀_meas (Filter.Eventually.of_forall (fun H => by
      rw [Real.norm_of_nonneg (hF₀_dom H).1]
      exact (hF₀_dom H).2))
  have horth_int := (MeasureTheory.integrable_indicator_iff (cjd_chamber_inclusions r).2.2).mp
    hF₀_int
  refine ⟨horth_int, horth_int.mono_set (cjd_chamber_inclusions r).2.1,
    MeasureTheory.setIntegral_nonneg (cjd_measurableSet_closedChamber r).2 (fun H _ => by
      have hnn := (cjd_l1Norm_props H H).1
      positivity), ?_⟩
  refine le_trans (MeasureTheory.setIntegral_mono_set horth_int (Filter.Eventually.of_forall
    (fun H => by
      have hnn := (cjd_l1Norm_props H H).1
      positivity)) (Filter.Eventually.of_forall (cjd_chamber_inclusions r).2.1)) ?_
  rw [← MeasureTheory.integral_indicator (cjd_chamber_inclusions r).2.2]
  refine le_trans (MeasureTheory.integral_mono hF₀_int hprod_int (fun H => (hF₀_dom H).2)) ?_
  rw [MeasureTheory.integral_fintype_prod_volume_eq_pow, Fintype.card_fin]
  exact pow_le_pow_left₀ (MeasureTheory.integral_nonneg (fun x => Set.indicator_nonneg
    (fun _ (hy : 0 ≤ _) => by positivity) x))
    (by
      rw [MeasureTheory.integral_indicator measurableSet_Ici]
      exact h1d.2) r
/-- Compact-integral spherical root factor `2⁻¹ * ∫_{-1}^1 (cosh x + t * sinh x)⁻¹ dt`. -/
noncomputable def cjdRootFactor (x : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, (Real.cosh x + t * Real.sinh x)⁻¹
/-- Explicit radial spherical bound function `Ξ_{U(p,q)}(H)`. -/
noncomputable def cjdSphericalXi (p q : ℕ) (H : Fin (min p q) → ℝ) : ℝ :=
  (∏ i : Fin (min p q), ((Real.cosh (H i))⁻¹) ^ cjdAnisoDiff p q * cjdRootFactor (H i)) *
    ∏ ij ∈ cjdStrictPairs (min p q),
      cjdRootFactor (H ij.1 - H ij.2) * cjdRootFactor (H ij.1 + H ij.2)
/-- Explicit chamber domination constant `2^{r * δ} * e^{2 * r^2}` for `cjdSphericalXi`. -/
noncomputable def cjdSphericalConst (p q : ℕ) : ℝ :=
  (2 : ℝ) ^ (min p q * cjdAnisoDiff p q) * Real.exp (2 * (cjdIndivisibleDeg (min p q) : ℝ))
private theorem cjd_priv_cosh_add_tsinh_pos (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    Real.exp (-|x|) ≤ Real.cosh x + t * Real.sinh x := by
  have h1 : |t * Real.sinh x| ≤ |Real.sinh x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ht)
  have h3 : Real.cosh x - |Real.sinh x| = Real.exp (-|x|) := by
    rw [← Real.cosh_abs x, Real.abs_sinh x]
    linarith [Real.cosh_sub_sinh |x|]
  linarith [(abs_le.mp h1).1]
/-- Positivity, normalization, measurability, and decay of `cjdRootFactor`. -/
theorem cjd_rootFactor_props : cjdRootFactor 0 = 1 ∧ Measurable cjdRootFactor ∧ (∀ x : ℝ, 0 <
    cjdRootFactor x) ∧ (∀ x : ℝ, 0 ≤ x → cjdRootFactor x ≤
    Real.exp 2 * (1 + x) * Real.exp (-x)) := by
  have hzero : cjdRootFactor 0 = 1 := by
    unfold cjdRootFactor
    simp [intervalIntegral.integral_const]
    norm_num
  have hint_on : ∀ x : ℝ, IntervalIntegrable (fun t : ℝ => (Real.cosh x + t * Real.sinh x)⁻¹)
      MeasureTheory.volume (-1) 1 := fun x => (ContinuousOn.inv₀ (by fun_prop) (fun t ht =>
    ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) (cjd_priv_cosh_add_tsinh_pos x ht))) :
      ContinuousOn _ (Set.Icc (-1 : ℝ) 1)).intervalIntegrable_of_Icc (by norm_num)
  have hftc_id : ∀ x : ℝ, cjdRootFactor x * Real.sinh x = x := fun x => by
    have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun s => Real.log (Real.cosh x +
        s * Real.sinh x)) ((Real.cosh x + t * Real.sinh x)⁻¹ * Real.sinh x) t := fun t ht => by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have hd_in : HasDerivAt (fun s => Real.cosh x + s * Real.sinh x) (Real.sinh x) t := by
        simpa using ((hasDerivAt_id t).mul_const (Real.sinh x)).const_add (Real.cosh x)
      simpa [div_eq_inv_mul] using hd_in.log (ne_of_gt (lt_of_lt_of_le (Real.exp_pos _)
        (cjd_priv_cosh_add_tsinh_pos x ht)))
    unfold cjdRootFactor
    rw [mul_assoc, ← intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hint_on x).mul_const _),
      show Real.cosh x + 1 * Real.sinh x = Real.exp x by linarith [Real.cosh_add_sinh x],
      show Real.cosh x + (-1 : ℝ) * Real.sinh x = Real.exp (-x) by
        linarith [Real.cosh_sub_sinh x], Real.log_exp, Real.log_exp]
    ring
  have hpos : ∀ x : ℝ, 0 < cjdRootFactor x := fun x => by
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · nlinarith [hftc_id x, Real.sinh_neg_iff.mpr hlt]
    · linarith [hzero]
    · nlinarith [hftc_id x, Real.sinh_pos_iff.mpr hgt]
  have hmeas : Measurable cjdRootFactor := by
    rw [show cjdRootFactor = fun x : ℝ => if x = 0 then 1 else x * (Real.sinh x)⁻¹ from
      funext (fun x => by
        by_cases hx : x = 0
        · simp [hx, hzero]
        · simp only [hx, ↓reduceIte]
          exact (calc x * (Real.sinh x)⁻¹ =
              (cjdRootFactor x * Real.sinh x) * (Real.sinh x)⁻¹ := by rw [hftc_id x]
            _ = cjdRootFactor x := by
              rw [mul_assoc, mul_inv_cancel₀ (fun h0 => hx (Real.sinh_eq_zero.mp h0)), mul_one]
            ).symm)]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_id.mul
      Real.continuous_sinh.measurable.inv)
  refine ⟨hzero, hmeas, hpos, fun x hx => ?_⟩
  by_cases hx1 : x ≤ 1
  · have hint_le : ∫ t in (-1 : ℝ)..1, (Real.cosh x + t * Real.sinh x)⁻¹ ≤
        ∫ _ in (-1 : ℝ)..1, Real.exp 1 := by
      refine intervalIntegral.integral_mono_on (by norm_num) (hint_on x) intervalIntegrable_const
        (fun t ht => ?_)
      have hlow := cjd_priv_cosh_add_tsinh_pos x ht
      rw [abs_of_nonneg hx] at hlow
      have hinv := inv_anti₀ (Real.exp_pos (-1)) (le_trans (Real.exp_le_exp.mpr (by linarith)) hlow)
      rwa [← Real.exp_neg, neg_neg] at hinv
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have hle_e : cjdRootFactor x ≤ Real.exp 1 := by
      unfold cjdRootFactor
      linarith
    have he1 : Real.exp 1 ≤ Real.exp 2 * Real.exp (-x) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    exact le_trans hle_e (le_trans he1 (mul_le_mul_of_nonneg_right
      (by nlinarith [Real.exp_pos 2]) (le_of_lt (Real.exp_pos (-x)))))
  · push Not at hx1
    have he2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have he2x : 3 * Real.exp (-x) ≤ Real.exp x := le_of_le_of_eq (mul_le_mul_of_nonneg_right
      (show (3 : ℝ) ≤ Real.exp (2 * x) by linarith [Real.add_one_le_exp (2 * x)])
      (le_of_lt (Real.exp_pos _))) (by rw [← Real.exp_add, show 2 * x + -x = x by ring])
    have hsh : Real.exp x ≤ 3 * Real.sinh x := by
      rw [Real.sinh_eq]
      linarith
    have hprod : cjdRootFactor x * Real.exp x ≤ Real.exp 2 * (1 + x) :=
      le_trans (mul_le_mul_of_nonneg_left hsh (le_of_lt (hpos x))) (by
        have hid := hftc_id x
        nlinarith)
    have hmul := mul_le_mul_of_nonneg_right hprod (le_of_lt (Real.exp_pos (-x)))
    rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
private theorem cjd_priv_prod_le_const_exp {ι : Type*} (s : Finset ι) {f b : ι → ℝ} {c : ℝ} (hf : ∀
    i ∈ s, 0 ≤ f i) (hfb : ∀ i ∈ s, f i ≤ c * Real.exp (-b i)) : (∏ i ∈ s, f i) ≤ c ^ s.card *
    Real.exp (-∑ i ∈ s, b i) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact cjd_priv_prod_le_prod s hf hfb
/-- Positivity, normalization, measurability, and Wallach chamber bound for `cjdSphericalXi`. -/
theorem cjd_sphericalXi_chamber_le (p q : ℕ) : cjdSphericalXi p q 0 = 1 ∧ Measurable
    (cjdSphericalXi p q) ∧ (∀ H : Fin (min p q) → ℝ, 0 < cjdSphericalXi p q H) ∧ ∀ H ∈
    cjdClosedChamber (min p q), cjdSphericalXi p q H ≤ cjdSphericalConst p q * (1 + cjdL1Norm H) ^
    cjdIndivisibleDeg (min p q) * Real.exp (-cjdHalfSumRho p q (min p q) H) := by
  have hrf := cjd_rootFactor_props
  refine ⟨by simp [cjdSphericalXi, hrf.1], (Finset.measurable_prod _ (fun i _ =>
    ((Real.continuous_cosh.comp (continuous_apply i)).measurable.inv.pow_const _).mul (hrf.2.1.comp
    (measurable_pi_apply i)))).mul (Finset.measurable_prod _ (fun ij _ => (hrf.2.1.comp
    ((measurable_pi_apply ij.1).sub (measurable_pi_apply ij.2))).mul (hrf.2.1.comp
    ((measurable_pi_apply ij.1).add (measurable_pi_apply ij.2))))), fun H =>
    mul_pos (Finset.prod_pos (fun i _ => mul_pos (pow_pos (inv_pos.mpr (Real.cosh_pos _)) _)
      (hrf.2.2.1 (H i)))) (Finset.prod_pos (fun _ _ => mul_pos (hrf.2.2.1 _) (hrf.2.2.1 _))),
    fun H hH => ?_⟩
  let r := min p q
  let δ := cjdAnisoDiff p q
  let L := 1 + cjdL1Norm H
  let S₁ := ∑ i : Fin r, ((δ : ℝ) * H i + H i)
  let S₂ := ∑ ij ∈ cjdStrictPairs r, ((H ij.1 - H ij.2) + (H ij.1 + H ij.2))
  have hnorm_eq : cjdL1Norm H = ∑ k : Fin r, H k := (cjd_l1Norm_props H H).2.2.1
    ((cjd_chamber_inclusions r).2.1 hH)
  have hnorm_nn : 0 ≤ cjdL1Norm H := (cjd_l1Norm_props H H).1
  have hcoord_le : ∀ i : Fin r, H i ≤ cjdL1Norm H := fun i => by
    rw [hnorm_eq]
    exact Finset.single_le_sum (fun k _ => hH.1 k) (Finset.mem_univ i)
  have hrf_dom : ∀ y : ℝ, 0 ≤ y → y ≤ cjdL1Norm H → cjdRootFactor y ≤ Real.exp 2 * L *
    Real.exp (-y) := fun y hy0 _ => le_trans (hrf.2.2.2 y hy0) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show 1 + y ≤ 1 + cjdL1Norm H by linarith)
      (le_of_lt (Real.exp_pos 2))) (le_of_lt (Real.exp_pos (-y))))
  have hp1 : (∏ i : Fin r, ((Real.cosh (H i))⁻¹) ^ δ * cjdRootFactor (H i)) ≤
      ((2 : ℝ) ^ δ * Real.exp 2 * L) ^ (Finset.univ : Finset (Fin r)).card * Real.exp (-S₁) := by
    refine cjd_priv_prod_le_const_exp Finset.univ (fun _ _ => mul_nonneg (pow_nonneg
      (inv_nonneg.mpr (le_of_lt (Real.cosh_pos _))) _) (le_of_lt (hrf.2.2.1 _))) (fun i _ => ?_)
    have hcosh_inv : (Real.cosh (H i))⁻¹ ≤ 2 * Real.exp (-H i) := by
      have hc : (2 : ℝ)⁻¹ * Real.exp (H i) ≤ Real.cosh (H i) := by
        rw [Real.cosh_eq]
        linarith [Real.exp_pos (-H i)]
      have hinv := inv_anti₀ (by positivity) hc
      rwa [mul_inv, inv_inv, ← Real.exp_neg] at hinv
    refine le_trans (mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt (Real.cosh_pos _)))
      hcosh_inv δ) (hrf_dom (H i) (hH.1 i) (hcoord_le i)) (le_of_lt (hrf.2.2.1 _))
      (by positivity)) (le_of_eq ?_)
    rw [mul_pow, ← Real.exp_nat_mul, show ((2 : ℝ) ^ δ * Real.exp ((δ : ℝ) * -H i)) *
      (Real.exp 2 * L * Real.exp (-H i)) = ((2 : ℝ) ^ δ * Real.exp 2 * L) *
      (Real.exp ((δ : ℝ) * -H i) * Real.exp (-H i)) by ring, ← Real.exp_add]
    congr 2
    ring
  have hp2 : (∏ ij ∈ cjdStrictPairs r, cjdRootFactor (H ij.1 - H ij.2) *
      cjdRootFactor (H ij.1 + H ij.2)) ≤ ((Real.exp 2 * L) ^ 2) ^ (cjdStrictPairs r).card *
      Real.exp (-S₂) := by
    refine cjd_priv_prod_le_const_exp (cjdStrictPairs r) (fun _ _ => mul_nonneg (le_of_lt
      (hrf.2.2.1 _)) (le_of_lt (hrf.2.2.1 _))) (fun ij hij => ?_)
    have hij_lt : ij.1 < ij.2 := by simpa [cjdStrictPairs] using hij
    have hs_le : H ij.1 + H ij.2 ≤ cjdL1Norm H := by
      rw [hnorm_eq, ← Finset.sum_pair (ne_of_lt hij_lt)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hH.1 k)
    refine le_trans (mul_le_mul (hrf_dom _ (sub_nonneg.mpr (hH.2 (le_of_lt hij_lt))) (le_trans
      (sub_le_self _ (hH.1 ij.2)) (hcoord_le ij.1))) (hrf_dom _ (add_nonneg (hH.1 ij.1) (hH.1
      ij.2)) hs_le) (le_of_lt (hrf.2.2.1 _)) (by positivity)) (le_of_eq ?_)
    rw [show (Real.exp 2 * L * Real.exp (-(H ij.1 - H ij.2))) * (Real.exp 2 * L *
      Real.exp (-(H ij.1 + H ij.2))) = (Real.exp 2 * L) ^ 2 *
      (Real.exp (-(H ij.1 - H ij.2)) * Real.exp (-(H ij.1 + H ij.2))) by ring, ← Real.exp_add]
    congr 2
    ring
  rw [Finset.card_univ, Fintype.card_fin] at hp1
  have hrho_half : S₁ + S₂ = cjdHalfSumRho p q r H := by
    have htwo := cjd_two_mul_halfSumRho_eq_roots p q H
    unfold cjdRootMultSum at htwo
    rw [← (cjd_anisoDiff_identities p q).2.2] at htwo
    have hscale : 2 * (S₁ + S₂) = (∑ i : Fin r, (2 * (δ : ℝ) * H i + 2 * H i)) +
        ∑ ij ∈ cjdStrictPairs r, (2 * (H ij.1 - H ij.2) + 2 * (H ij.1 + H ij.2)) := by
      simp only [S₁, S₂, mul_add, Finset.mul_sum, ← mul_assoc]
    linarith
  refine le_trans (mul_le_mul hp1 hp2 (Finset.prod_nonneg (fun _ _ => mul_nonneg (le_of_lt
    (hrf.2.2.1 _)) (le_of_lt (hrf.2.2.1 _)))) (by
    change 0 ≤ ((2 : ℝ) ^ δ * Real.exp 2 * (1 + cjdL1Norm H)) ^ r * Real.exp (-S₁)
    positivity)) (le_of_eq ?_)
  unfold cjdSphericalConst
  rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm δ r, ← pow_mul, mul_pow, show ((2 : ℝ) ^ (r * δ) *
    (Real.exp 2) ^ r * L ^ r * Real.exp (-S₁)) * (((Real.exp 2) ^ (2 * (cjdStrictPairs r).card) *
    L ^ (2 * (cjdStrictPairs r).card)) * Real.exp (-S₂)) = (2 : ℝ) ^ (r * δ) * ((Real.exp 2) ^ r *
    (Real.exp 2) ^ (2 * (cjdStrictPairs r).card)) * (L ^ r * L ^ (2 * (cjdStrictPairs r).card)) *
    (Real.exp (-S₁) * Real.exp (-S₂)) by ring, ← pow_add, ← pow_add, cjd_indivisibleDeg_card r,
    ← Real.exp_nat_mul, mul_comm (cjdIndivisibleDeg r : ℝ) 2, ← Real.exp_add,
    show -S₁ + -S₂ = -cjdHalfSumRho p q r H by linarith]
/-! ### Section 6: Beuzart-Plessis Proposition 2.4.1 and Concrete Matrix Realizations -/
/-- Beuzart-Plessis Prop. 2.4.1 (`Astérisque` 418): integrability for every degree `M : ℕ`. -/
theorem cjd_bessel_xi_integrable {K₀ G₀ : Type*} [MeasurableSpace K₀] [MeasurableSpace G₀] {p₀ q₀
    p₁ q₁ : ℕ} (hPair : IsCodimOneUnitaryPair p₀ q₀ p₁ q₁) (μK : MeasureTheory.Measure K₀)
    [MeasureTheory.IsProbabilityMeasure μK] (cartanMul : K₀ → (Fin (min p₀ q₀) → ℝ) → K₀ → G₀)
    (hMul : Measurable (cjdCartanTupleMap p₀ q₀ cartanMul)) {c₀ : ℝ} (hc₀ : 0 < c₀) {Xi₁ Xi₀ sigma
    : G₀ → ℝ} (hM₁ : Measurable Xi₁) (hM₀ : Measurable Xi₀) (hMs : Measurable sigma)
    {C₁ C₀ A B : ℝ} {d₁ d₀ : ℕ} (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hP₁ : ∀ k₁ H k₂, H ∈ cjdClosedChamber (min p₀ q₀) → 0 ≤ Xi₁ (cartanMul k₁ H k₂))
    (hP₀ : ∀ k₁ H k₂, H ∈ cjdClosedChamber (min p₀ q₀) → 0 ≤ Xi₀ (cartanMul k₁ H k₂))
    (hPs : ∀ k₁ H k₂, H ∈ cjdClosedChamber (min p₀ q₀) → 0 ≤ sigma (cartanMul k₁ H k₂))
    (hSig : ∀ k₁ H k₂, H ∈ cjdClosedChamber (min p₀ q₀) → sigma (cartanMul k₁ H k₂) ≤ A * cjdL1Norm
    H + B) (hXi₀ : ∀ k₁ H k₂, H ∈ cjdClosedChamber (min p₀ q₀) → Xi₀ (cartanMul k₁ H k₂) ≤ C₀ * (1
    + cjdL1Norm H) ^ d₀ * Real.exp (-cjdHalfSumRho p₀ q₀ (min p₀ q₀) H)) (hXi₁ : ∀ k₁ H k₂, H ∈
    cjdClosedChamber (min p₀ q₀) → Xi₁ (cartanMul k₁ H k₂) ≤ C₁ * (1 + cjdL1Norm H) ^ d₁ * Real.exp
    (-cjdHalfSumRho p₁ q₁ (min p₁ q₁) (cjdEmbedCartan (min p₀ q₀) (min p₁ q₁) H))) (M : ℕ) : (∀ k₁
    k₂, ∀ H ∈ cjdClosedChamber (min p₀ q₀), Xi₁ (cartanMul k₁ H k₂) * Xi₀ (cartanMul k₁ H k₂) * (1
    + sigma (cartanMul k₁ H k₂)) ^ M * cjdSinhJacobian p₀ q₀ H ≤ (C₁ * C₀ * (1 + A + B) ^ M) * (1 +
    cjdL1Norm H) ^ (d₀ + d₁ + M) * Real.exp (-∑ i : Fin (min p₀ q₀), H i)) ∧
    MeasureTheory.Integrable (fun h => Xi₁ h * Xi₀ h * (1 + sigma h) ^ M) (cjdHaarMeasure p₀ q₀ μK
    cartanMul c₀) ∧ 0 ≤ (∫ h, Xi₁ h * Xi₀ h * (1 + sigma h) ^ M ∂(cjdHaarMeasure p₀ q₀ μK cartanMul
    c₀)) ∧ (∫ h, Xi₁ h * Xi₀ h * (1 + sigma h) ^ M ∂(cjdHaarMeasure p₀ q₀ μK cartanMul c₀)) ≤ c₀ *
    (C₁ * C₀ * (1 + A + B) ^ M) * (Real.exp 1 * (Nat.factorial (d₀ + d₁ + M) : ℝ)) ^ min p₀ q₀ := by
  let g : G₀ → ℝ := fun h => Xi₁ h * Xi₀ h * (1 + sigma h) ^ M
  let r₀ := min p₀ q₀
  let Ctot := C₁ * C₀ * (1 + A + B) ^ M
  let Φ : (Fin r₀ → ℝ) → ℝ :=
    fun H => Ctot * (1 + cjdL1Norm H) ^ (d₀ + d₁ + M) * Real.exp (-∑ i : Fin r₀, H i)
  have hdom : ∀ k₁ k₂, ∀ H ∈ cjdClosedChamber r₀,
      g (cartanMul k₁ H k₂) * cjdSinhJacobian p₀ q₀ H ≤ Φ H := fun k₁ k₂ H hH => by
    have hnorm_nn := (cjd_l1Norm_props H H).1
    have hpowM : (1 + sigma (cartanMul k₁ H k₂)) ^ M ≤ (1 + A + B) ^ M * (1 + cjdL1Norm H) ^ M := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith [hPs k₁ H k₂ hH]) (by nlinarith [hSig k₁ H k₂ hH]) M
    refine le_trans (mul_le_mul (mul_le_mul (mul_le_mul (hXi₁ k₁ H k₂ hH) (hXi₀ k₁ H k₂ hH)
      (hP₀ k₁ H k₂ hH) (by positivity)) hpowM (pow_nonneg (by linarith [hPs k₁ H k₂ hH]) M)
      (by positivity)) (cjd_sinhJacobian_le_exp p₀ q₀ hH) ((cjd_sinhJacobian_sign_and_meas p₀ q₀).1
      H hH) (by positivity)) (le_of_eq ?_)
    have hexcess := cjd_codimOne_halfSum_excess hPair H
    let E₁ := cjdHalfSumRho p₁ q₁ (min p₁ q₁) (cjdEmbedCartan r₀ (min p₁ q₁) H)
    let E₀ := cjdHalfSumRho p₀ q₀ r₀ H
    let L := 1 + cjdL1Norm H
    rw [show ((C₁ * L ^ d₁ * Real.exp (-E₁)) * (C₀ * L ^ d₀ * Real.exp (-E₀)) *
      ((1 + A + B) ^ M * L ^ M)) * Real.exp (2 * E₀) = Ctot * (L ^ d₀ * L ^ d₁ * L ^ M) *
      (Real.exp (-E₁) * Real.exp (-E₀) * Real.exp (2 * E₀)) by ring, ← pow_add, ← pow_add,
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    linarith
  have hg_meas : Measurable g := (hM₁.mul hM₀).mul ((measurable_const.add hMs).pow_const M)
  have hCtot_nn : 0 ≤ Ctot := by positivity
  have hcham_int := cjd_chamber_poly_exp_integrable r₀ (d₀ + d₁ + M)
  have hΦ_int : MeasureTheory.Integrable Φ (MeasureTheory.volume.restrict (cjdClosedChamber r₀)) :=
    by simpa [Φ, mul_assoc] using hcham_int.2.1.const_mul Ctot
  let w : (Fin r₀ → ℝ) → ℝ≥0∞ := fun H => ENNReal.ofReal (c₀ * cjdSinhJacobian p₀ q₀ H)
  have hw_meas : Measurable w := (measurable_const.mul (cjd_sinhJacobian_sign_and_meas p₀
    q₀).2.2.2).ennreal_ofReal
  have hslice_int : ∀ kk : K₀ × K₀, MeasureTheory.Integrable (fun H => g (cartanMul kk.1 H kk.2))
      (cjdRadialMeasure p₀ q₀ c₀) ∧ (∫ H, ‖g (cartanMul kk.1 H kk.2)‖ ∂(cjdRadialMeasure p₀ q₀ c₀))
      ≤ ∫ H in cjdClosedChamber r₀, c₀ * Φ H := fun kk => by
    have hae : ∀ᵐ H ∂(MeasureTheory.volume.restrict (cjdClosedChamber r₀)),
        ‖g (cartanMul kk.1 H kk.2) * (w H).toReal‖ ≤ c₀ * Φ H :=
      (MeasureTheory.ae_restrict_mem (cjd_measurableSet_closedChamber r₀).2).mono (fun H hH => by
        have hg_nn : 0 ≤ g (cartanMul kk.1 H kk.2) := mul_nonneg (mul_nonneg (hP₁ kk.1 H kk.2 hH)
          (hP₀ kk.1 H kk.2 hH)) (pow_nonneg (by linarith [hPs kk.1 H kk.2 hH]) M)
        have hJ_nn := (cjd_sinhJacobian_sign_and_meas p₀ q₀).1 H hH
        rw [ENNReal.toReal_ofReal (mul_nonneg (le_of_lt hc₀) hJ_nn), Real.norm_of_nonneg
          (mul_nonneg hg_nn (mul_nonneg (le_of_lt hc₀) hJ_nn)), show g (cartanMul kk.1 H kk.2) *
          (c₀ * cjdSinhJacobian p₀ q₀ H) = c₀ * (g (cartanMul kk.1 H kk.2) * cjdSinhJacobian p₀ q₀
          H) by ring]
        exact mul_le_mul_of_nonneg_left (hdom kk.1 kk.2 H hH) (le_of_lt hc₀))
    have hwd_int := (hΦ_int.const_mul c₀).mono' (((hg_meas.comp (hMul.comp
      (measurable_const.prodMk measurable_id))).mul hw_meas.ennreal_toReal).aestronglyMeasurable)
      hae
    refine ⟨(MeasureTheory.integrable_withDensity_iff hw_meas
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mpr hwd_int, ?_⟩
    unfold cjdRadialMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
      show (fun H => (w H).toReal • ‖g (cartanMul kk.1 H kk.2)‖) =
        fun H => ‖g (cartanMul kk.1 H kk.2) * (w H).toReal‖ from funext (fun _ => by
          simp only [smul_eq_mul, norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, mul_comm])]
    exact MeasureTheory.integral_mono_ae hwd_int.norm (hΦ_int.const_mul c₀) hae
  have hprod_int : MeasureTheory.Integrable (g ∘ cjdCartanTupleMap p₀ q₀ cartanMul)
      ((μK.prod μK).prod (cjdRadialMeasure p₀ q₀ c₀)) :=
    (MeasureTheory.integrable_prod_iff (hg_meas.comp hMul).aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall (fun kk => (hslice_int kk).1),
        (MeasureTheory.integrable_const (∫ H in cjdClosedChamber r₀, c₀ * Φ H)).mono'
          (hg_meas.comp hMul).aestronglyMeasurable.norm.integral_prod_right'
          (Filter.Eventually.of_forall (fun kk => by
            rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg (fun _ => norm_nonneg _))]
            exact (hslice_int kk).2))⟩
  have hg_int : MeasureTheory.Integrable g (cjdHaarMeasure p₀ q₀ μK cartanMul c₀) :=
    (MeasureTheory.integrable_map_measure hg_meas.aestronglyMeasurable hMul.aemeasurable).mpr
    hprod_int
  refine ⟨hdom, hg_int, ?_, ?_⟩
  · rw [cjd_cartan_integral_eq p₀ q₀ μK cartanMul hMul hc₀ hg_int]
    refine mul_nonneg (le_of_lt hc₀) (MeasureTheory.setIntegral_nonneg
      (cjd_measurableSet_closedChamber r₀).2 (fun H hH => mul_nonneg (MeasureTheory.integral_nonneg
      (fun kk => ?_)) ((cjd_sinhJacobian_sign_and_meas p₀ q₀).1 H hH)))
    exact mul_nonneg (mul_nonneg (hP₁ kk.1 H kk.2 hH) (hP₀ kk.1 H kk.2 hH))
      (pow_nonneg (by linarith [hPs kk.1 H kk.2 hH]) M)
  · unfold cjdHaarMeasure
    rw [MeasureTheory.integral_map hMul.aemeasurable hg_int.aestronglyMeasurable,
      MeasureTheory.integral_prod (fun z => g (cjdCartanTupleMap p₀ q₀ cartanMul z)) hprod_int]
    refine le_trans (MeasureTheory.integral_mono hprod_int.integral_prod_left
      (MeasureTheory.integrable_const (∫ H in cjdClosedChamber r₀, c₀ * Φ H)) (fun kk => le_trans
      (MeasureTheory.integral_mono (hslice_int kk).1 (hslice_int kk).1.norm (fun _ =>
      Real.le_norm_self _)) (hslice_int kk).2)) ?_
    rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul, show (fun H : Fin r₀ →
      ℝ => c₀ * Φ H) = fun H => (c₀ * Ctot) * ((1 + cjdL1Norm H) ^ (d₀ + d₁ + M) *
      Real.exp (-∑ i : Fin r₀, H i)) from funext (fun _ => by ring),
      MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hcham_int.2.2.2 (mul_nonneg (le_of_lt hc₀) hCtot_nn)
/-- Pure-data Cartan decomposition realization packaging `cartanMul`, `cartanRad`, `haarScale`. -/
structure CjdCartanRealization (K₀ G₀ : Type*) (p₀ q₀ : ℕ) where
  /-- Cartan `K₀ A₀ K₀` group multiplication map. -/
  cartanMul : K₀ → (Fin (min p₀ q₀) → ℝ) → K₀ → G₀
  /-- Radial projection extracting the Cartan coordinate vector on `Fin (min p₀ q₀) → ℝ`. -/
  cartanRad : G₀ → (Fin (min p₀ q₀) → ℝ)
  /-- Positive Haar measure normalization constant. -/
  haarScale : ℝ
/-- Validity predicate for a `CjdCartanRealization`. -/
def IsCjdValidRealization {K₀ G₀ : Type*} [MeasurableSpace K₀] [MeasurableSpace G₀] {p₀ q₀ : ℕ} (R
    : CjdCartanRealization K₀ G₀ p₀ q₀) : Prop :=
  0 < R.haarScale ∧ Measurable (cjdCartanTupleMap p₀ q₀ R.cartanMul) ∧ Measurable R.cartanRad ∧
    ∀ k₁ H k₂, H ∈ cjdClosedChamber (min p₀ q₀) → R.cartanRad (R.cartanMul k₁ H k₂) = H
/-- Concrete specialization of Beuzart-Plessis Proposition 2.4.1 to `cjdSphericalXi`. -/
theorem cjd_concrete_xi_integrable {K₀ G₀ : Type*} [MeasurableSpace K₀] [MeasurableSpace G₀] {p₀ q₀
    p₁ q₁ : ℕ} (hPair : IsCodimOneUnitaryPair p₀ q₀ p₁ q₁) (μK : MeasureTheory.Measure K₀)
    [MeasureTheory.IsProbabilityMeasure μK] (R : CjdCartanRealization K₀ G₀ p₀ q₀) (hR :
    IsCjdValidRealization R) (M : ℕ) : MeasureTheory.Integrable (fun h => cjdSphericalXi p₁ q₁
    (cjdEmbedCartan (min p₀ q₀) (min p₁ q₁) (R.cartanRad h)) * cjdSphericalXi p₀ q₀ (R.cartanRad h)
    * (1 + cjdL1Norm (R.cartanRad h)) ^ M) (cjdHaarMeasure p₀ q₀ μK R.cartanMul R.haarScale) ∧ 0 ≤
    (∫ h, cjdSphericalXi p₁ q₁ (cjdEmbedCartan (min p₀ q₀) (min p₁ q₁) (R.cartanRad h)) *
    cjdSphericalXi p₀ q₀ (R.cartanRad h) * (1 + cjdL1Norm (R.cartanRad h)) ^ M ∂(cjdHaarMeasure p₀
    q₀ μK R.cartanMul R.haarScale)) ∧ (∫ h, cjdSphericalXi p₁ q₁ (cjdEmbedCartan (min p₀ q₀) (min
    p₁ q₁) (R.cartanRad h)) * cjdSphericalXi p₀ q₀ (R.cartanRad h) * (1 + cjdL1Norm (R.cartanRad
    h)) ^ M ∂(cjdHaarMeasure p₀ q₀ μK R.cartanMul R.haarScale)) ≤ R.haarScale * (cjdSphericalConst
    p₁ q₁ * cjdSphericalConst p₀ q₀ * 2 ^ M) * (Real.exp 1 * (Nat.factorial (cjdIndivisibleDeg (min
    p₀ q₀) + cjdIndivisibleDeg (min p₁ q₁) + M) : ℝ)) ^ min p₀ q₀ := by
  have hr_le : min p₀ q₀ ≤ min p₁ q₁ := (cjd_codimOne_dim_and_rank hPair).2.1
  have hxi₀ := cjd_sphericalXi_chamber_le p₀ q₀
  have hxi₁ := cjd_sphericalXi_chamber_le p₁ q₁
  have hem := cjd_embedCartan_norm_and_cont hr_le
  have hres := (cjd_bessel_xi_integrable hPair μK R.cartanMul hR.2.1 hR.1
    (hxi₁.2.1.comp (hem.2.1.comp hR.2.2.1)) (hxi₀.2.1.comp hR.2.2.1)
    ((cjd_l1Norm_props (0 : Fin (min p₀ q₀) → ℝ) 0).2.2.2.measurable.comp hR.2.2.1)
    (C₁ := cjdSphericalConst p₁ q₁) (C₀ := cjdSphericalConst p₀ q₀) (A := 1) (B := 0)
    (d₁ := cjdIndivisibleDeg (min p₁ q₁)) (d₀ := cjdIndivisibleDeg (min p₀ q₀))
    (mul_nonneg (by positivity) (le_of_lt (Real.exp_pos _)))
    (mul_nonneg (by positivity) (le_of_lt (Real.exp_pos _))) (by norm_num) (by norm_num)
    (fun _ _ _ _ => le_of_lt (hxi₁.2.2.1 _)) (fun _ _ _ _ => le_of_lt (hxi₀.2.2.1 _))
    (fun _ _ _ _ => (cjd_l1Norm_props _ 0).1)
    (fun k₁ H k₂ hH => by simp [hR.2.2.2 k₁ H k₂ hH])
    (fun k₁ H k₂ hH => by simpa [hR.2.2.2 k₁ H k₂ hH] using hxi₀.2.2.2 H hH)
    (fun k₁ H k₂ hH => by
      simpa [hR.2.2.2 k₁ H k₂ hH, hem.2.2 H] using
        hxi₁.2.2.2 _ (cjd_embedCartan_closedChamber (min p₀ q₀) (min p₁ q₁) hH)) M).2
  rwa [show (1 : ℝ) + 1 + 0 = 2 by norm_num] at hres
/-- Normalized uniform Haar probability measure `(2^r)⁻¹ • count` on `Fin r → Fin 2`. -/
noncomputable def cjdCompactHaarProb (r : ℕ) : MeasureTheory.Measure (Fin r → Fin 2) :=
  (((2 : ℝ≥0∞) ^ r)⁻¹) • MeasureTheory.Measure.count
/-- Probability-measure instance on `cjdCompactHaarProb r`. -/
scoped instance instIsProbMeasureCjdCompact (r : ℕ) : MeasureTheory.IsProbabilityMeasure
    (cjdCompactHaarProb r) where
  measure_univ := by
    unfold cjdCompactHaarProb
    rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    exact ENNReal.inv_mul_cancel (pow_ne_zero r two_ne_zero) (ENNReal.pow_ne_top
      ENNReal.ofNat_ne_top)
/-- Diagonal sign matrix in `U(p₀) × U(q₀)` associated to `k : Fin (min p₀ q₀) → Fin 2`. -/
def cjdCompactSignMat (p₀ q₀ : ℕ) (k : Fin (min p₀ q₀) → Fin 2) : Matrix (Fin (p₀ + q₀)) (Fin (p₀ +
    q₀)) ℂ :=
  Matrix.diagonal (fun a : Fin (p₀ + q₀) =>
    if ha : a.1 < min p₀ q₀ then (if (k ⟨a.1, ha⟩).1 = 0 then (1 : ℂ) else -1) else 1)
/-- Concrete complex-matrix Cartan realization with `K₁ * exp(H) * K₂` and `arsinh` extraction. -/
noncomputable def cjdMatrixRealization (p₀ q₀ : ℕ) : CjdCartanRealization (Fin (min p₀ q₀) → Fin 2)
    (Fin (p₀ + q₀) → Fin (p₀ + q₀) → ℂ) p₀ q₀ where
  cartanMul k₁ H k₂ a b :=
    (cjdCompactSignMat p₀ q₀ k₁ * cjdCartanBoost p₀ q₀ H * cjdCompactSignMat p₀ q₀ k₂) a b
  cartanRad M i := Real.arsinh
    ‖M ⟨i.1, lt_of_lt_of_le i.2 (le_trans (min_le_left p₀ q₀) (Nat.le_add_right p₀ q₀))⟩
      ⟨p₀ + i.1, Nat.add_lt_add_left (lt_of_lt_of_le i.2 (min_le_right p₀ q₀)) p₀⟩‖
  haarScale := (p₀ + q₀ + 1 : ℝ)
private theorem cjd_priv_sign_diag_entry (p₀ q₀ : ℕ) (k : Fin (min p₀ q₀) → Fin 2)
    (a : Fin (p₀ + q₀)) :
    let d : ℂ := if ha : a.1 < min p₀ q₀ then (if (k ⟨a.1, ha⟩).1 = 0 then 1 else -1) else 1
    star d = d ∧ d * d = 1 ∧ ‖d‖ = 1 := by
  by_cases ha : a.1 < min p₀ q₀
  · by_cases hk : (k ⟨a.1, ha⟩).1 = 0
    · simp [ha, hk]
    · simp [ha, hk]
  · simp [ha]
/-- Every diagonal sign matrix `cjdCompactSignMat` lies in `U(p₀, q₀)`. -/
theorem cjd_compactSignMat_unitary (p₀ q₀ : ℕ) (k : Fin (min p₀ q₀) → Fin 2) :
    IsCjdIndefUnitary p₀ q₀ (cjdCompactSignMat p₀ q₀ k) := by
  unfold IsCjdIndefUnitary cjdCompactSignMat cjdSignatureMat
  ext a b
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.diagonal_apply_eq, Pi.star_apply]
    have hs := cjd_priv_sign_diag_entry p₀ q₀ k a
    dsimp only at hs
    rw [hs.1]
    linear_combination (if a.1 < p₀ then (1 : ℂ) else -1) * hs.2.1
  · simp [Matrix.diagonal_apply_ne _ hab]
/-- Validity of the concrete matrix Cartan realization `cjdMatrixRealization p₀ q₀`. -/
theorem cjd_matrixRealization_valid (p₀ q₀ : ℕ) :
    IsCjdValidRealization (cjdMatrixRealization p₀ q₀) := by
  let signDiag (k : Fin (min p₀ q₀) → Fin 2) (a : Fin (p₀ + q₀)) : ℂ := if ha : a.1 < min p₀ q₀
    then (if (k ⟨a.1, ha⟩).1 = 0 then 1 else -1) else 1
  have hmul_entry : ∀ k₁ H k₂ a b, (cjdMatrixRealization p₀ q₀).cartanMul k₁ H k₂ a b =
      signDiag k₁ a * cjdCartanBoost p₀ q₀ H a b * signDiag k₂ b := fun _ _ _ _ _ => by
    unfold cjdMatrixRealization cjdCompactSignMat
    dsimp only
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine ⟨by
    unfold cjdMatrixRealization
    positivity, Continuous.measurable (continuous_prod_of_discrete_left.mpr (fun kk =>
    continuous_pi (fun a => continuous_pi (fun b => ?_)))), ?_, fun k₁ H k₂ hH => ?_⟩
  · have hθ : Continuous (fun H => cjd_priv_boostAngle p₀ q₀ H a) := by
      unfold cjd_priv_boostAngle
      split_ifs
      · fun_prop
      · fun_prop
      · exact continuous_const
    simp_rw [cjdCartanTupleMap, hmul_entry, cjd_priv_boost_eq]
    refine (continuous_const.mul (Continuous.add ?_ ?_)).mul continuous_const
    · split_ifs
      · fun_prop
      · exact continuous_const
    · split_ifs
      · fun_prop
      · exact continuous_const
  · refine Continuous.measurable ?_
    unfold cjdMatrixRealization
    dsimp only
    exact continuous_pi (fun _ => Real.continuous_arsinh.comp (continuous_norm.comp
      ((continuous_apply _).comp (continuous_apply _))))
  · ext i
    let a : Fin (p₀ + q₀) := ⟨i.1, lt_of_lt_of_le i.2 (le_trans (min_le_left p₀ q₀)
      (Nat.le_add_right p₀ q₀))⟩
    let b : Fin (p₀ + q₀) := ⟨p₀ + i.1, Nat.add_lt_add_left (lt_of_lt_of_le i.2 (min_le_right p₀
      q₀)) p₀⟩
    change Real.arsinh ‖(cjdMatrixRealization p₀ q₀).cartanMul k₁ H k₂ a b‖ = H i
    rw [hmul_entry k₁ H k₂ a b, show cjdCartanBoost p₀ q₀ H a b = (Real.sinh (H i) : ℂ) by
      rw [cjd_priv_boost_eq]
      have hab : a ≠ b := fun h => absurd (show i.1 = p₀ + i.1 from congrArg Fin.val h) (by omega)
      have hp : cjd_priv_boostPartner p₀ q₀ a = b := by simp [cjd_priv_boostPartner, a, b, i.2]
      have hs : cjd_priv_boostAngle p₀ q₀ H a = H i := by simp [cjd_priv_boostAngle, a, i.2]
      simp [hab, hp, hs], norm_mul, norm_mul, (cjd_priv_sign_diag_entry p₀ q₀ k₁ a).2.2,
      (cjd_priv_sign_diag_entry p₀ q₀ k₂ b).2.2, one_mul, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sinh_nonneg_iff.mpr (hH.1 i)), Real.arsinh_sinh]
/-! ### Closed Ground Producers and Companion Ground Theorems on `U(2,2) ≤ U(3,2) ≤ U(3,3)` -/
/-- Closed ground chamber vector `(3, 2)` in `cjdOpenChamber 2` for `U(2, 2)` and `U(3, 2)`. -/
def cjdGroundVecU22 : Fin 2 → ℝ := fun i => (3 : ℝ) - (i.1 : ℝ)
/-- Closed ground chamber vector `(4, 3, 2)` in `cjdOpenChamber 3` for `U(3, 3)`. -/
def cjdGroundVecU33 : Fin 3 → ℝ := fun i => (4 : ℝ) - (i.1 : ℝ)
/-- Closed ground compact Haar probability measure on `Fin 2 → Fin 2` of order `4`. -/
noncomputable def cjdGroundProbU22 : MeasureTheory.Measure (Fin 2 → Fin 2) := cjdCompactHaarProb 2
/-- Probability-measure instance on the closed ground compact measure `cjdGroundProbU22`. -/
scoped instance instIsProbMeasureCjdGround : MeasureTheory.IsProbabilityMeasure cjdGroundProbU22 :=
  instIsProbMeasureCjdCompact 2
/-- Closed ground Cartan matrix realization on `U(2, 2)` (`4 × 4` complex matrices). -/
noncomputable def cjdGroundRealU22 : CjdCartanRealization (Fin 2 → Fin 2) (Fin 4 → Fin 4 → ℂ) 2 2 :=
  cjdMatrixRealization 2 2
/-- Closed ground Cartan matrix realization on `U(3, 2)` (`5 × 5` complex matrices). -/
noncomputable def cjdGroundRealU32 : CjdCartanRealization (Fin 2 → Fin 2) (Fin 5 → Fin 5 → ℂ) 3 2 :=
  cjdMatrixRealization 3 2
/-- Closed ground block-embedded boost matrix in `U(3, 2)` (`Matrix (Fin 5) (Fin 5) ℂ`). -/
noncomputable def cjdGroundBoostU32 : Matrix (Fin 5) (Fin 5) ℂ :=
  cjdEmbedUnitaryMat 2 2 (cjdCartanBoost 2 2 cjdGroundVecU22)
private theorem cjd_priv_sub_openChamber (r : ℕ) (c : ℝ) (hc : (r : ℝ) ≤ c) :
    (fun i : Fin r => c - (i.1 : ℝ)) ∈ cjdOpenChamber r :=
  ⟨fun i => by linarith [show (i.1 : ℝ) + 1 ≤ (r : ℝ) by exact_mod_cast i.2],
   fun _ _ hij => by linarith [Nat.cast_lt (α := ℝ).mpr hij]⟩
/-- Closed ground theorem on `U(2, 2) ≤ U(3, 2)` verifying chambers, `ℚ`-half-sums, and `Ξ`. -/
theorem cjd_ground_u22_to_u32 : IsCjdValidRealization cjdGroundRealU22 ∧ cjdGroundVecU22 ∈
    cjdOpenChamber 2 ∧ cjdHalfSumField (K := ℚ) 3 2 (fun i => (3 : ℚ) - (i.1 : ℚ)) = 16 ∧
    MeasureTheory.Integrable
    (fun h => cjdSphericalXi 3 2 (cjdEmbedCartan 2 2 (cjdGroundRealU22.cartanRad h)) *
      cjdSphericalXi 2 2 (cjdGroundRealU22.cartanRad h) *
      (1 + cjdL1Norm (cjdGroundRealU22.cartanRad h)) ^ 3)
    (cjdHaarMeasure 2 2 cjdGroundProbU22 cjdGroundRealU22.cartanMul cjdGroundRealU22.haarScale) :=
    by
  have hfield : cjdHalfSumField (K := ℚ) 3 2 (fun i => (3 : ℚ) - (i.1 : ℚ)) = 16 := by
    rw [(cjd_halfSumField_eq_formula (K := ℚ) 3 2 _).1]
    change ∑ i : Fin 2, (((3 : ℚ) + (2 : ℚ) - 1 - 2 * (i.1 : ℚ)) * ((3 : ℚ) - (i.1 : ℚ))) = 16
    rw [Fin.sum_univ_two]
    norm_num
  exact ⟨cjd_matrixRealization_valid 2 2, cjd_priv_sub_openChamber 2 3 (by norm_num), hfield,
    (cjd_concrete_xi_integrable (cjd_codimOne_succ_left 2 2) cjdGroundProbU22 cjdGroundRealU22
      (cjd_matrixRealization_valid 2 2) 3).1⟩
/-- Closed ground theorem on `U(3, 2) ≤ U(3, 3)` verifying unitary boosts, realizations, and `Ξ`. -/
theorem cjd_ground_u32_to_u33 : IsCjdValidRealization cjdGroundRealU32 ∧ IsCjdIndefUnitary 3 2
    cjdGroundBoostU32 ∧ cjdGroundVecU33 ∈ cjdOpenChamber 3 ∧ MeasureTheory.Integrable (fun h =>
    cjdSphericalXi 3 3 (cjdEmbedCartan 2 3 (cjdGroundRealU32.cartanRad h)) * cjdSphericalXi 3 2
    (cjdGroundRealU32.cartanRad h) * (1 + cjdL1Norm (cjdGroundRealU32.cartanRad h)) ^ 4)
    (cjdHaarMeasure 3 2 cjdGroundProbU22 cjdGroundRealU32.cartanMul cjdGroundRealU32.haarScale) :=
    by
  exact ⟨cjd_matrixRealization_valid 3 2, (cjd_embedUnitaryMat_indefUnitary 2 2 _).2.mpr
    (cjd_cartanBoost_unitary 2 2 _).2.2, cjd_priv_sub_openChamber 3 4 (by norm_num),
    (cjd_concrete_xi_integrable (Or.inr ⟨rfl, rfl⟩) cjdGroundProbU22 cjdGroundRealU32
      (cjd_matrixRealization_valid 3 2) 4).1⟩

end RepresentationTheory.RealReductive.CartanJacobianDecay
