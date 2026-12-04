module

public import PaperLib.NumberTheory.Automorphic.GindikinKarpelevichProduct.HeisenbergUnipotent
public import PaperLib.NumberTheory.LocalField.TateIntegral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Quasi-Split Rank-One Unitary Gindikin-Karpelevich Formula

We formalize the nonarchimedean measure-theoretic Gindikin-Karpelevich evaluation of K. F. Lai
(1980, *Duke Math. J.* 47, Proposition 3.5), W. Casselman (1980, *Compositio Math.* 40,
Theorem 3.1), and F. Shahidi (1981, *Amer. J. Math.* 103, Section 2) under standard Lean axioms,
covering unramified restriction of scalars `Res_{E/K} SL₂` and non-reduced relative root systems
of type `BC₁` with primary specialization to the quasi-split unitary group `SU(2, 1)` of root
multiplicities `(m_α, m_{2α}) = (2, 1)`.

## Main definitions

* `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.piAddHaar`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.supBall`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.supSphere`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.splitShellIndex`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.splitIwasawaHeight`: product Haar measure
  and ultrametric supremum balls, spheres, shell indices, and Iwasawa heights on `K^m`.
* `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.twoStepHaar`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.twoStepBall`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.twoStepShell`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.twoStepShellIndex`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.twoStepHeight`: two-step `BC₁` product Haar
  measure, valuation balls, parity shells, shell indices, and heights on `K^(2d₁) × K^m₂`.

## Main results

* `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.volume_supBall`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.volume_supSphere`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.integral_splitGindikinKarpelevich`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.cyclotomic_prod_euler_ratio`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.integral_resScalars_eq_cyclotomic_prod`:
  exact `Measure.pi` volumes on `K^m`, split Gindikin-Karpelevich Bochner integral, and degree-`f`
  cyclotomic restriction-of-scalars factorization.
* `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.volume_twoStepBall`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.volume_twoStepShell_odd`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.volume_twoStepShell_even`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.integral_twoStepGindikinKarpelevich_lai`:
  exact two-step parity shell volumes and Lai-Casselman `BC₁` Bochner integral evaluation.
* `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.integral_su21_eq_shahidi_euler_product`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.integral_su21_ne_r1_only`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.integral_splitGindikinKarpelevich_padic`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.integral_su21_padic`,
  `AutomorphicForm.GindikinKarpelevich.UnitaryRankOne.exists_padic_unitaryRankOne_witness`:
  full measure-theoretic Shahidi `m = 2` factorization for `SU(2, 1)`, sharpness of `r₂`, and
  concrete `ℚ_[p]` / `ℚ_[2]` evaluations.

## References

* S. G. Gindikin and F. I. Karpelevich, *Plancherel measure for symmetric Riemannian spaces of
  non-positive curvature*, Dokl. Akad. Nauk SSSR 145 (1962), 252-255.
* R. P. Langlands, *Euler Products*, Yale Mathematical Monographs 1, Yale Univ. Press, 1971.
* K. F. Lai, *Tamagawa number of reductive algebraic groups*, Duke Math. J. 47 (1980), 59-65.
* W. Casselman, *The unramified principal series of p-adic groups I: The spherical function*,
  Compositio Math. 40 (1980), 387-406.
* F. Shahidi, *On certain L-functions*, Amer. J. Math. 103 (1981), 297-355.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set TauCeti Topology ValuativeRel
open scoped ENNReal NNRat NNReal Pointwise WithZero

namespace AutomorphicForm.GindikinKarpelevich.UnitaryRankOne

/-! ### Section 1: Product Haar Measure, Supremum Balls/Spheres, and Split Rank-One Integral -/

private theorem integrable_and_integral_of_shell_partition {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (idx : X → ℕ)
    (hmeas : ∀ k : ℕ, MeasurableSet {x : X | idx x = k})
    (hfin : ∀ k : ℕ, μ {x : X | idx x = k} ≠ ∞)
    (c : ℂ) (hsum : Summable fun k : ℕ ↦ μ.real {x : X | idx x = k} * ‖c‖ ^ k) :
    Integrable (fun x : X ↦ c ^ idx x) μ ∧
      (∫ x : X, c ^ idx x ∂μ) = ∑' k : ℕ, (μ.real {x : X | idx x = k} : ℂ) * c ^ k := by
  let S : ℕ → Set X := fun k ↦ {x : X | idx x = k}
  have huniv : (⋃ k : ℕ, S k) = Set.univ := by
    ext x
    simp [S]
  have hdisj : Pairwise (Function.onFun Disjoint S) :=
    fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hxi hxj ↦ hij (hxi.symm.trans hxj)
  have hshell_int : ∀ k : ℕ, IntegrableOn (fun x : X ↦ c ^ idx x) (S k) μ := fun k ↦ by
    have hae : (fun _ : X ↦ c ^ k) =ᵐ[μ.restrict (S k)] (fun x : X ↦ c ^ idx x) :=
      ae_restrict_of_forall_mem (hmeas k) fun _ (hx : idx _ = k) ↦ congr_arg (c ^ ·) hx.symm
    refine ⟨aestronglyMeasurable_const.congr hae, ?_⟩
    rw [HasFiniteIntegral,
      setLIntegral_congr_fun (hmeas k) fun _ (hx : idx _ = k) ↦ congr_arg (‖c ^ ·‖ₑ) hx,
      setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.mpr (hfin k))
  have hnorm_eq : (fun k : ℕ ↦ ∫ x in S k, ‖c ^ idx x‖ ∂μ) =
      fun k : ℕ ↦ μ.real (S k) * ‖c‖ ^ k := funext fun k ↦ by
    have hfn : EqOn (fun x : X ↦ ‖c ^ idx x‖) (fun _ : X ↦ ‖c‖ ^ k) (S k) := fun x hx ↦ by
      have hx' : idx x = k := hx
      dsimp only
      rw [hx', norm_pow]
    rw [setIntegral_congr_fun (hmeas k) hfn, setIntegral_const, smul_eq_mul]
  have hint_union : IntegrableOn (fun x : X ↦ c ^ idx x) (⋃ k : ℕ, S k) μ :=
    integrableOn_iUnion_of_summable_integral_norm hshell_int (hnorm_eq.symm ▸ hsum)
  refine ⟨integrableOn_univ.mp (huniv ▸ hint_union), ?_⟩
  rw [← setIntegral_univ, ← huniv, integral_iUnion hmeas hdisj hint_union]
  refine tsum_congr fun k ↦ ?_
  rw [setIntegral_congr_fun (hmeas k) fun _ (hx : idx _ = k) ↦ congr_arg (c ^ ·) hx,
    setIntegral_const, ← Complex.coe_smul, smul_eq_mul]

private lemma setOf_natFind_eq_zero {X : Type*} {B : ℕ → Set X} [∀ x, DecidablePred (x ∈ B ·)]
    (hex : ∀ x : X, ∃ k : ℕ, x ∈ B k) :
    {x : X | Nat.find (hex x) = 0} = B 0 := by
  ext x
  exact Nat.find_eq_zero (hex x)

private lemma setOf_natFind_eq_succ {X : Type*} {B : ℕ → Set X} [∀ x, DecidablePred (x ∈ B ·)]
    (hmono : Monotone B) (hex : ∀ x : X, ∃ k : ℕ, x ∈ B k) (k : ℕ) :
    {x : X | Nat.find (hex x) = k + 1} = B (k + 1) \ B k := by
  ext x
  rw [Set.mem_ofPred_eq, Nat.find_eq_iff, Set.mem_sdiff]
  refine ⟨fun ⟨hk1, hlt⟩ ↦ ⟨hk1, hlt k (Nat.lt_succ_self k)⟩, fun ⟨hk1, hnk⟩ ↦ ⟨hk1, ?_⟩⟩
  exact fun j hj hxj ↦ hnk (hmono (Nat.lt_succ_iff.mp hj) hxj)

private lemma zpow_eq_succ_of_gt_le {q : ℚ≥0} (hq : 1 < q) {k : ℕ} {e : ℤ}
    (hgt : q ^ k < q ^ e) (hle : q ^ e ≤ q ^ (k + 1)) : q ^ e = q ^ (k + 1) := by
  rw [← zpow_natCast] at hgt hle ⊢
  have h1 := (zpow_lt_zpow_iff_right₀ hq).mp hgt
  have h2 := (zpow_le_zpow_iff_right₀ hq).mp hle
  congr 1
  omega

section SplitShellsAndIntegral

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private lemma measurableSet_valuationBall_local [MeasurableSpace K] [BorelSpace K] (n : ℤ) :
    MeasurableSet (valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [valuationBall_eq_smul_integer hϖ n]
  exact (Valuation.isOpen_integer.smul₀ (ϖ ^ n : Kˣ).ne_zero).measurableSet

private lemma valuationBall_antitone_local : Antitone (valuationBall K) := by
  intro m n hmn x hx
  rw [mem_valuationBall_iff_normalizedAbsoluteValue_le] at hx ⊢
  have hq1 : (1 : ℚ≥0) ≤ Nat.card 𝓀[K] := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  exact hx.trans (zpow_le_zpow_right₀ hq1 (neg_le_neg hmn))

private lemma ennreal_zpow_pow_nat {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqt : q ≠ ∞) (m : ℕ) (n : ℤ) :
    (q ^ (-n)) ^ m = q ^ (-(m : ℤ) * n) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hexp : -((k + 1 : ℕ) : ℤ) * n = -(k : ℤ) * n + (-n) := by
      push_cast
      ring
    rw [pow_succ, ih, hexp, ENNReal.zpow_add hq0 hqt]

/-- Product additive Haar measure `μ_K^⊗m` on `K^m = (Fin m → K)`, normalized by
`μ_K^⊗m(𝒪_K^m) = 1`. -/
noncomputable def piAddHaar [MeasurableSpace K] [BorelSpace K] (m : ℕ) :
    Measure (Fin m → K) :=
  Measure.pi fun _ : Fin m ↦ localAddHaar K

/-- `piAddHaar K m` is σ-finite as a finite product of σ-finite additive Haar measures. -/
private theorem instSigmaFinitePiAddHaar [MeasurableSpace K] [BorelSpace K] (m : ℕ) :
    SigmaFinite (piAddHaar K m) := by
  unfold piAddHaar
  infer_instance

attribute [local instance] instSigmaFinitePiAddHaar

/-- Ultrametric supremum ball `B_K^(m)(n) = ∏_{i < m} B_K(n)` in `K^m`. -/
def supBall (m : ℕ) (n : ℤ) : Set (Fin m → K) :=
  Set.univ.pi fun _ : Fin m ↦ valuationBall K n

/-- Ultrametric supremum sphere `S_K^(m)(n) = B_K^(m)(n) \ B_K^(m)(n + 1)` in `K^m`. -/
def supSphere (m : ℕ) (n : ℤ) : Set (Fin m → K) :=
  supBall K m n \ supBall K m (n + 1)

/-- Coordinatewise characterization of `supBall K m n`. -/
@[simp]
theorem mem_supBall_iff {m : ℕ} {n : ℤ} {x : Fin m → K} :
    x ∈ supBall K m n ↔ ∀ i : Fin m, x i ∈ valuationBall K n := by
  simp [supBall]

/-- Coordinatewise characterization of `supSphere K m n`. -/
theorem mem_supSphere_iff {m : ℕ} {n : ℤ} {x : Fin m → K} :
    x ∈ supSphere K m n ↔
      (∀ i : Fin m, x i ∈ valuationBall K n) ∧
        ∃ i : Fin m, x i ∈ valuationSphere K n := by
  rw [supSphere, Set.mem_sdiff, mem_supBall_iff, mem_supBall_iff, not_forall]
  refine and_congr_right fun hall ↦ exists_congr fun i ↦ ?_
  rw [valuationSphere_eq_sdiff, Set.mem_sdiff]
  exact ⟨fun hni ↦ ⟨hall i, hni⟩, fun h ↦ h.2⟩

private lemma supBall_antitone (m : ℕ) : Antitone (supBall K m) := by
  intro a b hab x hx
  rw [mem_supBall_iff] at hx ⊢
  exact fun i ↦ valuationBall_antitone_local K hab (hx i)

private lemma measurableSet_supBall [MeasurableSpace K] [BorelSpace K] (m : ℕ) (n : ℤ) :
    MeasurableSet (supBall K m n) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_valuationBall_local K n

private lemma measurableSet_supSphere [MeasurableSpace K] [BorelSpace K] (m : ℕ) (n : ℤ) :
    MeasurableSet (supSphere K m n) :=
  (measurableSet_supBall K m n).diff (measurableSet_supBall K m (n + 1))

private lemma exists_mem_valuationBall_neg_nat (a : K) :
    ∃ k : ℕ, a ∈ valuationBall K (-(k : ℤ)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, zero_mem_valuationBall 0⟩
  · let u : Kˣ := Units.mk0 a ha
    let v : ℤ := (normalizedValuation K u).toAdd
    refine ⟨v.natAbs, ?_⟩
    rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_neg]
    have hc := normalizedAbsoluteValue_coe (K := K) u
    rw [Units.val_mk0] at hc
    rw [hc]
    have hq1 : (1 : ℚ≥0) ≤ Nat.card 𝓀[K] := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
    exact zpow_le_zpow_right₀ hq1 (by omega)

/-- Exhaustion of `K^m` by negative-valuation supremum balls `supBall K m (-k)`. -/
theorem exists_mem_supBall_neg_nat (m : ℕ) (x : Fin m → K) :
    ∃ k : ℕ, x ∈ supBall K m (-(k : ℤ)) := by
  choose f hf using fun i : Fin m ↦ exists_mem_valuationBall_neg_nat K (x i)
  refine ⟨Finset.univ.sup f, ?_⟩
  rw [mem_supBall_iff]
  exact fun i ↦ valuationBall_antitone_local K
    (neg_le_neg (Int.ofNat_le.mpr (Finset.le_sup (Finset.mem_univ i)))) (hf i)

/-- Least shell exponent `ℓ_K^(m)(x) ∈ ℕ` such that `x ∈ supBall K m (-ℓ)`. -/
noncomputable def splitShellIndex (m : ℕ) (x : Fin m → K) : ℕ :=
  @Nat.find (fun k : ℕ ↦ x ∈ supBall K m (-(k : ℤ))) (Classical.decPred _)
    (exists_mem_supBall_neg_nat K m x)

/-- Split Iwasawa height `H_K^(m)(x) = max(1, sup_i |x_i|_K) ∈ ℝ`. -/
noncomputable def splitIwasawaHeight (m : ℕ) (x : Fin m → K) : ℝ :=
  (((max (1 : ℚ≥0)
    (Finset.univ.sup fun i : Fin m ↦ normalizedAbsoluteValue K (x i))) : ℚ≥0) : ℝ)

/-- Exact `Measure.pi` volume of `supBall K m n`: `q ^ (-m * n)`. -/
@[simp]
theorem volume_supBall [MeasurableSpace K] [BorelSpace K] (m : ℕ) (n : ℤ) :
    piAddHaar K m (supBall K m n) = (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(m : ℤ) * n) := by
  have hq0 : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hqt : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [piAddHaar, supBall, Measure.pi_pi]
  simp only [localAddHaar_valuationBall, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact ennreal_zpow_pow_nat hq0 hqt m n

/-- Exact `Measure.pi` volume of `supSphere K m n`: `(1 - q ^ (-m)) * q ^ (-m * n)`. -/
theorem volume_supSphere [MeasurableSpace K] [BorelSpace K] (m : ℕ) (n : ℤ) :
    piAddHaar K m (supSphere K m n) =
      (1 - (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(m : ℤ))) *
        (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(m : ℤ) * n) := by
  have hq0 : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hqt : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hfin : piAddHaar K m (supBall K m (n + 1)) ≠ ∞ := by
    rw [volume_supBall]
    exact ENNReal.zpow_ne_top hq0 hqt _
  rw [supSphere,
    measure_sdiff (supBall_antitone K m (by omega))
      (measurableSet_supBall K m (n + 1)).nullMeasurableSet hfin,
    volume_supBall, volume_supBall,
    show -(m : ℤ) * (n + 1) = -(m : ℤ) + -(m : ℤ) * n by ring,
    ENNReal.zpow_add hq0 hqt,
    ENNReal.sub_mul (fun _ _ ↦ ENNReal.zpow_ne_top hq0 hqt _), one_mul]

/-- When `0 < m`, every ultrametric supremum sphere `supSphere K m n` has strictly positive Haar
volume. -/
theorem volume_supSphere_pos [MeasurableSpace K] [BorelSpace K] {m : ℕ} (hm : 0 < m) (n : ℤ) :
    0 < piAddHaar K m (supSphere K m n) := by
  have hq1 : (1 : ℝ≥0∞) < Nat.card 𝓀[K] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hq0 : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hqt : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [volume_supSphere]
  refine ENNReal.mul_pos (tsub_pos_iff_lt.mpr ?_).ne' (ENNReal.zpow_pos hq0 hqt _).ne'
  rw [ENNReal.zpow_neg, zpow_natCast]
  exact ENNReal.inv_lt_one.mpr (one_lt_pow₀ hq1 hm.ne')

/-- Pointwise identity `splitIwasawaHeight K m x = q ^ splitShellIndex K m x`. -/
theorem splitIwasawaHeight_eq_pow_shellIndex (m : ℕ) (x : Fin m → K) :
    splitIwasawaHeight K m x = (Nat.card 𝓀[K] : ℝ) ^ splitShellIndex K m x := by
  classical
  have hq1 : (1 : ℚ≥0) < Nat.card 𝓀[K] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  let qQ : ℚ≥0 := Nat.card 𝓀[K]
  let s₀ : ℚ≥0 := Finset.univ.sup fun i : Fin m ↦ normalizedAbsoluteValue K (x i)
  let hQ : ℚ≥0 := max 1 s₀
  suffices h_eq : hQ = qQ ^ splitShellIndex K m x by
    rw [splitIwasawaHeight, show max (1 : ℚ≥0) _ = hQ from rfl, h_eq]
    push_cast [qQ]
    rfl
  have hmem_iff : ∀ k : ℕ, hQ ≤ qQ ^ k ↔ x ∈ supBall K m (-(k : ℤ)) := fun k ↦ by
    simp only [hQ, s₀, mem_supBall_iff, max_le_iff, one_le_pow₀ hq1.le, true_and, Finset.sup_le_iff,
      Finset.mem_univ, forall_true_left, mem_valuationBall_iff_normalizedAbsoluteValue_le,
      neg_neg, zpow_natCast, qQ]
  have hidx_eq : splitShellIndex K m x = Nat.find (exists_mem_supBall_neg_nat K m x) := by
    unfold splitShellIndex
    congr
  rcases hk : splitShellIndex K m x with _ | k
  · have hx0 := (Nat.find_eq_zero (exists_mem_supBall_neg_nat K m x)).mp (hidx_eq.symm.trans hk)
    exact le_antisymm (((hmem_iff 0).mpr hx0).trans_eq (pow_zero qQ).symm)
      ((pow_zero qQ).symm.le.trans (le_max_left 1 s₀))
  · have hfind := (Nat.find_eq_iff (exists_mem_supBall_neg_nat K m x)).mp (hidx_eq.symm.trans hk)
    have hle_succ : hQ ≤ qQ ^ (k + 1) := (hmem_iff (k + 1)).mpr hfind.1
    have hnle_k : qQ ^ k < hQ := not_le.mp fun hle ↦
      hfind.2 k (Nat.lt_succ_self k) ((hmem_iff k).mp hle)
    have hsup_gt : qQ ^ k < s₀ := by
      by_contra! hle
      exact hnle_k.not_ge (max_le (one_le_pow₀ hq1.le) hle)
    obtain ⟨i₀, _, hi₀⟩ := Finset.lt_sup_iff.mp hsup_gt
    have hx_ne : x i₀ ≠ 0 := by
      intro hx0
      rw [hx0] at hi₀
      simp at hi₀
    let u : Kˣ := Units.mk0 (x i₀) hx_ne
    have habs : normalizedAbsoluteValue K (x i₀) = qQ ^ (-(normalizedValuation K u).toAdd) := by
      simpa [qQ, u] using normalizedAbsoluteValue_coe (K := K) u
    have hi_s₀ : normalizedAbsoluteValue K (x i₀) ≤ s₀ :=
      Finset.le_sup (f := fun i : Fin m ↦ normalizedAbsoluteValue K (x i)) (Finset.mem_univ i₀)
    have hi_le : normalizedAbsoluteValue K (x i₀) ≤ qQ ^ (k + 1) :=
      hi_s₀.trans ((le_max_right 1 s₀).trans hle_succ)
    have hval_eq := zpow_eq_succ_of_gt_le hq1 (habs ▸ hi₀) (habs ▸ hi_le)
    refine le_antisymm hle_succ ?_
    exact (habs.trans hval_eq).symm.le.trans (hi_s₀.trans (le_max_right 1 s₀))

private lemma setOf_splitShellIndex_zero (m : ℕ) :
    {x : Fin m → K | splitShellIndex K m x = 0} = supBall K m 0 := by
  classical
  have hcongr : ∀ x, splitShellIndex K m x = Nat.find (exists_mem_supBall_neg_nat K m x) :=
    fun x ↦ by
      unfold splitShellIndex
      congr
  simp_rw [hcongr]
  exact setOf_natFind_eq_zero (exists_mem_supBall_neg_nat K m)

private lemma setOf_splitShellIndex_succ (m k : ℕ) :
    {x : Fin m → K | splitShellIndex K m x = k + 1} = supSphere K m (-((k + 1 : ℕ) : ℤ)) := by
  classical
  have hcongr : ∀ x, splitShellIndex K m x = Nat.find (exists_mem_supBall_neg_nat K m x) :=
    fun x ↦ by
      unfold splitShellIndex
      congr
  have hmono : Monotone (fun r : ℕ ↦ supBall K m (-(r : ℤ))) :=
    fun _ _ hab ↦ supBall_antitone K m (neg_le_neg (Int.ofNat_le.mpr hab))
  simp_rw [hcongr]
  rw [setOf_natFind_eq_succ hmono (exists_mem_supBall_neg_nat K m) k, supSphere]
  congr 2
  push_cast
  ring

private lemma piAddHaar_real_shell [MeasurableSpace K] [BorelSpace K] (m k : ℕ) :
    (piAddHaar K m).real {x : Fin m → K | splitShellIndex K m x = k + 1} =
      (1 - ((Nat.card 𝓀[K] : ℝ) ^ m)⁻¹) * ((Nat.card 𝓀[K] : ℝ) ^ m) ^ (k + 1) := by
  have hinv_le : ((Nat.card 𝓀[K] : ℝ≥0∞) ^ m)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (one_le_pow₀ (by exact_mod_cast Nat.card_pos))
  have hexp : -(m : ℤ) * -((k + 1 : ℕ) : ℤ) = ((m * (k + 1) : ℕ) : ℤ) := by
    push_cast
    ring
  rw [setOf_splitShellIndex_succ, Measure.real, volume_supSphere, hexp, zpow_natCast,
    ENNReal.zpow_neg, zpow_natCast, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le hinv_le ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast, pow_mul]

private lemma split_shell_cancel {F : Type*} [Field F] {q : F} (hq : q ≠ 0) (m k : ℕ) (w : F) :
    (1 - (q ^ m)⁻¹) * (q ^ m) ^ (k + 1) * ((q ^ m)⁻¹ * w) ^ (k + 1) =
      (1 - (q ^ m)⁻¹) * w * w ^ k := by
  have hqm : q ^ m ≠ 0 := pow_ne_zero m hq
  rw [mul_pow]
  calc
    (1 - (q ^ m)⁻¹) * (q ^ m) ^ (k + 1) * (((q ^ m)⁻¹) ^ (k + 1) * w ^ (k + 1)) =
        (1 - (q ^ m)⁻¹) * ((q ^ m * (q ^ m)⁻¹) ^ (k + 1)) * (w * w ^ k) := by
      rw [← mul_pow, pow_succ']
      ring
    _ = (1 - (q ^ m)⁻¹) * w * w ^ k := by
      rw [mul_inv_cancel₀ hqm, one_pow, mul_one]
      ring

private lemma measurableSet_splitShell [MeasurableSpace K] [BorelSpace K] (m : ℕ) :
    ∀ k : ℕ, MeasurableSet {x : Fin m → K | splitShellIndex K m x = k}
  | 0 => setOf_splitShellIndex_zero K m ▸ measurableSet_supBall K m 0
  | k + 1 => setOf_splitShellIndex_succ K m k ▸ measurableSet_supSphere K m _

private lemma measure_splitShell_ne_top [MeasurableSpace K] [BorelSpace K] (m : ℕ) :
    ∀ k : ℕ, piAddHaar K m {x : Fin m → K | splitShellIndex K m x = k} ≠ ∞
  | 0 => by
    rw [setOf_splitShellIndex_zero, volume_supBall]
    exact ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _) _
  | k + 1 => by
    rw [setOf_splitShellIndex_succ, volume_supSphere]
    exact ENNReal.mul_ne_top (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
      (ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _) _)

private lemma summable_splitShell_norm [MeasurableSpace K] [BorelSpace K] (m : ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    Summable fun k : ℕ ↦
      (piAddHaar K m).real {x : Fin m → K | splitShellIndex K m x = k} *
        ‖(Nat.card 𝓀[K] : ℂ) ^ (-(m : ℤ)) * z‖ ^ k := by
  have hq_r : (Nat.card 𝓀[K] : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let c : ℂ := (Nat.card 𝓀[K] : ℂ) ^ (-(m : ℤ)) * z
  have hc_eq : c = (((Nat.card 𝓀[K] : ℂ) ^ m)⁻¹) * z := by
    simp only [c, zpow_neg, zpow_natCast]
  have hc_norm : ‖c‖ = ((Nat.card 𝓀[K] : ℝ) ^ m)⁻¹ * ‖z‖ := by
    rw [hc_eq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  refine Summable.comp_nat_add (k := 1) ?_
  have hterm : (fun k : ℕ ↦
      (piAddHaar K m).real {x : Fin m → K | splitShellIndex K m x = k + 1} * ‖c‖ ^ (k + 1)) =
      fun k : ℕ ↦ (1 - ((Nat.card 𝓀[K] : ℝ) ^ m)⁻¹) * ‖z‖ * ‖z‖ ^ k := funext fun k ↦ by
    rw [piAddHaar_real_shell K m k, hc_norm]
    exact split_shell_cancel hq_r m k ‖z‖
  rw [hterm]
  exact (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left _

/-- Integrability of the split rank-one shell weight `(q ^ (-m) * z) ^ splitShellIndex K m x`
on `K^m` for `‖z‖ < 1`. -/
theorem integrable_splitShellWeight [MeasurableSpace K] [BorelSpace K] (m : ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    Integrable
      (fun x : Fin m → K ↦ ((Nat.card 𝓀[K] : ℂ) ^ (-(m : ℤ)) * z) ^ splitShellIndex K m x)
      (piAddHaar K m) :=
  (integrable_and_integral_of_shell_partition (piAddHaar K m) (splitShellIndex K m)
    (measurableSet_splitShell K m) (measure_splitShell_ne_top K m) _
    (summable_splitShell_norm K m hz)).1

/-- **Split rank-one Gindikin-Karpelevich integral on `K^m`:** for `‖z‖ < 1`,
`∫ x, (q ^ (-m) * z) ^ splitShellIndex K m x ∂(piAddHaar K m) = (1 - q ^ (-m) * z) / (1 - z)`. -/
theorem integral_splitGindikinKarpelevich [MeasurableSpace K] [BorelSpace K] (m : ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    (∫ x : Fin m → K,
        ((Nat.card 𝓀[K] : ℂ) ^ (-(m : ℤ)) * z) ^ splitShellIndex K m x ∂(piAddHaar K m)) =
      (1 - (Nat.card 𝓀[K] : ℂ) ^ (-(m : ℤ)) * z) / (1 - z) := by
  have hq_c : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ lt_irrefl (1 : ℝ) (by simp [← h] at hz)
  let c : ℂ := (Nat.card 𝓀[K] : ℂ) ^ (-(m : ℤ)) * z
  rw [(integrable_and_integral_of_shell_partition (piAddHaar K m) (splitShellIndex K m)
    (measurableSet_splitShell K m) (measure_splitShell_ne_top K m) c
    (summable_splitShell_norm K m hz)).2]
  let f : ℕ → ℂ := fun k ↦
    ((piAddHaar K m).real {x : Fin m → K | splitShellIndex K m x = k} : ℂ) * c ^ k
  have hf0 : f 0 = 1 := by
    dsimp only [f]
    rw [setOf_splitShellIndex_zero, Measure.real, volume_supBall, mul_zero, zpow_zero,
      ENNReal.toReal_one, Complex.ofReal_one, pow_zero, mul_one]
  have hf_succ : ∀ k : ℕ, f (k + 1) = (1 - ((Nat.card 𝓀[K] : ℂ) ^ m)⁻¹) * z * z ^ k :=
    fun k ↦ by
      dsimp only [f]
      rw [piAddHaar_real_shell K m k]
      push_cast
      simp only [c, zpow_neg, zpow_natCast]
      exact split_shell_cancel hq_c m k z
  have hhas_tail : HasSum (fun k : ℕ ↦ f (k + 1))
      ((1 - ((Nat.card 𝓀[K] : ℂ) ^ m)⁻¹) * z * (1 - z)⁻¹) := by
    simp_rw [hf_succ]
    exact (hasSum_geometric_of_norm_lt_one hz).mul_left _
  have hhas_full := HasSum.zero_add hhas_tail
  rw [hf0] at hhas_full
  change (∑' k : ℕ, f k) = _
  rw [hhas_full.tsum_eq, zpow_neg, zpow_natCast]
  field_simp [h1z]
  ring

/-- Complex-power form of the split rank-one Gindikin-Karpelevich integral for `0 < s.re`. -/
theorem integral_splitIwasawaHeight_cpow [MeasurableSpace K] [BorelSpace K] (m : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    (∫ x : Fin m → K,
        (splitIwasawaHeight K m x : ℂ) ^ (-(s + (m : ℂ))) ∂(piAddHaar K m)) =
      (1 - (Nat.card 𝓀[K] : ℂ) ^ (-(s + (m : ℂ)))) /
        (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) := by
  have hq_c : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hz : ‖(Nat.card 𝓀[K] : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos Nat.card_pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])) (neg_lt_zero.mpr hs)
  have hcpow : (Nat.card 𝓀[K] : ℂ) ^ (-(s + (m : ℂ))) =
      (Nat.card 𝓀[K] : ℂ) ^ (-(m : ℤ)) * (Nat.card 𝓀[K] : ℂ) ^ (-s) := by
    rw [show -(s + (m : ℂ)) = -(m : ℂ) + -s by ring, Complex.cpow_add _ _ hq_c,
      ← Complex.cpow_intCast (Nat.card 𝓀[K] : ℂ) (-(m : ℤ)), Int.cast_neg, Int.cast_natCast]
  have hpt : ∀ x : Fin m → K,
      (splitIwasawaHeight K m x : ℂ) ^ (-(s + (m : ℂ))) =
        ((Nat.card 𝓀[K] : ℂ) ^ (-(m : ℤ)) * (Nat.card 𝓀[K] : ℂ) ^ (-s)) ^
          splitShellIndex K m x := fun x ↦ by
    rw [splitIwasawaHeight_eq_pow_shellIndex K m x, Complex.ofReal_pow, Complex.ofReal_natCast,
      ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, hcpow]
  simp_rw [hpt]
  rw [integral_splitGindikinKarpelevich K m hz, hcpow]

private lemma prod_fin_one_sub_pow_mul {f : ℕ} (hf : 0 < f) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ f)
    (w : ℂ) :
    (∏ k : Fin f, (1 - ζ ^ (k : ℕ) * w)) = 1 - w ^ f := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [zero_pow hf.ne']
  · have hpoly := Polynomial.X_pow_sub_one_eq_prod hf hζ
    have hfinset : nthRootsFinset f (1 : ℂ) = (Finset.range f).image (ζ ^ ·) := by
      have hmult := hζ.nthRoots_eq (one_pow f)
      simp only [mul_one] at hmult
      ext a
      simp [nthRootsFinset, hmult]
    rw [hfinset, Finset.prod_image (fun i hi j hj hij ↦
      hζ.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij)] at hpoly
    have heval := congr_arg (Polynomial.eval w⁻¹) hpoly
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C, ← Fin.prod_univ_eq_prod_range] at heval
    have hmul := congr_arg (fun t : ℂ ↦ w ^ f * t) heval
    have hlhs : w ^ f * (w⁻¹ ^ f - 1) = 1 - w ^ f := by
      rw [mul_sub, ← mul_pow, mul_inv_cancel₀ hw, one_pow, mul_one]
    have hrhs : w ^ f * (∏ k : Fin f, (w⁻¹ - ζ ^ (k : ℕ))) =
        ∏ k : Fin f, (1 - ζ ^ (k : ℕ) * w) := by
      rw [show w ^ f = ∏ _ : Fin f, w by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [mul_sub, mul_inv_cancel₀ hw]
      ring
    exact hrhs.symm.trans (hmul.symm.trans hlhs)

/-- Cyclotomic degree-`f` Euler-ratio factorization for unramified restriction of scalars:
`∏ k : Fin f, (1 - q₀⁻¹ * ζ ^ k * w) / (1 - ζ ^ k * w) = (1 - q₀ ^ (-f) * w ^ f) / (1 - w ^ f)`.
-/
theorem cyclotomic_prod_euler_ratio {f : ℕ} (hf : 0 < f) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ f)
    (q₀ w : ℂ) :
    (∏ k : Fin f, (1 - q₀⁻¹ * ζ ^ (k : ℕ) * w) / (1 - ζ ^ (k : ℕ) * w)) =
      (1 - q₀ ^ (-(f : ℤ)) * w ^ f) / (1 - w ^ f) := by
  rw [Finset.prod_div_distrib]
  have hnum : (∏ k : Fin f, (1 - q₀⁻¹ * ζ ^ (k : ℕ) * w)) = 1 - q₀ ^ (-(f : ℤ)) * w ^ f := by
    have heq : (∏ k : Fin f, (1 - q₀⁻¹ * ζ ^ (k : ℕ) * w)) =
        ∏ k : Fin f, (1 - ζ ^ (k : ℕ) * (q₀⁻¹ * w)) :=
      Finset.prod_congr rfl fun _ _ ↦ by ring
    rw [heq, prod_fin_one_sub_pow_mul hf hζ (q₀⁻¹ * w), mul_pow, inv_pow, zpow_neg, zpow_natCast]
  rw [hnum, prod_fin_one_sub_pow_mul hf hζ w]

/-- Unramified restriction-of-scalars `Res_{E/K} SL₂` Gindikin-Karpelevich integral on `K^f`
factored over the `f`-th roots of unity. -/
theorem integral_resScalars_eq_cyclotomic_prod [MeasurableSpace K] [BorelSpace K] {f : ℕ}
    (hf : 0 < f) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ f) {w : ℂ} (hw : ‖w‖ < 1) :
    (∫ x : Fin f → K,
        ((Nat.card 𝓀[K] : ℂ) ^ (-(f : ℤ)) * w ^ f) ^ splitShellIndex K f x ∂(piAddHaar K f)) =
      ∏ k : Fin f, (1 - (Nat.card 𝓀[K] : ℂ)⁻¹ * ζ ^ (k : ℕ) * w) / (1 - ζ ^ (k : ℕ) * w) := by
  have hwf : ‖w ^ f‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg w) hw hf.ne'
  rw [integral_splitGindikinKarpelevich K f hwf, cyclotomic_prod_euler_ratio hf hζ]

end SplitShellsAndIntegral

/-! ### Section 2: Two-Step `BC₁` Valuation Shells and Gindikin-Karpelevich-Lai Evaluation -/

section TwoStepBC1

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

attribute [local instance] instSigmaFinitePiAddHaar

/-- Product additive Haar measure `μ_{d₁, m₂} = μ_K^⊗(2d₁) ⊗ μ_K^⊗m₂` on `K^(2d₁) × K^m₂`. -/
noncomputable def twoStepHaar [MeasurableSpace K] [BorelSpace K] (d₁ m₂ : ℕ) :
    Measure ((Fin (2 * d₁) → K) × (Fin m₂ → K)) :=
  (piAddHaar K (2 * d₁)).prod (piAddHaar K m₂)

/-- Two-step `BC₁` valuation ball `ℬ_{d₁, m₂}(k)` cut out by `|x_i|_K^2 ≤ q^k` and `|y_j|_K ≤ q^k`.
-/
def twoStepBall (d₁ m₂ k : ℕ) : Set ((Fin (2 * d₁) → K) × (Fin m₂ → K)) :=
  {p | (∀ i : Fin (2 * d₁),
        normalizedAbsoluteValue K (p.1 i) ^ 2 ≤ (Nat.card 𝓀[K] : ℚ≥0) ^ k) ∧
      (∀ j : Fin m₂,
        normalizedAbsoluteValue K (p.2 j) ≤ (Nat.card 𝓀[K] : ℚ≥0) ^ k)}

/-- Two-step `BC₁` valuation shell `𝒮_{d₁, m₂}(k)`: `ℬ(0)` at `k = 0` and `ℬ(k) \ ℬ(k - 1)` for
`k ≥ 1`. -/
def twoStepShell (d₁ m₂ : ℕ) : ℕ → Set ((Fin (2 * d₁) → K) × (Fin m₂ → K))
  | 0 => twoStepBall K d₁ m₂ 0
  | k + 1 => twoStepBall K d₁ m₂ (k + 1) \ twoStepBall K d₁ m₂ k

private lemma sq_normalizedAbsoluteValue_le_iff (a : K) (k : ℕ) :
    normalizedAbsoluteValue K a ^ 2 ≤ (Nat.card 𝓀[K] : ℚ≥0) ^ k ↔
      a ∈ valuationBall K (-((k / 2 : ℕ) : ℤ)) := by
  have hq1 : (1 : ℚ≥0) < Nat.card 𝓀[K] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hq0 : (Nat.card 𝓀[K] : ℚ≥0) ≠ 0 := (zero_lt_one.trans hq1).ne'
  rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_neg, zpow_natCast]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · let u : Kˣ := Units.mk0 a ha
    have habs : normalizedAbsoluteValue K a =
        (Nat.card 𝓀[K] : ℚ≥0) ^ (-(normalizedValuation K u).toAdd) := by
      simpa [u] using normalizedAbsoluteValue_coe (K := K) u
    rw [habs, sq, ← zpow_add₀ hq0, ← two_mul, ← zpow_natCast, ← zpow_natCast,
      zpow_le_zpow_iff_right₀ hq1, zpow_le_zpow_iff_right₀ hq1]
    omega

/-- Parity factorization of the two-step Heisenberg ball:
`twoStepBall K d₁ m₂ k = supBall K (2 * d₁) (-⌊k / 2⌋) ×ˢ supBall K m₂ (-k)`. -/
theorem twoStepBall_eq_supBall_prod (d₁ m₂ k : ℕ) :
    twoStepBall K d₁ m₂ k =
      supBall K (2 * d₁) (-((k / 2 : ℕ) : ℤ)) ×ˢ supBall K m₂ (-((k : ℕ) : ℤ)) := by
  ext ⟨x, y⟩
  simp only [twoStepBall, Set.mem_ofPred_eq, mem_prod, mem_supBall_iff,
    sq_normalizedAbsoluteValue_le_iff, mem_valuationBall_iff_normalizedAbsoluteValue_le,
    neg_neg, zpow_natCast]

private lemma twoStepBall_mono (d₁ m₂ : ℕ) : Monotone (twoStepBall K d₁ m₂) := by
  intro a b hab p hp
  have hpow : (Nat.card 𝓀[K] : ℚ≥0) ^ a ≤ (Nat.card 𝓀[K] : ℚ≥0) ^ b :=
    pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne') hab
  exact ⟨fun i ↦ (hp.1 i).trans hpow, fun j ↦ (hp.2 j).trans hpow⟩

/-- Exhaustion of `K^(2d₁) × K^m₂` by two-step valuation balls `twoStepBall K d₁ m₂ k`. -/
theorem exists_mem_twoStepBall (d₁ m₂ : ℕ) (p : (Fin (2 * d₁) → K) × (Fin m₂ → K)) :
    ∃ k : ℕ, p ∈ twoStepBall K d₁ m₂ k := by
  obtain ⟨k₁, hk₁⟩ := exists_mem_supBall_neg_nat K (2 * d₁) p.1
  obtain ⟨k₂, hk₂⟩ := exists_mem_supBall_neg_nat K m₂ p.2
  refine ⟨max (2 * k₁) k₂, ?_⟩
  rw [twoStepBall_eq_supBall_prod, mem_prod]
  exact ⟨supBall_antitone K (2 * d₁) (neg_le_neg (Int.ofNat_le.mpr (by omega))) hk₁,
    supBall_antitone K m₂ (neg_le_neg (Int.ofNat_le.mpr (le_max_right _ _))) hk₂⟩

/-- Two-step valuation-shell index `ℓ_{d₁, m₂}(x, y) ∈ ℕ`. -/
noncomputable def twoStepShellIndex (d₁ m₂ : ℕ) (p : (Fin (2 * d₁) → K) × (Fin m₂ → K)) : ℕ :=
  @Nat.find (fun k : ℕ ↦ p ∈ twoStepBall K d₁ m₂ k) (Classical.decPred _)
    (exists_mem_twoStepBall K d₁ m₂ p)

/-- Two-step Iwasawa height `H_{d₁, m₂}(x, y) = max(1, sup_i |x_i|_K^2, sup_j |y_j|_K) ∈ ℝ`. -/
noncomputable def twoStepHeight (d₁ m₂ : ℕ) (p : (Fin (2 * d₁) → K) × (Fin m₂ → K)) : ℝ :=
  (((max (1 : ℚ≥0)
    (max (Finset.univ.sup fun i : Fin (2 * d₁) ↦ normalizedAbsoluteValue K (p.1 i) ^ 2)
         (Finset.univ.sup fun j : Fin m₂ ↦ normalizedAbsoluteValue K (p.2 j)))) : ℚ≥0) : ℝ)

private lemma setOf_twoStepShellIndex_eq (d₁ m₂ k : ℕ) :
    {p : (Fin (2 * d₁) → K) × (Fin m₂ → K) | twoStepShellIndex K d₁ m₂ p = k} =
      twoStepShell K d₁ m₂ k := by
  classical
  have hcongr : ∀ p, twoStepShellIndex K d₁ m₂ p = Nat.find (exists_mem_twoStepBall K d₁ m₂ p) :=
    fun p ↦ by
      unfold twoStepShellIndex
      congr
  simp_rw [hcongr]
  cases k with
  | zero => exact setOf_natFind_eq_zero (exists_mem_twoStepBall K d₁ m₂)
  | succ r =>
    exact setOf_natFind_eq_succ (twoStepBall_mono K d₁ m₂) (exists_mem_twoStepBall K d₁ m₂) r

private lemma measurableSet_twoStepBall [MeasurableSpace K] [BorelSpace K] (d₁ m₂ k : ℕ) :
    MeasurableSet (twoStepBall K d₁ m₂ k) :=
  twoStepBall_eq_supBall_prod K d₁ m₂ k ▸
    (measurableSet_supBall K (2 * d₁) _).prod (measurableSet_supBall K m₂ _)

private lemma measurableSet_twoStepShell [MeasurableSpace K] [BorelSpace K] (d₁ m₂ : ℕ) :
    ∀ k : ℕ, MeasurableSet (twoStepShell K d₁ m₂ k)
  | 0 => measurableSet_twoStepBall K d₁ m₂ 0
  | r + 1 =>
    (measurableSet_twoStepBall K d₁ m₂ (r + 1)).diff (measurableSet_twoStepBall K d₁ m₂ r)

/-- Exact product Haar volume of `twoStepBall K d₁ m₂ k`: `q ^ (2 * d₁ * (k / 2) + m₂ * k)`. -/
@[simp]
theorem volume_twoStepBall [MeasurableSpace K] [BorelSpace K] (d₁ m₂ k : ℕ) :
    twoStepHaar K d₁ m₂ (twoStepBall K d₁ m₂ k) =
      (Nat.card 𝓀[K] : ℝ≥0∞) ^ (2 * d₁ * (k / 2) + m₂ * k) := by
  have hexp₁ : -((2 * d₁ : ℕ) : ℤ) * -((k / 2 : ℕ) : ℤ) = ((2 * d₁ * (k / 2) : ℕ) : ℤ) := by
    push_cast
    ring
  have hexp₂ : -(m₂ : ℤ) * -((k : ℕ) : ℤ) = ((m₂ * k : ℕ) : ℤ) := by
    push_cast
    ring
  rw [twoStepHaar, twoStepBall_eq_supBall_prod, Measure.prod_prod, volume_supBall, volume_supBall,
    hexp₁, hexp₂, zpow_natCast, zpow_natCast, ← pow_add]

/-- Exact product Haar volume of odd two-step shells `twoStepShell K d₁ m₂ (2 * j + 1)`. -/
theorem volume_twoStepShell_odd [MeasurableSpace K] [BorelSpace K] (d₁ m₂ j : ℕ) :
    twoStepHaar K d₁ m₂ (twoStepShell K d₁ m₂ (2 * j + 1)) =
      (1 - (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(m₂ : ℤ))) *
        (Nat.card 𝓀[K] : ℝ≥0∞) ^ (2 * d₁ * j + m₂ * (2 * j + 1)) := by
  have hq0 : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hqt : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hfin : twoStepHaar K d₁ m₂ (twoStepBall K d₁ m₂ (2 * j)) ≠ ∞ := by
    rw [volume_twoStepBall]
    exact ENNReal.pow_ne_top hqt
  rw [twoStepShell,
    measure_sdiff (twoStepBall_mono K d₁ m₂ (Nat.le_succ (2 * j)))
      (measurableSet_twoStepBall K d₁ m₂ (2 * j)).nullMeasurableSet hfin,
    volume_twoStepBall, volume_twoStepBall,
    show (2 * j + 1) / 2 = j by omega, show (2 * j) / 2 = j by omega,
    ← zpow_natCast, ← zpow_natCast]
  have hsplit : (Nat.card 𝓀[K] : ℝ≥0∞) ^ ((2 * d₁ * j + m₂ * (2 * j) : ℕ) : ℤ) =
      (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(m₂ : ℤ)) *
        (Nat.card 𝓀[K] : ℝ≥0∞) ^ ((2 * d₁ * j + m₂ * (2 * j + 1) : ℕ) : ℤ) := by
    rw [← ENNReal.zpow_add hq0 hqt]
    congr 1
    push_cast
    ring
  rw [hsplit, ENNReal.sub_mul (fun _ _ ↦ ENNReal.zpow_ne_top hq0 hqt _), one_mul]

/-- Exact product Haar volume of even two-step shells `twoStepShell K d₁ m₂ (2 * j + 2)`. -/
theorem volume_twoStepShell_even [MeasurableSpace K] [BorelSpace K] (d₁ m₂ j : ℕ) :
    twoStepHaar K d₁ m₂ (twoStepShell K d₁ m₂ (2 * j + 2)) =
      (1 - (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-((2 * d₁ + m₂ : ℕ) : ℤ))) *
        (Nat.card 𝓀[K] : ℝ≥0∞) ^ (2 * d₁ * (j + 1) + m₂ * (2 * j + 2)) := by
  have hq0 : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hqt : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hfin : twoStepHaar K d₁ m₂ (twoStepBall K d₁ m₂ (2 * j + 1)) ≠ ∞ := by
    rw [volume_twoStepBall]
    exact ENNReal.pow_ne_top hqt
  change twoStepHaar K d₁ m₂ (twoStepBall K d₁ m₂ (2 * j + 2) \ twoStepBall K d₁ m₂ (2 * j + 1)) = _
  rw [measure_sdiff (twoStepBall_mono K d₁ m₂ (Nat.le_succ (2 * j + 1)))
      (measurableSet_twoStepBall K d₁ m₂ (2 * j + 1)).nullMeasurableSet hfin,
    volume_twoStepBall, volume_twoStepBall,
    show (2 * j + 2) / 2 = j + 1 by omega, show (2 * j + 1) / 2 = j by omega,
    ← zpow_natCast, ← zpow_natCast]
  have hsplit : (Nat.card 𝓀[K] : ℝ≥0∞) ^ ((2 * d₁ * j + m₂ * (2 * j + 1) : ℕ) : ℤ) =
      (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-((2 * d₁ + m₂ : ℕ) : ℤ)) *
        (Nat.card 𝓀[K] : ℝ≥0∞) ^ ((2 * d₁ * (j + 1) + m₂ * (2 * j + 2) : ℕ) : ℤ) := by
    rw [← ENNReal.zpow_add hq0 hqt]
    congr 1
    push_cast
    ring
  rw [hsplit, ENNReal.sub_mul (fun _ _ ↦ ENNReal.zpow_ne_top hq0 hqt _), one_mul]

/-- Pointwise identity `twoStepHeight K d₁ m₂ p = q ^ twoStepShellIndex K d₁ m₂ p`. -/
theorem twoStepHeight_eq_pow_shellIndex (d₁ m₂ : ℕ) (p : (Fin (2 * d₁) → K) × (Fin m₂ → K)) :
    twoStepHeight K d₁ m₂ p = (Nat.card 𝓀[K] : ℝ) ^ twoStepShellIndex K d₁ m₂ p := by
  classical
  have hq1 : (1 : ℚ≥0) < Nat.card 𝓀[K] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hq0 : (Nat.card 𝓀[K] : ℚ≥0) ≠ 0 := (zero_lt_one.trans hq1).ne'
  let qQ : ℚ≥0 := Nat.card 𝓀[K]
  let s₁ : ℚ≥0 := Finset.univ.sup fun i : Fin (2 * d₁) ↦ normalizedAbsoluteValue K (p.1 i) ^ 2
  let s₂ : ℚ≥0 := Finset.univ.sup fun j : Fin m₂ ↦ normalizedAbsoluteValue K (p.2 j)
  let hQ : ℚ≥0 := max 1 (max s₁ s₂)
  suffices h_eq : hQ = qQ ^ twoStepShellIndex K d₁ m₂ p by
    rw [twoStepHeight, show max (1 : ℚ≥0) (max _ _) = hQ from rfl, h_eq]
    push_cast [qQ]
    rfl
  have hmem_iff : ∀ k : ℕ, hQ ≤ qQ ^ k ↔ p ∈ twoStepBall K d₁ m₂ k := fun k ↦ by
    simp only [hQ, s₁, s₂, twoStepBall, Set.mem_ofPred_eq, max_le_iff, one_le_pow₀ hq1.le,
      true_and, Finset.sup_le_iff, Finset.mem_univ, forall_true_left, qQ]
  have hidx_eq : twoStepShellIndex K d₁ m₂ p = Nat.find (exists_mem_twoStepBall K d₁ m₂ p) := by
    unfold twoStepShellIndex
    congr
  rcases hk : twoStepShellIndex K d₁ m₂ p with _ | k
  · have hp0 := (Nat.find_eq_zero (exists_mem_twoStepBall K d₁ m₂ p)).mp (hidx_eq.symm.trans hk)
    exact le_antisymm (((hmem_iff 0).mpr hp0).trans_eq (pow_zero qQ).symm)
      ((pow_zero qQ).symm.le.trans (le_max_left 1 (max s₁ s₂)))
  · have hfind := (Nat.find_eq_iff (exists_mem_twoStepBall K d₁ m₂ p)).mp (hidx_eq.symm.trans hk)
    have hle_succ : hQ ≤ qQ ^ (k + 1) := (hmem_iff (k + 1)).mpr hfind.1
    have hnle_k : qQ ^ k < hQ := not_le.mp fun hle ↦
      hfind.2 k (Nat.lt_succ_self k) ((hmem_iff k).mp hle)
    have hmax_gt : qQ ^ k < max s₁ s₂ := by
      by_contra! hle
      exact hnle_k.not_ge (max_le (one_le_pow₀ hq1.le) hle)
    rcases lt_max_iff.mp hmax_gt with hs₁ | hs₂
    · obtain ⟨i₀, _, hi₀⟩ := Finset.lt_sup_iff.mp hs₁
      have hx_ne : p.1 i₀ ≠ 0 := by
        intro hx0
        rw [hx0] at hi₀
        simp at hi₀
      let u : Kˣ := Units.mk0 (p.1 i₀) hx_ne
      have habs : normalizedAbsoluteValue K (p.1 i₀) ^ 2 =
          qQ ^ (-2 * (normalizedValuation K u).toAdd) := by
        have hc := normalizedAbsoluteValue_coe (K := K) u
        rw [Units.val_mk0] at hc
        rw [hc, sq, ← zpow_add₀ hq0]
        dsimp only [qQ]
        congr 1
        ring
      have hi_s₁ : normalizedAbsoluteValue K (p.1 i₀) ^ 2 ≤ s₁ :=
        Finset.le_sup (f := fun i : Fin (2 * d₁) ↦ normalizedAbsoluteValue K (p.1 i) ^ 2)
          (Finset.mem_univ i₀)
      have hi_hQ : normalizedAbsoluteValue K (p.1 i₀) ^ 2 ≤ hQ :=
        hi_s₁.trans ((le_max_left s₁ s₂).trans (le_max_right 1 (max s₁ s₂)))
      have hval_eq := zpow_eq_succ_of_gt_le hq1 (habs ▸ hi₀) (habs ▸ (hi_hQ.trans hle_succ))
      exact le_antisymm hle_succ ((habs.trans hval_eq).symm.le.trans hi_hQ)
    · obtain ⟨j₀, _, hj₀⟩ := Finset.lt_sup_iff.mp hs₂
      have hy_ne : p.2 j₀ ≠ 0 := by
        intro hy0
        rw [hy0] at hj₀
        simp at hj₀
      let u : Kˣ := Units.mk0 (p.2 j₀) hy_ne
      have habs : normalizedAbsoluteValue K (p.2 j₀) =
          qQ ^ (-(normalizedValuation K u).toAdd) := by
        simpa [qQ, u] using normalizedAbsoluteValue_coe (K := K) u
      have hj_s₂ : normalizedAbsoluteValue K (p.2 j₀) ≤ s₂ :=
        Finset.le_sup (f := fun j : Fin m₂ ↦ normalizedAbsoluteValue K (p.2 j))
          (Finset.mem_univ j₀)
      have hj_hQ : normalizedAbsoluteValue K (p.2 j₀) ≤ hQ :=
        hj_s₂.trans ((le_max_right s₁ s₂).trans (le_max_right 1 (max s₁ s₂)))
      have hval_eq := zpow_eq_succ_of_gt_le hq1 (habs ▸ hj₀) (habs ▸ (hj_hQ.trans hle_succ))
      exact le_antisymm hle_succ ((habs.trans hval_eq).symm.le.trans hj_hQ)

private lemma twoStepHaar_real_odd [MeasurableSpace K] [BorelSpace K] (d₁ m₂ j : ℕ) :
    (twoStepHaar K d₁ m₂).real (twoStepShell K d₁ m₂ (2 * j + 1)) =
      (1 - ((Nat.card 𝓀[K] : ℝ) ^ m₂)⁻¹) *
        (Nat.card 𝓀[K] : ℝ) ^ (2 * d₁ * j + m₂ * (2 * j + 1)) := by
  have hinv_le : ((Nat.card 𝓀[K] : ℝ≥0∞) ^ m₂)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (one_le_pow₀ (by exact_mod_cast Nat.card_pos))
  rw [Measure.real, volume_twoStepShell_odd, ENNReal.zpow_neg, zpow_natCast, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le hinv_le ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast]

private lemma twoStepHaar_real_even [MeasurableSpace K] [BorelSpace K] (d₁ m₂ j : ℕ) :
    (twoStepHaar K d₁ m₂).real (twoStepShell K d₁ m₂ (2 * j + 2)) =
      (1 - ((Nat.card 𝓀[K] : ℝ) ^ (2 * d₁ + m₂))⁻¹) *
        (Nat.card 𝓀[K] : ℝ) ^ (2 * d₁ * (j + 1) + m₂ * (2 * j + 2)) := by
  have hinv_le : ((Nat.card 𝓀[K] : ℝ≥0∞) ^ (2 * d₁ + m₂))⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (one_le_pow₀ (by exact_mod_cast Nat.card_pos))
  rw [Measure.real, volume_twoStepShell_even, ENNReal.zpow_neg, zpow_natCast, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le hinv_le ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast]

private lemma odd_shell_cancel {F : Type*} [Field F] {q : F} (hq : q ≠ 0) (d₁ m₂ j : ℕ) (w : F) :
    (1 - (q ^ m₂)⁻¹) * q ^ (2 * d₁ * j + m₂ * (2 * j + 1)) *
        ((q ^ (d₁ + m₂))⁻¹ * w) ^ (2 * j + 1) =
      (1 - (q ^ m₂)⁻¹) * (q ^ d₁)⁻¹ * w * (w ^ 2) ^ j := by
  have hpow_c : ((q ^ (d₁ + m₂))⁻¹) ^ (2 * j + 1) =
      (q ^ d₁)⁻¹ * (q ^ (2 * d₁ * j + m₂ * (2 * j + 1)))⁻¹ := by
    rw [inv_pow, ← pow_mul,
      show (d₁ + m₂) * (2 * j + 1) = d₁ + (2 * d₁ * j + m₂ * (2 * j + 1)) by ring,
      pow_add, mul_inv]
  have hq_ne : q ^ (2 * d₁ * j + m₂ * (2 * j + 1)) ≠ 0 := pow_ne_zero _ hq
  rw [mul_pow, hpow_c, show w ^ (2 * j + 1) = w * (w ^ 2) ^ j by
    rw [← pow_mul, pow_add, pow_one, mul_comm]]
  calc
    (1 - (q ^ m₂)⁻¹) * q ^ (2 * d₁ * j + m₂ * (2 * j + 1)) *
        ((q ^ d₁)⁻¹ * (q ^ (2 * d₁ * j + m₂ * (2 * j + 1)))⁻¹ * (w * (w ^ 2) ^ j)) =
        (1 - (q ^ m₂)⁻¹) * (q ^ d₁)⁻¹ *
          (q ^ (2 * d₁ * j + m₂ * (2 * j + 1)) * (q ^ (2 * d₁ * j + m₂ * (2 * j + 1)))⁻¹) *
          (w * (w ^ 2) ^ j) := by ring
    _ = (1 - (q ^ m₂)⁻¹) * (q ^ d₁)⁻¹ * w * (w ^ 2) ^ j := by
      rw [mul_inv_cancel₀ hq_ne, mul_one]
      ring

private lemma even_shell_cancel {F : Type*} [Field F] {q : F} (hq : q ≠ 0) (d₁ m₂ j : ℕ) (w : F) :
    (1 - (q ^ (2 * d₁ + m₂))⁻¹) * q ^ (2 * d₁ * (j + 1) + m₂ * (2 * j + 2)) *
        ((q ^ (d₁ + m₂))⁻¹ * w) ^ (2 * j + 2) =
      (1 - (q ^ (2 * d₁ + m₂))⁻¹) * w ^ 2 * (w ^ 2) ^ j := by
  have hpow_c : ((q ^ (d₁ + m₂))⁻¹) ^ (2 * j + 2) =
      (q ^ (2 * d₁ * (j + 1) + m₂ * (2 * j + 2)))⁻¹ := by
    rw [inv_pow, ← pow_mul,
      show (d₁ + m₂) * (2 * j + 2) = 2 * d₁ * (j + 1) + m₂ * (2 * j + 2) by ring]
  have hq_ne : q ^ (2 * d₁ * (j + 1) + m₂ * (2 * j + 2)) ≠ 0 := pow_ne_zero _ hq
  rw [mul_pow, hpow_c, show w ^ (2 * j + 2) = w ^ 2 * (w ^ 2) ^ j by
    rw [← pow_mul, pow_add, mul_comm]]
  calc
    (1 - (q ^ (2 * d₁ + m₂))⁻¹) * q ^ (2 * d₁ * (j + 1) + m₂ * (2 * j + 2)) *
        ((q ^ (2 * d₁ * (j + 1) + m₂ * (2 * j + 2)))⁻¹ * (w ^ 2 * (w ^ 2) ^ j)) =
        (1 - (q ^ (2 * d₁ + m₂))⁻¹) *
          (q ^ (2 * d₁ * (j + 1) + m₂ * (2 * j + 2)) *
            (q ^ (2 * d₁ * (j + 1) + m₂ * (2 * j + 2)))⁻¹) *
          (w ^ 2 * (w ^ 2) ^ j) := by ring
    _ = (1 - (q ^ (2 * d₁ + m₂))⁻¹) * w ^ 2 * (w ^ 2) ^ j := by
      rw [mul_inv_cancel₀ hq_ne, mul_one]
      ring

private lemma measure_twoStepShell_ne_top [MeasurableSpace K] [BorelSpace K] (d₁ m₂ : ℕ) :
    ∀ k : ℕ,
      twoStepHaar K d₁ m₂
        {p : (Fin (2 * d₁) → K) × (Fin m₂ → K) | twoStepShellIndex K d₁ m₂ p = k} ≠ ∞
  | 0 => by
    rw [setOf_twoStepShellIndex_eq, twoStepShell, volume_twoStepBall]
    exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  | k + 1 => by
    rw [setOf_twoStepShellIndex_eq]
    refine ne_top_of_le_ne_top ?_ (measure_mono sdiff_subset)
    rw [volume_twoStepBall]
    exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)

private lemma summable_twoStepShell_norm [MeasurableSpace K] [BorelSpace K] (d₁ m₂ : ℕ) {Z : ℂ}
    (hZ : ‖Z‖ < 1) :
    Summable fun k : ℕ ↦
      (twoStepHaar K d₁ m₂).real
        {p : (Fin (2 * d₁) → K) × (Fin m₂ → K) | twoStepShellIndex K d₁ m₂ p = k} *
        ‖(Nat.card 𝓀[K] : ℂ) ^ (-((d₁ + m₂ : ℕ) : ℤ)) * Z‖ ^ k := by
  have hq_r : (Nat.card 𝓀[K] : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hZ2_r : ‖Z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg Z) hZ (by norm_num)
  let c : ℂ := (Nat.card 𝓀[K] : ℂ) ^ (-((d₁ + m₂ : ℕ) : ℤ)) * Z
  have hc_eq : c = (((Nat.card 𝓀[K] : ℂ) ^ (d₁ + m₂))⁻¹) * Z := by
    simp only [c, zpow_neg, zpow_natCast]
  have hc_norm : ‖c‖ = ((Nat.card 𝓀[K] : ℝ) ^ (d₁ + m₂))⁻¹ * ‖Z‖ := by
    rw [hc_eq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  refine Summable.comp_nat_add (k := 1) ?_
  simp_rw [setOf_twoStepShellIndex_eq]
  refine Summable.even_add_odd ?_ ?_
  · have h_odd : (fun j : ℕ ↦
        (twoStepHaar K d₁ m₂).real (twoStepShell K d₁ m₂ (2 * j + 1)) * ‖c‖ ^ (2 * j + 1)) =
        fun j : ℕ ↦ (1 - ((Nat.card 𝓀[K] : ℝ) ^ m₂)⁻¹) * ((Nat.card 𝓀[K] : ℝ) ^ d₁)⁻¹ *
          ‖Z‖ * (‖Z‖ ^ 2) ^ j := funext fun j ↦ by
      rw [twoStepHaar_real_odd K d₁ m₂ j, hc_norm]
      exact odd_shell_cancel hq_r d₁ m₂ j ‖Z‖
    rw [h_odd]
    exact (summable_geometric_of_lt_one (sq_nonneg _) hZ2_r).mul_left _
  · have h_even : (fun j : ℕ ↦
        (twoStepHaar K d₁ m₂).real (twoStepShell K d₁ m₂ (2 * j + 1 + 1)) *
          ‖c‖ ^ (2 * j + 1 + 1)) =
        fun j : ℕ ↦ (1 - ((Nat.card 𝓀[K] : ℝ) ^ (2 * d₁ + m₂))⁻¹) *
          ‖Z‖ ^ 2 * (‖Z‖ ^ 2) ^ j := funext fun j ↦ by
      change (twoStepHaar K d₁ m₂).real (twoStepShell K d₁ m₂ (2 * j + 2)) * ‖c‖ ^ (2 * j + 2) = _
      rw [twoStepHaar_real_even K d₁ m₂ j, hc_norm]
      exact even_shell_cancel hq_r d₁ m₂ j ‖Z‖
    rw [h_even]
    exact (summable_geometric_of_lt_one (sq_nonneg _) hZ2_r).mul_left _

/-- Integrability of the two-step `BC₁` shell weight on `K^(2d₁) × K^m₂` for `‖Z‖ < 1`. -/
theorem integrable_twoStepShellWeight [MeasurableSpace K] [BorelSpace K] (d₁ m₂ : ℕ) {Z : ℂ}
    (hZ : ‖Z‖ < 1) :
    Integrable
      (fun p ↦ ((Nat.card 𝓀[K] : ℂ) ^ (-((d₁ + m₂ : ℕ) : ℤ)) * Z) ^
        twoStepShellIndex K d₁ m₂ p)
      (twoStepHaar K d₁ m₂) :=
  (integrable_and_integral_of_shell_partition (twoStepHaar K d₁ m₂)
    (twoStepShellIndex K d₁ m₂)
    (fun k ↦ setOf_twoStepShellIndex_eq K d₁ m₂ k ▸ measurableSet_twoStepShell K d₁ m₂ k)
    (measure_twoStepShell_ne_top K d₁ m₂) _ (summable_twoStepShell_norm K d₁ m₂ hZ)).1

/-- **Unsigned two-step `BC₁` Gindikin-Karpelevich integral:** for `‖Z‖ < 1`, the two-step shell
integral on `K^(2d₁) × K^m₂` evaluates to `bc1Factor q d₁ m₂ (-Z)`. -/
theorem integral_twoStepGindikinKarpelevich_unsigned [MeasurableSpace K] [BorelSpace K]
    (d₁ m₂ : ℕ) {Z : ℂ} (hZ : ‖Z‖ < 1) :
    (∫ p, ((Nat.card 𝓀[K] : ℂ) ^ (-((d₁ + m₂ : ℕ) : ℤ)) * Z) ^
        twoStepShellIndex K d₁ m₂ p ∂(twoStepHaar K d₁ m₂)) =
      bc1Factor (Nat.card 𝓀[K] : ℂ) d₁ m₂ (-Z) := by
  have hq_c : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hZ2 : ‖Z ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Z) hZ (by norm_num)
  have h1Z2 : 1 - Z ^ 2 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ lt_irrefl (1 : ℝ) (by simp [← h] at hZ2)
  let c : ℂ := (Nat.card 𝓀[K] : ℂ) ^ (-((d₁ + m₂ : ℕ) : ℤ)) * Z
  rw [(integrable_and_integral_of_shell_partition (twoStepHaar K d₁ m₂)
    (twoStepShellIndex K d₁ m₂)
    (fun k ↦ setOf_twoStepShellIndex_eq K d₁ m₂ k ▸ measurableSet_twoStepShell K d₁ m₂ k)
    (measure_twoStepShell_ne_top K d₁ m₂) c (summable_twoStepShell_norm K d₁ m₂ hZ)).2]
  let f : ℕ → ℂ := fun k ↦
    ((twoStepHaar K d₁ m₂).real
      {p : (Fin (2 * d₁) → K) × (Fin m₂ → K) | twoStepShellIndex K d₁ m₂ p = k} : ℂ) * c ^ k
  have hf0 : f 0 = 1 := by
    simp [f, setOf_twoStepShellIndex_eq, twoStepShell, Measure.real]
  have hf_odd : ∀ j : ℕ, f (2 * j + 1) =
      (1 - ((Nat.card 𝓀[K] : ℂ) ^ m₂)⁻¹) * ((Nat.card 𝓀[K] : ℂ) ^ d₁)⁻¹ * Z * (Z ^ 2) ^ j :=
    fun j ↦ by
      simp only [f, setOf_twoStepShellIndex_eq, twoStepHaar_real_odd K d₁ m₂ j]
      push_cast
      simp only [c, zpow_neg, zpow_natCast]
      exact odd_shell_cancel hq_c d₁ m₂ j Z
  have hf_even : ∀ j : ℕ, f (2 * j + 2) =
      (1 - ((Nat.card 𝓀[K] : ℂ) ^ (2 * d₁ + m₂))⁻¹) * Z ^ 2 * (Z ^ 2) ^ j :=
    fun j ↦ by
      simp only [f, setOf_twoStepShellIndex_eq, twoStepHaar_real_even K d₁ m₂ j]
      push_cast
      simp only [c, zpow_neg, zpow_natCast]
      exact even_shell_cancel hq_c d₁ m₂ j Z
  have hhas_tail : HasSum (fun n : ℕ ↦ f (n + 1))
      ((1 - ((Nat.card 𝓀[K] : ℂ) ^ m₂)⁻¹) * ((Nat.card 𝓀[K] : ℂ) ^ d₁)⁻¹ * Z * (1 - Z ^ 2)⁻¹ +
        (1 - ((Nat.card 𝓀[K] : ℂ) ^ (2 * d₁ + m₂))⁻¹) * Z ^ 2 * (1 - Z ^ 2)⁻¹) :=
    HasSum.even_add_odd (f := fun n ↦ f (n + 1))
      (by simp_rw [hf_odd]
          exact (hasSum_geometric_of_norm_lt_one hZ2).mul_left _)
      (by simp_rw [hf_even]
          exact (hasSum_geometric_of_norm_lt_one hZ2).mul_left _)
  have hhas_full := HasSum.zero_add hhas_tail
  rw [hf0] at hhas_full
  change (∑' k : ℕ, f k) = _
  rw [hhas_full.tsum_eq, bc1Factor_def]
  simp only [zpow_neg, zpow_natCast, neg_sq]
  rw [show 2 * d₁ + m₂ = d₁ + (d₁ + m₂) by ring, pow_add, mul_inv, pow_add, mul_inv]
  field_simp [h1Z2]
  ring

/-- **Lai-Casselman signed `BC₁` Gindikin-Karpelevich integral** (Lai 1980, Proposition 3.5, and
Casselman 1980, Theorem 3.1): for `‖z‖ < 1`,
`∫ p, (-q ^ (-(d₁ + m₂)) * z) ^ twoStepShellIndex K d₁ m₂ p ∂μ = bc1Factor q d₁ m₂ z`. -/
theorem integral_twoStepGindikinKarpelevich_lai [MeasurableSpace K] [BorelSpace K]
    (d₁ m₂ : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∫ p, (-(Nat.card 𝓀[K] : ℂ) ^ (-((d₁ + m₂ : ℕ) : ℤ)) * z) ^
        twoStepShellIndex K d₁ m₂ p ∂(twoStepHaar K d₁ m₂)) =
      bc1Factor (Nat.card 𝓀[K] : ℂ) d₁ m₂ z := by
  have hnz : ‖-z‖ < 1 := by simpa using hz
  have hrew : ∀ p,
      (-(Nat.card 𝓀[K] : ℂ) ^ (-((d₁ + m₂ : ℕ) : ℤ)) * z) ^ twoStepShellIndex K d₁ m₂ p =
        ((Nat.card 𝓀[K] : ℂ) ^ (-((d₁ + m₂ : ℕ) : ℤ)) * (-z)) ^ twoStepShellIndex K d₁ m₂ p :=
    fun _ ↦ by
      congr 1
      ring
  simp_rw [hrew]
  rw [integral_twoStepGindikinKarpelevich_unsigned K d₁ m₂ hnz, neg_neg]

/-- Complex-power form of the two-step `BC₁` integral for `0 < s.re`. -/
theorem integral_twoStepHeight_cpow [MeasurableSpace K] [BorelSpace K] (d₁ m₂ : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    (∫ p, (twoStepHeight K d₁ m₂ p : ℂ) ^ (-(s + ((d₁ + m₂ : ℕ) : ℂ))) ∂(twoStepHaar K d₁ m₂)) =
      (1 + (Nat.card 𝓀[K] : ℂ) ^ (-(s + (d₁ : ℂ)))) *
        (1 - (Nat.card 𝓀[K] : ℂ) ^ (-(s + ((d₁ + m₂ : ℕ) : ℂ)))) /
        (1 - (Nat.card 𝓀[K] : ℂ) ^ (-(2 * s))) := by
  have hq_c : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hZ : ‖(Nat.card 𝓀[K] : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos Nat.card_pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])) (neg_lt_zero.mpr hs)
  have hshift : ∀ a : ℕ,
      (Nat.card 𝓀[K] : ℂ) ^ (-(a : ℤ)) * (Nat.card 𝓀[K] : ℂ) ^ (-s) =
        (Nat.card 𝓀[K] : ℂ) ^ (-(s + (a : ℂ))) := fun a ↦ by
    rw [show -(s + (a : ℂ)) = -(a : ℂ) + -s by ring, Complex.cpow_add _ _ hq_c,
      ← Complex.cpow_intCast (Nat.card 𝓀[K] : ℂ) (-(a : ℤ)), Int.cast_neg, Int.cast_natCast]
  have hpt : ∀ p,
      (twoStepHeight K d₁ m₂ p : ℂ) ^ (-(s + ((d₁ + m₂ : ℕ) : ℂ))) =
        ((Nat.card 𝓀[K] : ℂ) ^ (-((d₁ + m₂ : ℕ) : ℤ)) * (Nat.card 𝓀[K] : ℂ) ^ (-s)) ^
          twoStepShellIndex K d₁ m₂ p := fun p ↦ by
    rw [twoStepHeight_eq_pow_shellIndex K d₁ m₂ p, Complex.ofReal_pow, Complex.ofReal_natCast,
      ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, hshift (d₁ + m₂)]
  simp_rw [hpt]
  rw [integral_twoStepGindikinKarpelevich_unsigned K d₁ m₂ hZ, bc1Factor_def,
    mul_neg, mul_neg, hshift d₁, hshift (d₁ + m₂), neg_sq,
    show ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ 2 = (Nat.card 𝓀[K] : ℂ) ^ (-(2 * s)) by
      rw [show -(2 * s) = -s + -s by ring, Complex.cpow_add _ _ hq_c, sq],
    sub_neg_eq_add, ← sub_eq_add_neg]

end TwoStepBC1

/-! ### Section 3: Shahidi `SU(2, 1)` Integral Factorization, Sharpness, and `ℚ_[p]` Witnesses -/

section ShahidiAndPadic

/-- **Full Measure-Theoretic Langlands-Shahidi Local Intertwining Formula for `SU(2, 1)`:**
over any nonarchimedean local field `K`, the two-step Haar integral on `K^2 × K^1` equals the
Frobenius-twisted `m = 2` Shahidi Euler-factor product. -/
theorem integral_su21_eq_shahidi_euler_product
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K] {γ s : ℂ}
    (hZ : ‖γ ^ 2 * (Nat.card 𝓀[K] : ℂ) ^ (-(2 * s))‖ < 1) :
    (∫ p, ((Nat.card 𝓀[K] : ℂ) ^ (-((1 + 1 : ℕ) : ℤ)) *
        (γ ^ 2 * (Nat.card 𝓀[K] : ℂ) ^ (-(2 * s)))) ^
        twoStepShellIndex K 1 1 p ∂(twoStepHaar K 1 1)) =
      (shahidiEulerR1 (Nat.card 𝓀[K] : ℂ) γ s /
          shahidiEulerR1 (Nat.card 𝓀[K] : ℂ) γ (s + 1)) *
        (shahidiEulerR2 (Nat.card 𝓀[K] : ℂ) γ (2 * s) /
          shahidiEulerR2 (Nat.card 𝓀[K] : ℂ) γ (2 * s + 1)) := by
  have hq0 : (0 : ℝ) < Nat.card 𝓀[K] := Nat.cast_pos.mpr Nat.card_pos
  rw [integral_twoStepGindikinKarpelevich_unsigned K 1 1 hZ]
  have hsh := shahidi_su21_euler_ratio_eq_bc1 hq0 γ s
  rw [Complex.ofReal_natCast] at hsh
  exact hsh.symm

/-- **Measure-theoretic sharpness on `K`:** omitting `r₂` breaks the `SU(2, 1)` two-step Haar
integral identity over every nonarchimedean local field `K` whenever `Z ≠ 0` and `‖Z‖ < 1`. -/
theorem integral_su21_ne_r1_only
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K] {Z : ℂ} (hZ0 : Z ≠ 0) (hZ1 : ‖Z‖ < 1) :
    (∫ p, ((Nat.card 𝓀[K] : ℂ) ^ (-((1 + 1 : ℕ) : ℤ)) * Z) ^
        twoStepShellIndex K 1 1 p ∂(twoStepHaar K 1 1)) ≠
      (1 - (Nat.card 𝓀[K] : ℂ) ^ (-2 : ℤ) * Z) / (1 - Z) := by
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  rw [integral_twoStepGindikinKarpelevich_unsigned K 1 1 hZ1]
  simpa [Complex.ofReal_natCast] using not_bc1_su21_eq_r1_only hq1 hZ0 hZ1

/-- Split rank-one Gindikin-Karpelevich integral on `ℚ_[p]^m` for `‖z‖ < 1`. -/
theorem integral_splitGindikinKarpelevich_padic (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∫ x : Fin m → ℚ_[p],
        ((p : ℂ) ^ (-(m : ℤ)) * z) ^ splitShellIndex ℚ_[p] m x ∂(piAddHaar ℚ_[p] m)) =
      (1 - (p : ℂ) ^ (-(m : ℤ)) * z) / (1 - z) := by
  have hcard : (Nat.card 𝓀[ℚ_[p]] : ℂ) = (p : ℂ) := by
    exact_mod_cast _root_.Padic.natCard_residueField p
  simpa [hcard] using integral_splitGindikinKarpelevich ℚ_[p] m hz

/-- Quasi-split `SU(2, 1)` Lai-Casselman `BC₁` Haar integral on `ℚ_[p]^2 × ℚ_[p]^1` for
`‖z‖ < 1`. -/
theorem integral_su21_padic (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] {z : ℂ} (hz : ‖z‖ < 1) :
    (∫ x, (-(p : ℂ) ^ (-2 : ℤ) * z) ^
        twoStepShellIndex ℚ_[p] 1 1 x ∂(twoStepHaar ℚ_[p] 1 1)) =
      (1 - (p : ℂ) ^ (-1 : ℤ) * z) * (1 + (p : ℂ) ^ (-2 : ℤ) * z) / (1 - z ^ 2) := by
  have hcard : (Nat.card 𝓀[ℚ_[p]] : ℂ) = (p : ℂ) := by
    exact_mod_cast _root_.Padic.natCard_residueField p
  have hlai := integral_twoStepGindikinKarpelevich_lai ℚ_[p] 1 1 hz
  rw [bc1Factor_def, show (-((1 + 1 : ℕ) : ℤ)) = (-2 : ℤ) from rfl] at hlai
  simpa [hcard] using hlai

/-- Unconditional joint non-vacuity and numerical evaluation witness on `ℚ_[2]` and `ℂ`:
verifies non-commutativity of `unitaryHeisenbergSubgroup` over `ℂ`, exact `9 / 8` evaluation of
the `SU(2, 1)` two-step Haar integral on `ℚ_[2]^2 × ℚ_[2]^1` at `Z = 1 / 4`, exact `5 / 4`
evaluation of the quadratic restriction-of-scalars integral on `ℚ_[2]^2`, and strict `9 / 8 ≠ 5 / 4`
discrepancy when omitting `r₂`. -/
theorem exists_padic_unitaryRankOne_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    (∃ g₁ g₂ : unitaryHeisenbergSubgroup (starRingEnd ℂ) star_involutive, g₁ * g₂ ≠ g₂ * g₁) ∧
      (∫ x, ((2 : ℂ) ^ (-2 : ℤ) * (4⁻¹ : ℂ)) ^
          twoStepShellIndex ℚ_[2] 1 1 x ∂(twoStepHaar ℚ_[2] 1 1)) = (9 / 8 : ℂ) ∧
      (∫ x : Fin 2 → ℚ_[2],
          ((2 : ℂ) ^ (-2 : ℤ) * (4⁻¹ : ℂ)) ^ splitShellIndex ℚ_[2] 2 x ∂(piAddHaar ℚ_[2] 2)) =
        (5 / 4 : ℂ) ∧
      (∫ x, ((2 : ℂ) ^ (-2 : ℤ) * (4⁻¹ : ℂ)) ^
          twoStepShellIndex ℚ_[2] 1 1 x ∂(twoStepHaar ℚ_[2] 1 1)) ≠ (5 / 4 : ℂ) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
  have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  have hz : ‖(-4⁻¹ : ℂ)‖ < 1 := by norm_num
  have hw : ‖(4⁻¹ : ℂ)‖ < 1 := by norm_num
  have hsu0 := integral_su21_padic 2 (z := -4⁻¹) hz
  push_cast at hsu0
  have hrew : (-(2 : ℂ) ^ (-2 : ℤ) * (-4⁻¹ : ℂ)) = (2 : ℂ) ^ (-2 : ℤ) * (4⁻¹ : ℂ) := by ring
  have hrhs1 : (1 - (2 : ℂ) ^ (-1 : ℤ) * (-4⁻¹ : ℂ)) *
      (1 + (2 : ℂ) ^ (-2 : ℤ) * (-4⁻¹ : ℂ)) / (1 - (-4⁻¹ : ℂ) ^ 2) = (9 / 8 : ℂ) := by
    norm_num
  simp_rw [hrew] at hsu0
  rw [hrhs1] at hsu0
  have hres0 := integral_splitGindikinKarpelevich_padic 2 2 (z := 4⁻¹) hw
  push_cast at hres0
  have hrhs2 : (1 - (2 : ℂ) ^ (-2 : ℤ) * (4⁻¹ : ℂ)) / (1 - (4⁻¹ : ℂ)) = (5 / 4 : ℂ) := by
    norm_num
  rw [hrhs2] at hres0
  refine ⟨not_comm_unitaryHeisenbergSubgroup_complex, hsu0, hres0, ?_⟩
  rw [hsu0]
  norm_num

end ShahidiAndPadic

end AutomorphicForm.GindikinKarpelevich.UnitaryRankOne

end
