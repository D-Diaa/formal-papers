module

public import Mathlib.NumberTheory.Padics.Measure.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.NumberTheory.Padics.InverseLimit

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.ContinuousMap.LocallyConstant
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.NumberTheory.Padics.QuotientTower
import TauCeti.Topology.ContinuousMap.LocallyConstant

/-!
# Profinite Inverse Limits, $p$-adic Distributions, and Bounded Measures on $\mathbb{Z}_p$

Profinite $d$-adic inverse limits (`PaperLib.PadicInt.profInverseLimit`), locally constant
test-function distributions on $\mathbb{Z}_p$ (`PaperLib.PadicInt.Distribution`,
`PaperLib.PadicInt.ballCharFn`), Riemann-sum distribution integrals
(`PaperLib.PadicInt.HasDistributionIntegral`, `PaperLib.PadicInt.DistributionIntegrable`,
`PaperLib.PadicInt.distributionIntegral`), boundedness and continuous extension to `AbstractMeasure`
(`PaperLib.PadicInt.IsBoundedDistribution`), and concrete `[Nontrivial]` witnesses on
$\mathbb{Q}_3$.

## Main declarations

* `PaperLib.PadicInt.profInverseLimit`, `.proj`, `.cosetSet`,
  `PaperLib.PadicInt.profInverseLimitOneHomeomorph`.
* `PaperLib.PadicInt.Distribution`, `PaperLib.PadicInt.ballCharFn`,
  `PaperLib.LocallyConstant.exists_level_eq_sum_ballCharFn`, `PaperLib.PadicInt.cosetMass`,
  `PaperLib.PadicInt.natCosetMass`, `PaperLib.PadicInt.Distribution.ofCosetFamily`, `.ext_coset`,
  `.ext_natCoset`, `.restrictBall`, `.dirac`.
* `PaperLib.PadicInt.distributionSum`, `PaperLib.PadicInt.HasDistributionIntegral`,
  `PaperLib.PadicInt.DistributionIntegrable`, `PaperLib.PadicInt.distributionIntegral`.
* `PaperLib.PadicInt.IsBoundedDistribution`, `.norm_apply_le`, `.toContinuousLinearMap`,
  `.toAbstractMeasure`, `.hasDistributionIntegral_continuous`.
* `PaperLib.PadicInt.isBoundedDistribution_dirac`, `PaperLib.PadicInt.toAbstractMeasure_dirac`,
  `PaperLib.PadicInt.haarDistribution`,
  `PaperLib.PadicInt.not_isBoundedDistribution_haarDistribution`,
  `PaperLib.PadicInt.isBoundedDistribution_dirac_three`,
  `PaperLib.PadicInt.not_isBoundedDistribution_haarDistribution_three`.
-/

public section

open Filter Topology PadicInt
open scoped AbstractMeasure

namespace PaperLib.PadicInt

/-! ### 1. General $d$-adic inverse limit -/

section ProfInverseLimit

/-- The general $d$-adic inverse limit of the rings `ZMod (d * p ^ N)`: compatible residue
families under `ZMod.cast`, carrying the subspace topology from the product. -/
def profInverseLimit (p d : ℕ) : Subring (∀ N : ℕ, ZMod (d * p ^ N)) where
  carrier := {x | ∀ ⦃m n : ℕ⦄ (_ : m ≤ n), (ZMod.cast (x n) : ZMod (d * p ^ m)) = x m}
  zero_mem' _ _ _ := by simp
  one_mem' _ _ h := ZMod.cast_one (mul_dvd_mul_left d (pow_dvd_pow p h))
  add_mem' {x y} hx hy m n h := by
    simp only [Pi.add_apply, ZMod.cast_add (mul_dvd_mul_left d (pow_dvd_pow p h)), hx h, hy h]
  mul_mem' {x y} hx hy m n h := by
    simp only [Pi.mul_apply, ZMod.cast_mul (mul_dvd_mul_left d (pow_dvd_pow p h)), hx h, hy h]
  neg_mem' {x} hx m n h := by
    simp only [Pi.neg_apply, ZMod.cast_neg (mul_dvd_mul_left d (pow_dvd_pow p h)), hx h]

/-- Membership in `PaperLib.PadicInt.profInverseLimit`: finer residues reduce via `ZMod.cast`. -/
theorem mem_profInverseLimit_iff {p d : ℕ} {x : ∀ N : ℕ, ZMod (d * p ^ N)} :
    x ∈ profInverseLimit p d ↔
      ∀ ⦃m n : ℕ⦄, m ≤ n → (ZMod.cast (x n) : ZMod (d * p ^ m)) = x m := Iff.rfl

/-- The compatible families defining `profInverseLimit p d` form a closed subset of the product
of discrete rings `ZMod (d * p ^ N)`. -/
theorem isClosed_profInverseLimit (p d : ℕ) :
    IsClosed (profInverseLimit p d : Set (∀ N : ℕ, ZMod (d * p ^ N))) := by
  have hcarrier : (profInverseLimit p d : Set (∀ N : ℕ, ZMod (d * p ^ N))) =
      ⋂ m, ⋂ n, ⋂ _ : m ≤ n, {x | (ZMod.cast (x n) : ZMod (d * p ^ m)) = x m} := by
    ext x; simp only [SetLike.mem_coe, mem_profInverseLimit_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hcarrier]
  exact isClosed_iInter fun m ↦ isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply n)) (continuous_apply m)

/-- The $d$-adic inverse limit is compact whenever `d ≠ 0` and `p ≠ 0`. -/
instance compactSpace_profInverseLimit (p d : ℕ) [NeZero d] [NeZero p] :
    CompactSpace (profInverseLimit p d) := by
  have : ∀ N : ℕ, NeZero (d * p ^ N) := fun N ↦
    ⟨mul_ne_zero (NeZero.ne d) (pow_ne_zero N (NeZero.ne p))⟩
  exact isCompact_iff_compactSpace.mp (isClosed_profInverseLimit p d).isCompact

namespace profInverseLimit
variable {p : ℕ} (d : ℕ)

/-- The projection from `profInverseLimit p d` to `ZMod (d * p ^ N)`. -/
def proj (N : ℕ) : profInverseLimit p d →+* ZMod (d * p ^ N) :=
  (Pi.evalRingHom (fun k : ℕ ↦ ZMod (d * p ^ k)) N).comp (profInverseLimit p d).subtype

@[simp, grind =]
theorem proj_apply (N : ℕ) (x : profInverseLimit p d) : proj d N x = x.1 N := (rfl)

/-- Two elements of `profInverseLimit p d` are equal iff all their projections agree. -/
@[ext]
theorem ext {d : ℕ} {x y : profInverseLimit p d} (h : ∀ N, proj d N x = proj d N y) : x = y :=
  Subtype.ext (funext h)

@[simp]
theorem cast_proj {m n : ℕ} (h : m ≤ n) :
    (ZMod.castHom (mul_dvd_mul_left d (pow_dvd_pow p h)) (ZMod (d * p ^ m))).comp (proj d n) =
      proj d m := by ext x; exact x.2 h

/-- The projection `profInverseLimit.proj d N` is continuous. -/
theorem continuous_proj (N : ℕ) : Continuous (proj (p := p) d N) :=
  (continuous_apply N).comp continuous_subtype_val

/-- The coset neighbourhood `{x | proj d N x = proj d N a}` around `a` at level `N`. -/
def cosetSet (a : profInverseLimit p d) (N : ℕ) : Set (profInverseLimit p d) :=
  {x | proj d N x = proj d N a}

/-- Definitional unfolding of `PaperLib.PadicInt.profInverseLimit.cosetSet`. -/
theorem cosetSet_def (a : profInverseLimit p d) (N : ℕ) :
    cosetSet d a N = {x | proj d N x = proj d N a} := (rfl)

@[simp, grind =]
theorem mem_cosetSet_iff (a x : profInverseLimit p d) (N : ℕ) :
    x ∈ cosetSet d a N ↔ proj d N x = proj d N a := Iff.rfl

/-- Every coset neighbourhood `profInverseLimit.cosetSet d a N` is clopen. -/
theorem isClopen_cosetSet (a : profInverseLimit p d) (N : ℕ) : IsClopen (cosetSet d a N) :=
  (isClopen_discrete {proj d N a}).preimage (continuous_proj d N)

/-- Coset neighbourhoods shrink as the level increases. -/
theorem cosetSet_antitone (a : profInverseLimit p d) {m n : ℕ} (h : m ≤ n) :
    cosetSet d a n ⊆ cosetSet d a m := fun x hx ↦ by
  rw [mem_cosetSet_iff] at hx ⊢
  calc proj d m x = ZMod.cast (proj d n x) := (DFunLike.congr_fun (cast_proj d h) x).symm
    _ = ZMod.cast (proj d n a) := by rw [hx]
    _ = proj d m a := DFunLike.congr_fun (cast_proj d h) a
end profInverseLimit

private theorem zmod_cast_ringEquivCongr {a b c d : ℕ} (hab : a = b) (hcd : c = d)
    (hac : a ∣ c) (hbd : b ∣ d) (x : ZMod c) :
    (ZMod.cast (ZMod.ringEquivCongr hcd x) : ZMod b) =
      ZMod.ringEquivCongr hab (ZMod.cast x : ZMod a) := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [ZMod.ringEquivCongr_intCast, ZMod.cast_intCast hbd, ZMod.cast_intCast hac,
    ZMod.ringEquivCongr_intCast]

private def profInverseLimitOneEquivInverseLimit (p : ℕ) :
    profInverseLimit p 1 ≃ₜ inverseLimit p where
  toFun x := ⟨fun N ↦ ZMod.ringEquivCongr (one_mul (p ^ N)) (x.1 N),
    mem_inverseLimit_iff.mpr fun {m n} h ↦ by
      rw [zmod_cast_ringEquivCongr (one_mul (p ^ m)) (one_mul (p ^ n))
        (mul_dvd_mul_left 1 (pow_dvd_pow p h)) (pow_dvd_pow p h) (x.1 n), x.2 h]⟩
  invFun y := ⟨fun N ↦ (ZMod.ringEquivCongr (one_mul (p ^ N))).symm (y.1 N), fun {m n} h ↦ by
    simp only [ZMod.ringEquivCongr_symm]
    rw [zmod_cast_ringEquivCongr (one_mul (p ^ m)).symm (one_mul (p ^ n)).symm
      (pow_dvd_pow p h) (mul_dvd_mul_left 1 (pow_dvd_pow p h)) (y.1 n),
      mem_inverseLimit_iff.mp y.2 h]⟩
  left_inv x := Subtype.ext <| funext fun N ↦
    (ZMod.ringEquivCongr (one_mul (p ^ N))).symm_apply_apply _
  right_inv y := Subtype.ext <| funext fun N ↦
    (ZMod.ringEquivCongr (one_mul (p ^ N))).apply_symm_apply _
  continuous_toFun := (continuous_pi fun N ↦ continuous_of_discreteTopology.comp
    ((continuous_apply N).comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (continuous_pi fun N ↦ continuous_of_discreteTopology.comp
    ((continuous_apply N).comp continuous_subtype_val)).subtype_mk _

/-- Homeomorphism identifying the $1$-adic inverse limit `profInverseLimit p 1` with `ℤ_[p]`,
constructed via `PadicInt.inverseLimitHomeomorph`. -/
noncomputable def profInverseLimitOneHomeomorph (p : ℕ) [Fact p.Prime] :
    profInverseLimit p 1 ≃ₜ ℤ_[p] :=
  (profInverseLimitOneEquivInverseLimit p).trans (inverseLimitHomeomorph p).symm

@[simp, grind =]
theorem toZModPow_profInverseLimitOneHomeomorph (p : ℕ) [Fact p.Prime]
    (x : profInverseLimit p 1) (N : ℕ) :
    toZModPow N (profInverseLimitOneHomeomorph p x) =
      ZMod.ringEquivCongr (one_mul (p ^ N)) (profInverseLimit.proj 1 N x) := by
  have h1 : (inverseLimitHomeomorph p).symm (profInverseLimitOneEquivInverseLimit p x) =
      fromInverseLimit p (profInverseLimitOneEquivInverseLimit p x) :=
    (congrArg (fun e : ℤ_[p] ≃ inverseLimit p ↦
      e.symm (profInverseLimitOneEquivInverseLimit p x)) (inverseLimitHomeomorph_toEquiv p)).trans
      (inverseLimitRingEquiv_symm_apply p _)
  change toZModPow N ((inverseLimitHomeomorph p).symm
    (profInverseLimitOneEquivInverseLimit p x)) = _
  rw [h1, ← RingHom.comp_apply, toZModPow_fromInverseLimit, inverseLimit.proj_apply]; rfl

@[grind =]
theorem proj_profInverseLimitOneHomeomorph_symm (p : ℕ) [Fact p.Prime]
    (z : ℤ_[p]) (N : ℕ) :
    profInverseLimit.proj 1 N ((profInverseLimitOneHomeomorph p).symm z) =
      (ZMod.ringEquivCongr (one_mul (p ^ N))).symm (toZModPow N z) := by
  have h1 : inverseLimitHomeomorph p z = toInverseLimit p z :=
    (congrArg (fun e : ℤ_[p] ≃ inverseLimit p ↦ e z) (inverseLimitHomeomorph_toEquiv p)).trans
      (inverseLimitRingEquiv_apply p z)
  change ((profInverseLimitOneEquivInverseLimit p).symm (inverseLimitHomeomorph p z)).1 N = _
  rw [h1]
  exact congrArg (ZMod.ringEquivCongr (one_mul (p ^ N))).symm (toInverseLimit_apply p z N)

/-- Under `profInverseLimitOneHomeomorph`, a coset set in `profInverseLimit p 1` corresponds to
a residue ball in `ℤ_[p]`. -/
theorem mem_image_profInverseLimitOneHomeomorph_cosetSet_iff (p : ℕ) [Fact p.Prime]
    (a : profInverseLimit p 1) (N : ℕ) (z : ℤ_[p]) :
    z ∈ profInverseLimitOneHomeomorph p '' profInverseLimit.cosetSet 1 a N ↔
      toZModPow N z = toZModPow N (profInverseLimitOneHomeomorph p a) := by
  rw [(profInverseLimitOneHomeomorph p).image_eq_preimage_symm, Set.mem_preimage,
    profInverseLimit.mem_cosetSet_iff, proj_profInverseLimitOneHomeomorph_symm,
    toZModPow_profInverseLimitOneHomeomorph, (ZMod.ringEquivCongr (one_mul (p ^ N))).symm_apply_eq]

end ProfInverseLimit

/-! ### 2. Coset ball indicators and $p$-adic distributions on `ℤ_[p]` -/

section BallCharFn
variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Semiring K]

/-- A $p$-adic `E`-valued distribution on `ℤ_[p]` over `K`: a `K`-linear functional on
`LocallyConstant ℤ_[p] K`. -/
abbrev Distribution (E : Type*) [AddCommMonoid E] [Module K E] :=
  LocallyConstant ℤ_[p] K →ₗ[K] E

/-- The locally constant characteristic function of the coset ball `a + p ^ N ℤ_[p]` taking
values in `K`. -/
noncomputable def ballCharFn (a : ℤ_[p]) (N : ℕ) : LocallyConstant ℤ_[p] K where
  toFun x := if toZModPow N x = toZModPow N a then 1 else 0
  isLocallyConstant :=
    (IsLocallyConstant.of_discrete fun z : ZMod (p ^ N) ↦
      if z = toZModPow N a then (1 : K) else 0).comp_continuous (continuous_toZModPow N)

/-- Definitional unfolding of `PaperLib.PadicInt.ballCharFn`. -/
theorem ballCharFn_def (a : ℤ_[p]) (N : ℕ) :
    (ballCharFn p K a N : ℤ_[p] → K) =
      fun x ↦ if toZModPow N x = toZModPow N a then 1 else 0 := (rfl)

variable {p K}

@[simp, grind =]
theorem ballCharFn_apply (a : ℤ_[p]) (N : ℕ) (x : ℤ_[p]) :
    ballCharFn p K a N x = if toZModPow N x = toZModPow N a then 1 else 0 := (rfl)

/-- On elements in the same residue class modulo `p ^ N`, `ballCharFn p K a N` evaluates to `1`. -/
theorem ballCharFn_apply_of_toZModPow_eq {a x : ℤ_[p]} {N : ℕ}
    (h : toZModPow N x = toZModPow N a) : ballCharFn p K a N x = 1 := by simp [h]

/-- Coset ball indicators depend only on the residue class of the center modulo `p ^ N`. -/
theorem ballCharFn_of_toZModPow_eq {a b : ℤ_[p]} {N : ℕ}
    (h : toZModPow N a = toZModPow N b) : ballCharFn p K a N = ballCharFn p K b N := by
  ext x; simp [h]

variable (p K) in
@[simp, grind =]
theorem ballCharFn_zero (a : ℤ_[p]) : ballCharFn p K a 0 = 1 := by
  have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  ext x; rw [ballCharFn_apply, Subsingleton.elim (toZModPow 0 x) (toZModPow 0 a)]; simp

private lemma locallyConstant_sum_apply {X Y ι : Type*} [TopologicalSpace X]
    [AddCommMonoid Y] (s : Finset ι) (f : ι → LocallyConstant X Y) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  (congrFun (map_sum LocallyConstant.coeFnAddMonoidHom f s) x).trans (Finset.sum_apply x s _)

private lemma toZModPow_succ_eq_add_mul_iff {a x : ℤ_[p]} {N : ℕ} :
    toZModPow N x = toZModPow N a ↔
      ∃ j < p, toZModPow (N + 1) x = toZModPow (N + 1) (a + ((p ^ N * j : ℕ) : ℤ_[p])) := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (toZModPow_eq_iff_dvd_sub N).mp hx.symm
    let j := y.appr 1
    refine ⟨j, by simpa using y.appr_lt 1, ?_⟩
    rw [toZModPow_eq_iff_dvd_sub]
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (y.appr_spec 1)
    have hsub : a + ((p ^ N * j : ℕ) : ℤ_[p]) - x = -((p : ℤ_[p]) ^ (N + 1) * z) := by
      have hy' : y - (j : ℤ_[p]) = (p : ℤ_[p]) * z := by simpa [j] using hz
      have h1 : x - a - (p : ℤ_[p]) ^ N * (j : ℤ_[p]) = (p : ℤ_[p]) ^ N * (y - (j : ℤ_[p])) := by
        rw [hy]; ring
      rw [hy', ← mul_assoc, ← pow_succ] at h1
      calc a + ((p ^ N * j : ℕ) : ℤ_[p]) - x = -(x - a - (p : ℤ_[p]) ^ N * (j : ℤ_[p])) := by
            push_cast; ring
        _ = -((p : ℤ_[p]) ^ (N + 1) * z) := by rw [h1]
    rw [hsub]; exact dvd_neg.mpr (dvd_mul_right _ _)
  · rintro ⟨j, -, hj⟩
    have hcast := congrArg (ZMod.castHom (pow_dvd_pow p (Nat.le_succ N)) (ZMod (p ^ N))) hj
    simp only [ZMod.castHom_apply, cast_toZModPow _ _ (Nat.le_succ N), map_add,
      map_natCast] at hcast
    simpa [← Nat.cast_pow, ZMod.natCast_self] using hcast

private lemma toZModPow_succ_add_mul_inj {a : ℤ_[p]} {N j₁ j₂ : ℕ}
    (hj₁ : j₁ < p) (hj₂ : j₂ < p)
    (h : toZModPow (N + 1) (a + ((p ^ N * j₁ : ℕ) : ℤ_[p])) =
      toZModPow (N + 1) (a + ((p ^ N * j₂ : ℕ) : ℤ_[p]))) : j₁ = j₂ := by
  rw [toZModPow_eq_iff_dvd_sub] at h
  have hsub : a + ((p ^ N * j₂ : ℕ) : ℤ_[p]) - (a + ((p ^ N * j₁ : ℕ) : ℤ_[p])) =
      (((p ^ N * j₂ : ℕ) - (p ^ N * j₁ : ℕ) : ℤ) : ℤ_[p]) := by push_cast; ring
  rw [hsub, pow_p_dvd_int_iff] at h
  have hpN : (0 : ℤ) < (p : ℤ) ^ N := pow_pos (by exact_mod_cast hp.out.pos) N
  have hdiv : (p : ℤ) ∣ (j₂ : ℤ) - (j₁ : ℤ) := by
    rw [pow_succ] at h
    have h' : (p : ℤ) ^ N * (p : ℤ) ∣ (p : ℤ) ^ N * ((j₂ : ℤ) - (j₁ : ℤ)) := by
      convert h using 1; push_cast; ring
    exact (mul_dvd_mul_iff_left hpN.ne').mp h'
  obtain ⟨k, hk⟩ := hdiv
  have hk0 : k = 0 := by
    by_contra hne
    rcases Int.lt_or_gt_of_ne hne with hk_neg | hk_pos
    · have : (p : ℤ) * k ≤ -(p : ℤ) := by nlinarith
      omega
    · have : (p : ℤ) ≤ (p : ℤ) * k := by nlinarith
      omega
  subst hk0; omega

/-- Splitting a coset ball `a + p ^ N ℤ_[p]` into its `p` sub-cosets at level `N + 1`. -/
theorem ballCharFn_eq_sum_range (a : ℤ_[p]) (N : ℕ) :
    ballCharFn p K a N =
      ∑ j ∈ Finset.range p, ballCharFn p K (a + ((p ^ N * j : ℕ) : ℤ_[p])) (N + 1) := by
  ext x; rw [ballCharFn_apply, locallyConstant_sum_apply]
  by_cases hx : toZModPow N x = toZModPow N a
  · simp only [hx, ite_true]
    obtain ⟨j₀, hj₀, hxj₀⟩ := toZModPow_succ_eq_add_mul_iff.mp hx
    symm; rw [Finset.sum_eq_single j₀]
    · simp only [ballCharFn_apply, hxj₀, ite_true]
    · intro j hj hne
      have hne' : toZModPow (N + 1) x ≠ toZModPow (N + 1) (a + ((p ^ N * j : ℕ) : ℤ_[p])) :=
        fun heq ↦ hne (toZModPow_succ_add_mul_inj (Finset.mem_range.mp hj) hj₀
          (heq.symm.trans hxj₀))
      simp only [ballCharFn_apply, hne', ite_false]
    · exact fun hnot ↦ (hnot (Finset.mem_range.mpr hj₀)).elim
  · simp only [hx, ite_false]; symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : toZModPow (N + 1) x ≠ toZModPow (N + 1) (a + ((p ^ N * j : ℕ) : ℤ_[p])) :=
      fun heq ↦ hx (toZModPow_succ_eq_add_mul_iff.mpr ⟨j, Finset.mem_range.mp hj, heq⟩)
    simp only [ballCharFn_apply, hne, ite_false]

@[simp, grind =]
theorem ballCharFn_mul (a b : ℤ_[p]) (N : ℕ) :
    ballCharFn p K a N * ballCharFn p K b N =
      if toZModPow N a = toZModPow N b then ballCharFn p K a N else 0 := by
  ext x
  by_cases hab : toZModPow N a = toZModPow N b <;>
    by_cases hxa : toZModPow N x = toZModPow N a <;>
    by_cases hxb : toZModPow N x = toZModPow N b <;>
    simp_all [ballCharFn_apply]

/-- Every coset ball indicator has sup-norm at most `1`. -/
theorem norm_ballCharFn_le_one {K : Type*} [SeminormedRing K] [NormOneClass K]
    (a : ℤ_[p]) (N : ℕ) : ‖(ballCharFn p K a N : C(ℤ_[p], K))‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_
  change ‖ballCharFn p K a N x‖ ≤ 1; rw [ballCharFn_apply]; split_ifs <;> simp

end BallCharFn
end PaperLib.PadicInt

namespace PaperLib.LocallyConstant

private lemma sum_ballCharFn_natCast_eval {p : ℕ} [Fact p.Prime] {K : Type*} [Semiring K]
    (g : ℤ_[p] → K) (N : ℕ) (x : ℤ_[p]) :
    (∑ r ∈ Finset.range (p ^ N),
        g (r : ℤ_[p]) • PaperLib.PadicInt.ballCharFn p K (r : ℤ_[p]) N) x =
      g (x.appr N : ℤ_[p]) := by
  have hsum :
      ((∑ r ∈ Finset.range (p ^ N),
          g (r : ℤ_[p]) • PaperLib.PadicInt.ballCharFn p K (r : ℤ_[p]) N :
            LocallyConstant ℤ_[p] K) :
          ℤ_[p] → K) =
        ∑ r ∈ Finset.range (p ^ N),
          (g (r : ℤ_[p]) • PaperLib.PadicInt.ballCharFn p K (r : ℤ_[p]) N : ℤ_[p] → K) :=
    map_sum LocallyConstant.coeFnAddMonoidHom _ _
  change ((∑ r ∈ Finset.range (p ^ N),
      g (r : ℤ_[p]) • PaperLib.PadicInt.ballCharFn p K (r : ℤ_[p]) N :
        LocallyConstant ℤ_[p] K) :
      ℤ_[p] → K) x = _
  rw [hsum, Finset.sum_apply]
  have hlt : x.appr N < p ^ N := x.appr_lt N
  have hx : PadicInt.toZModPow N x = (x.appr N : ZMod (p ^ N)) :=
    (PadicInt.toZModPow_eq_natCast_appr x N).symm ▸ rfl
  rw [Finset.sum_eq_single (x.appr N)]
  · simp [PaperLib.PadicInt.ballCharFn_apply, hx]
  · intro r hr hne
    have hrne : PadicInt.toZModPow N x ≠ (r : ZMod (p ^ N)) := fun h ↦ hne <| by
      have hval := congrArg ZMod.val (hx.symm.trans h)
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)] at hval
      exact hval.symm
    simp [PaperLib.PadicInt.ballCharFn_apply, hrne]
  · exact fun hnot ↦ (hnot (Finset.mem_range.mpr hlt)).elim

/-- Every locally constant function on `ℤ_[p]` factors through `PadicInt.toZModPow N` for some
level `N`. -/
theorem exists_level_toZModPow_eq {p : ℕ} [Fact p.Prime] {Y : Type*}
    (φ : LocallyConstant ℤ_[p] Y) :
    ∃ N : ℕ, ∀ x y : ℤ_[p], PadicInt.toZModPow N x = PadicInt.toZModPow N y → φ x = φ y := by
  obtain ⟨N, g, hg⟩ := (TauCeti.FiniteQuotientTower.padicTower p).exists_comp_q_eq
    (φ.isLocallyConstant.comp_continuous continuous_toAdd)
  refine ⟨N, fun x y hxy ↦ ?_⟩
  have hval (z : ℤ_[p]) : g (Multiplicative.ofAdd (PadicInt.toZModPow N z)) = φ z := by
    simpa only [Function.comp_apply, TauCeti.FiniteQuotientTower.padicTower_q_ofAdd,
      toAdd_ofAdd, LocallyConstant.toFun_eq_coe] using congrFun hg (Multiplicative.ofAdd z)
  rw [← hval x, ← hval y, hxy]

/-- A locally constant function factoring modulo `p ^ N` is the finite linear combination of
level-`N` coset ball indicators. -/
theorem eq_sum_ballCharFn_of_toZModPow_eq {p : ℕ} [Fact p.Prime] {K : Type*} [Semiring K]
    {φ : LocallyConstant ℤ_[p] K} {N : ℕ}
    (hN : ∀ x y : ℤ_[p], PadicInt.toZModPow N x = PadicInt.toZModPow N y → φ x = φ y) :
    φ = ∑ r ∈ Finset.range (p ^ N),
      φ (r : ℤ_[p]) • PaperLib.PadicInt.ballCharFn p K (r : ℤ_[p]) N := by
  ext x; rw [sum_ballCharFn_natCast_eval]
  exact (hN (x.appr N : ℤ_[p]) x
    (by rw [map_natCast, ← PadicInt.toZModPow_eq_natCast_appr])).symm

/-- Every locally constant function on `ℤ_[p]` factors modulo `p ^ N` for some `N` and equals
`∑ r ∈ Finset.range (p ^ N), φ (r : ℤ_[p]) • PaperLib.PadicInt.ballCharFn p K (r : ℤ_[p]) N`.
-/
theorem exists_level_eq_sum_ballCharFn {p : ℕ} [Fact p.Prime] {K : Type*} [Semiring K]
    (φ : LocallyConstant ℤ_[p] K) :
    ∃ N : ℕ,
      φ = ∑ r ∈ Finset.range (p ^ N),
        φ (r : ℤ_[p]) • PaperLib.PadicInt.ballCharFn p K (r : ℤ_[p]) N :=
  let ⟨N, hN⟩ := PaperLib.LocallyConstant.exists_level_toZModPow_eq φ
  ⟨N, eq_sum_ballCharFn_of_toZModPow_eq hN⟩

end PaperLib.LocallyConstant

namespace PaperLib.PadicInt

/-! ### 3. Coset masses, construction from compatible families, restriction, and Dirac -/

section DistributionAPI
variable {p : ℕ} [hp : Fact p.Prime] {K E : Type*} [Semiring K] [AddCommMonoid E] [Module K E]

/-- The mass assigned by a distribution `μ` to the coset ball `a + p ^ N ℤ_[p]`. -/
noncomputable def cosetMass (μ : Distribution p K E) (a : ℤ_[p]) (N : ℕ) : E :=
  μ (ballCharFn p K a N)

/-- Definitional unfolding of `PaperLib.PadicInt.cosetMass`. -/
theorem cosetMass_def (μ : Distribution p K E) (a : ℤ_[p]) (N : ℕ) :
    cosetMass μ a N = μ (ballCharFn p K a N) := (rfl)

/-- The mass assigned by a distribution `μ` to the coset ball `a + p ^ N ℤ_[p]` for `a : ℕ`. -/
noncomputable def natCosetMass (μ : Distribution p K E) (a N : ℕ) : E :=
  μ (ballCharFn p K (a : ℤ_[p]) N)

/-- Definitional unfolding of `PaperLib.PadicInt.natCosetMass`. -/
theorem natCosetMass_def (μ : Distribution p K E) (a N : ℕ) :
    natCosetMass μ a N = μ (ballCharFn p K (a : ℤ_[p]) N) := (rfl)

/-- Relation between `natCosetMass` and `cosetMass`. -/
theorem natCosetMass_eq_cosetMass (μ : Distribution p K E) (a N : ℕ) :
    natCosetMass μ a N = cosetMass μ (a : ℤ_[p]) N := (rfl)

@[simp, grind =]
theorem cosetMass_zero (a : ℤ_[p]) (N : ℕ) : cosetMass (0 : Distribution p K E) a N = 0 := (rfl)

@[simp, grind =]
theorem natCosetMass_zero (a N : ℕ) : natCosetMass (0 : Distribution p K E) a N = 0 := (rfl)

@[simp, grind =]
theorem cosetMass_add (μ ν : Distribution p K E) (a : ℤ_[p]) (N : ℕ) :
    cosetMass (μ + ν) a N = cosetMass μ a N + cosetMass ν a N := (rfl)

@[simp, grind =]
theorem natCosetMass_add (μ ν : Distribution p K E) (a N : ℕ) :
    natCosetMass (μ + ν) a N = natCosetMass μ a N + natCosetMass ν a N := (rfl)

/-- Coset masses depend only on the residue class modulo `p ^ N`. -/
theorem cosetMass_of_toZModPow_eq (μ : Distribution p K E) {a b : ℤ_[p]} {N : ℕ}
    (h : toZModPow N a = toZModPow N b) : cosetMass μ a N = cosetMass μ b N := by
  rw [cosetMass_def, cosetMass_def, ballCharFn_of_toZModPow_eq h]

/-- Natural-number coset masses depend only on `a % p ^ N`. -/
theorem natCosetMass_mod_pow (μ : Distribution p K E) (a N : ℕ) :
    natCosetMass μ (a % p ^ N) N = natCosetMass μ a N :=
  cosetMass_of_toZModPow_eq μ (by simp [ZMod.natCast_mod])

/-- Finite additivity of `cosetMass`: splitting `a + p ^ N ℤ_[p]` into `p` sub-cosets. -/
theorem cosetMass_eq_sum_range (μ : Distribution p K E) (a : ℤ_[p]) (N : ℕ) :
    cosetMass μ a N =
      ∑ j ∈ Finset.range p, cosetMass μ (a + ((p ^ N * j : ℕ) : ℤ_[p])) (N + 1) := by
  rw [cosetMass_def, ballCharFn_eq_sum_range, map_sum]; rfl

/-- Finite additivity of `natCosetMass`: splitting `a + p ^ N ℤ_[p]` into `p` sub-cosets. -/
theorem natCosetMass_eq_sum_range (μ : Distribution p K E) (a N : ℕ) :
    natCosetMass μ a N = ∑ j ∈ Finset.range p, natCosetMass μ (a + p ^ N * j) (N + 1) := by
  simpa only [natCosetMass_eq_cosetMass, Nat.cast_add] using cosetMass_eq_sum_range μ (a : ℤ_[p]) N

private lemma sum_range_mul_split {G : Type*} [AddCommMonoid G] (g : ℕ → G) (M Q : ℕ) :
    ∑ k ∈ Finset.range (M * Q), g k =
      ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range Q, g (r + M * j) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_range_succ, add_comm (M * Q) r]

section CosetFamily
variable (c : (N : ℕ) → ZMod (p ^ N) → E)
  (hc : ∀ N (a : ZMod (p ^ N)),
    c N a = ∑ j ∈ Finset.range p, c (N + 1) ((a.val + p ^ N * j : ℕ) : ZMod (p ^ (N + 1))))

private noncomputable def cosetFamilyLevelSum (N : ℕ) (φ : LocallyConstant ℤ_[p] K) : E :=
  ∑ r ∈ Finset.range (p ^ N), φ (r : ℤ_[p]) • c N (r : ZMod (p ^ N))

include hc in
private lemma cosetFamilyLevelSum_succ_eq {N : ℕ} {φ : LocallyConstant ℤ_[p] K}
    (hφ : ∀ x y : ℤ_[p], toZModPow N x = toZModPow N y → φ x = φ y) :
    cosetFamilyLevelSum (K := K) c N φ = cosetFamilyLevelSum (K := K) c (N + 1) φ := by
  rw [cosetFamilyLevelSum, cosetFamilyLevelSum,
    show Finset.range (p ^ (N + 1)) = Finset.range (p ^ N * p) by rw [pow_succ],
    sum_range_mul_split]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [hc N (r : ZMod (p ^ N)), ZMod.val_natCast_of_lt (Finset.mem_range.mp hr), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmod : toZModPow N (r : ℤ_[p]) = toZModPow N ((r + p ^ N * j : ℕ) : ℤ_[p]) := by
    rw [map_natCast, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero]
  rw [hφ _ _ hmod]

include hc in
private lemma cosetFamilyLevelSum_eq_of_le {M N : ℕ} (hMN : M ≤ N) {φ : LocallyConstant ℤ_[p] K}
    (hφ : ∀ x y : ℤ_[p], toZModPow M x = toZModPow M y → φ x = φ y) :
    cosetFamilyLevelSum (K := K) c M φ = cosetFamilyLevelSum (K := K) c N φ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hMN
  induction k with
  | zero => rfl
  | succ k ih =>
    have hφk : ∀ x y : ℤ_[p], toZModPow (M + k) x = toZModPow (M + k) y → φ x = φ y :=
      fun x y hxy ↦ hφ x y (by rw [← cast_toZModPow M (M + k) (Nat.le_add_right M k), hxy,
        cast_toZModPow M (M + k) (Nat.le_add_right M k)])
    rw [ih (Nat.le_add_right M k), ← add_assoc]; exact cosetFamilyLevelSum_succ_eq c hc hφk

include hc in
private lemma cosetFamilyLevelSum_eq_of_factors {M N : ℕ} {φ : LocallyConstant ℤ_[p] K}
    (hM : ∀ x y : ℤ_[p], toZModPow M x = toZModPow M y → φ x = φ y)
    (hN : ∀ x y : ℤ_[p], toZModPow N x = toZModPow N y → φ x = φ y) :
    cosetFamilyLevelSum (K := K) c M φ = cosetFamilyLevelSum (K := K) c N φ :=
  (cosetFamilyLevelSum_eq_of_le c hc (le_max_left M N) hM).trans
    (cosetFamilyLevelSum_eq_of_le c hc (le_max_right M N) hN).symm

/-- Construct a `p`-adic distribution `LocallyConstant ℤ_[p] K →ₗ[K] E` from a compatible
family of coset masses `c N : ZMod (p ^ N) → E`. -/
noncomputable def Distribution.ofCosetFamily : Distribution p K E where
  toFun φ :=
    cosetFamilyLevelSum c (PaperLib.LocallyConstant.exists_level_toZModPow_eq φ).choose φ
  map_add' φ ψ := by
    obtain ⟨N₁, hN₁⟩ := PaperLib.LocallyConstant.exists_level_toZModPow_eq φ
    obtain ⟨N₂, hN₂⟩ := PaperLib.LocallyConstant.exists_level_toZModPow_eq ψ
    let N := max N₁ N₂
    have hφ : ∀ x y : ℤ_[p], toZModPow N x = toZModPow N y → φ x = φ y := fun x y hxy ↦
      hN₁ x y (by rw [← cast_toZModPow N₁ N (le_max_left N₁ N₂), hxy,
        cast_toZModPow N₁ N (le_max_left N₁ N₂)])
    have hψ : ∀ x y : ℤ_[p], toZModPow N x = toZModPow N y → ψ x = ψ y := fun x y hxy ↦
      hN₂ x y (by rw [← cast_toZModPow N₂ N (le_max_right N₁ N₂), hxy,
        cast_toZModPow N₂ N (le_max_right N₁ N₂)])
    have hsum : ∀ x y : ℤ_[p], toZModPow N x = toZModPow N y → (φ + ψ) x = (φ + ψ) y :=
      fun x y hxy ↦ by simp only [LocallyConstant.add_apply, hφ x y hxy, hψ x y hxy]
    rw [cosetFamilyLevelSum_eq_of_factors c hc
        (PaperLib.LocallyConstant.exists_level_toZModPow_eq (φ + ψ)).choose_spec hsum,
      cosetFamilyLevelSum_eq_of_factors c hc
        (PaperLib.LocallyConstant.exists_level_toZModPow_eq φ).choose_spec hφ,
      cosetFamilyLevelSum_eq_of_factors c hc
        (PaperLib.LocallyConstant.exists_level_toZModPow_eq ψ).choose_spec hψ]
    simp [cosetFamilyLevelSum, add_smul, Finset.sum_add_distrib]
  map_smul' k φ := by
    obtain ⟨N, hN⟩ := PaperLib.LocallyConstant.exists_level_toZModPow_eq φ
    have hsmul : ∀ x y : ℤ_[p], toZModPow N x = toZModPow N y → (k • φ) x = (k • φ) y :=
      fun x y hxy ↦ by simp only [LocallyConstant.smul_apply, hN x y hxy]
    rw [cosetFamilyLevelSum_eq_of_factors c hc
        (PaperLib.LocallyConstant.exists_level_toZModPow_eq (k • φ)).choose_spec hsmul,
      cosetFamilyLevelSum_eq_of_factors c hc
        (PaperLib.LocallyConstant.exists_level_toZModPow_eq φ).choose_spec hN,
      RingHom.id_apply]
    simp only [cosetFamilyLevelSum, LocallyConstant.smul_apply, smul_eq_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ mul_smul k (φ (r : ℤ_[p])) (c N (r : ZMod (p ^ N)))

/-- Evaluating `Distribution.ofCosetFamily` on a locally constant function factoring modulo
`p ^ N` equals the level-`N` sum against `c N`. -/
theorem Distribution.ofCosetFamily_eq_sum {φ : LocallyConstant ℤ_[p] K} {N : ℕ}
    (hφ : ∀ x y : ℤ_[p], toZModPow N x = toZModPow N y → φ x = φ y) :
    Distribution.ofCosetFamily (K := K) c hc φ =
      ∑ r ∈ Finset.range (p ^ N), φ (r : ℤ_[p]) • c N (r : ZMod (p ^ N)) :=
  cosetFamilyLevelSum_eq_of_factors c hc
    (PaperLib.LocallyConstant.exists_level_toZModPow_eq φ).choose_spec hφ

@[grind =]
theorem cosetMass_ofCosetFamily (a : ℤ_[p]) (N : ℕ) :
    cosetMass (Distribution.ofCosetFamily (K := K) c hc) a N = c N (toZModPow N a) := by
  rw [cosetMass_def, Distribution.ofCosetFamily_eq_sum (K := K) c hc (N := N)
    (fun x y hxy ↦ by simp only [ballCharFn_apply, hxy])]
  let r₀ := (toZModPow N a).val
  have hr₀ : r₀ < p ^ N := ZMod.val_lt _
  have hr₀_eq : (r₀ : ZMod (p ^ N)) = toZModPow N a := ZMod.natCast_zmod_val _
  rw [Finset.sum_eq_single r₀]
  · simp [ballCharFn_apply, hr₀_eq]
  · intro r hr hne
    have hne' : (r : ZMod (p ^ N)) ≠ toZModPow N a := fun h ↦ hne <| by
      have hval := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)] at hval
    simp [ballCharFn_apply, hne']
  · exact fun hnot ↦ (hnot (Finset.mem_range.mpr hr₀)).elim

@[grind =]
theorem natCosetMass_ofCosetFamily (a N : ℕ) :
    natCosetMass (Distribution.ofCosetFamily (K := K) c hc) a N = c N (a : ZMod (p ^ N)) := by
  simpa only [natCosetMass_eq_cosetMass, map_natCast] using
    cosetMass_ofCosetFamily (K := K) c hc (a : ℤ_[p]) N
end CosetFamily

/-- Two distributions with the same natural-number coset masses are equal. -/
theorem Distribution.ext_natCoset {μ ν : Distribution p K E}
    (h : ∀ a N : ℕ, natCosetMass μ a N = natCosetMass ν a N) : μ = ν := by
  refine LinearMap.ext fun φ ↦ ?_
  obtain ⟨N, hN⟩ := PaperLib.LocallyConstant.exists_level_eq_sum_ballCharFn φ
  conv_lhs => rw [hN]
  conv_rhs => rw [hN]
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun r _ ↦ congrArg _ (h r N)

/-- Two distributions with the same coset masses are equal. -/
theorem Distribution.ext_coset {μ ν : Distribution p K E}
    (h : ∀ (a : ℤ_[p]) (N : ℕ), cosetMass μ a N = cosetMass ν a N) : μ = ν :=
  Distribution.ext_natCoset fun a N ↦ h (a : ℤ_[p]) N

/-- Uniqueness of the distribution realizing a compatible coset family. -/
theorem Distribution.ofCosetFamily_unique (c : (N : ℕ) → ZMod (p ^ N) → E)
    (hc : ∀ N (a : ZMod (p ^ N)),
      c N a = ∑ j ∈ Finset.range p, c (N + 1) ((a.val + p ^ N * j : ℕ) : ZMod (p ^ (N + 1))))
    {μ : Distribution p K E}
    (hμ : ∀ (a : ℤ_[p]) (N : ℕ), cosetMass μ a N = c N (toZModPow N a)) :
    μ = Distribution.ofCosetFamily (K := K) c hc :=
  Distribution.ext_coset fun a N ↦ (hμ a N).trans (cosetMass_ofCosetFamily c hc a N).symm

/-- Restriction of a distribution `μ` to the coset ball `a + p ^ N ℤ_[p]`:
`φ ↦ μ (ballCharFn p K a N * φ)`. -/
noncomputable def Distribution.restrictBall (μ : Distribution p K E) (a : ℤ_[p]) (N : ℕ) :
    Distribution p K E where
  toFun φ := μ (ballCharFn p K a N * φ)
  map_add' φ ψ := by rw [mul_add, map_add]
  map_smul' k φ := by
    have hmul : ballCharFn p K a N * (k • φ) = k • (ballCharFn p K a N * φ) := by
      ext x; simp only [LocallyConstant.coe_mul, LocallyConstant.smul_apply, Pi.mul_apply,
        smul_eq_mul, ballCharFn_apply]; split_ifs <;> simp
    rw [hmul, map_smul]; rfl

/-- Definitional unfolding of `PaperLib.PadicInt.Distribution.restrictBall`. -/
theorem Distribution.restrictBall_def (μ : Distribution p K E) (a : ℤ_[p]) (N : ℕ) :
    (Distribution.restrictBall μ a N : LocallyConstant ℤ_[p] K → E) =
      fun φ ↦ μ (ballCharFn p K a N * φ) := (rfl)

@[simp, grind =]
theorem Distribution.restrictBall_apply (μ : Distribution p K E) (a : ℤ_[p]) (N : ℕ)
    (φ : LocallyConstant ℤ_[p] K) :
    Distribution.restrictBall μ a N φ = μ (ballCharFn p K a N * φ) := (rfl)

@[simp]
theorem Distribution.restrictBall_zero (μ : Distribution p K E) (a : ℤ_[p]) :
    Distribution.restrictBall μ a 0 = μ := by ext φ; simp

@[simp, grind =]
theorem cosetMass_restrictBall (μ : Distribution p K E) (a b : ℤ_[p]) (N : ℕ) :
    cosetMass (Distribution.restrictBall μ a N) b N =
      if toZModPow N a = toZModPow N b then cosetMass μ a N else 0 := by
  rw [cosetMass_def, Distribution.restrictBall_apply, ballCharFn_mul]
  split_ifs <;> simp [cosetMass_def]

/-- A distribution is the sum of its restrictions to all cosets at level `N`. -/
theorem Distribution.sum_range_restrictBall (μ : Distribution p K E) (N : ℕ) :
    ∑ r ∈ Finset.range (p ^ N), Distribution.restrictBall μ (r : ℤ_[p]) N = μ := by
  ext φ
  have h1 : (1 : LocallyConstant ℤ_[p] K) =
      ∑ r ∈ Finset.range (p ^ N), (1 : LocallyConstant ℤ_[p] K) (r : ℤ_[p]) •
        ballCharFn p K (r : ℤ_[p]) N :=
    PaperLib.LocallyConstant.eq_sum_ballCharFn_of_toZModPow_eq (fun _ _ _ ↦ rfl)
  have hsum : ∑ r ∈ Finset.range (p ^ N), ballCharFn p K (r : ℤ_[p]) N = 1 := by
    simpa using h1.symm
  simp only [LinearMap.sum_apply, Distribution.restrictBall_apply, ← map_sum, ← Finset.sum_mul,
    hsum, one_mul]
end DistributionAPI

section Dirac
variable (K : Type*) [Semiring K] {p : ℕ} [Fact p.Prime]
/-- The Dirac distribution concentrated at `x : ℤ_[p]` with coefficients in `K`. -/
def Distribution.dirac (x : ℤ_[p]) : Distribution p K K where
  toFun φ := φ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `PaperLib.PadicInt.Distribution.dirac`. -/
theorem Distribution.dirac_def (x : ℤ_[p]) :
    (Distribution.dirac K x : LocallyConstant ℤ_[p] K → K) = fun φ ↦ φ x := (rfl)

@[simp, grind =]
theorem Distribution.dirac_apply (x : ℤ_[p]) (φ : LocallyConstant ℤ_[p] K) :
    Distribution.dirac K x φ = φ x := (rfl)

@[simp, grind =]
theorem cosetMass_dirac (x a : ℤ_[p]) (N : ℕ) :
    cosetMass (Distribution.dirac K x) a N = if toZModPow N x = toZModPow N a then 1 else 0 := (rfl)

@[simp, grind =]
theorem natCosetMass_dirac (x : ℤ_[p]) (a N : ℕ) :
    natCosetMass (Distribution.dirac K x) a N =
      if toZModPow N x = (a : ZMod (p ^ N)) then 1 else 0 := by simp [natCosetMass_def]
end Dirac

section DistributionCommSMul
variable {p : ℕ} [Fact p.Prime] {K E : Type*} [CommSemiring K] [AddCommMonoid E] [Module K E]
@[simp, grind =]
theorem cosetMass_smul (c : K) (μ : Distribution p K E) (a : ℤ_[p]) (N : ℕ) :
    cosetMass (c • μ) a N = c • cosetMass μ a N := (rfl)

@[simp, grind =]
theorem natCosetMass_smul (c : K) (μ : Distribution p K E) (a N : ℕ) :
    natCosetMass (c • μ) a N = c • natCosetMass μ a N := (rfl)
end DistributionCommSMul

/-! ### 4. Riemann-sum integration against a distribution -/

section DistributionIntegral
variable {p : ℕ} [Fact p.Prime] {K E : Type*} [Semiring K] [AddCommMonoid E] [Module K E]
/-- The level-`N` Riemann sum of `g : ℤ_[p] → K` against a distribution `μ`:
`∑ i ∈ Finset.range (p ^ N), g (i : ℤ_[p]) • natCosetMass μ i N`. -/
noncomputable def distributionSum (μ : Distribution p K E) (g : ℤ_[p] → K) (N : ℕ) : E :=
  ∑ i ∈ Finset.range (p ^ N), g (i : ℤ_[p]) • natCosetMass μ i N

/-- Definitional unfolding of `PaperLib.PadicInt.distributionSum`. -/
theorem distributionSum_def (μ : Distribution p K E) (g : ℤ_[p] → K) (N : ℕ) :
    distributionSum μ g N = ∑ i ∈ Finset.range (p ^ N), g (i : ℤ_[p]) • natCosetMass μ i N := (rfl)

@[simp, grind =]
theorem distributionSum_zero (μ : Distribution p K E) (g : ℤ_[p] → K) :
    distributionSum μ g 0 = g 0 • natCosetMass μ 0 0 := by simp [distributionSum_def]

@[simp]
theorem distributionSum_add (μ : Distribution p K E) (g h : ℤ_[p] → K) (N : ℕ) :
    distributionSum μ (fun x ↦ g x + h x) N = distributionSum μ g N + distributionSum μ h N := by
  simp [distributionSum_def, add_smul, Finset.sum_add_distrib]

/-- For a locally constant function `φ` factoring modulo `p ^ N`, `distributionSum μ φ N` equals
`μ φ`. -/
theorem distributionSum_locallyConstant_eq (μ : Distribution p K E) (φ : LocallyConstant ℤ_[p] K)
    {N : ℕ} (hN : ∀ x y : ℤ_[p], toZModPow N x = toZModPow N y → φ x = φ y) :
    distributionSum μ φ N = μ φ := by
  have hφ := PaperLib.LocallyConstant.eq_sum_ballCharFn_of_toZModPow_eq hN
  conv_rhs => rw [hφ]
  simp only [map_sum, map_smul]; rfl
variable [TopologicalSpace E]
/-- A function `g : ℤ_[p] → K` has distribution integral `I` against `μ` if the Riemann sums
`distributionSum μ g N` converge to `I` as `N → ∞`. -/
def HasDistributionIntegral (μ : Distribution p K E) (g : ℤ_[p] → K) (I : E) : Prop :=
  Tendsto (distributionSum μ g) atTop (𝓝 I)

@[simp, grind =]
theorem hasDistributionIntegral_iff (μ : Distribution p K E) (g : ℤ_[p] → K) (I : E) :
    HasDistributionIntegral μ g I ↔ Tendsto (distributionSum μ g) atTop (𝓝 I) := Iff.rfl

/-- A function `g : ℤ_[p] → K` is integrable against `μ` if its Riemann sums converge. -/
def DistributionIntegrable (μ : Distribution p K E) (g : ℤ_[p] → K) : Prop :=
  ∃ I : E, HasDistributionIntegral μ g I

@[grind =]
theorem distributionIntegrable_iff (μ : Distribution p K E) (g : ℤ_[p] → K) :
    DistributionIntegrable μ g ↔ ∃ I : E, HasDistributionIntegral μ g I := Iff.rfl

/-- The Riemann-sum distribution integral of `g` against `μ`. -/
noncomputable def distributionIntegral (μ : Distribution p K E) (g : ℤ_[p] → K) : E :=
  limUnder atTop (distributionSum μ g)

/-- Definitional unfolding of `PaperLib.PadicInt.distributionIntegral`. -/
theorem distributionIntegral_def (μ : Distribution p K E) (g : ℤ_[p] → K) :
    distributionIntegral μ g = limUnder atTop (distributionSum μ g) := (rfl)

/-- Every locally constant test function `φ` has distribution integral `μ φ` against `μ`. -/
theorem HasDistributionIntegral.locallyConstant (μ : Distribution p K E)
    (φ : LocallyConstant ℤ_[p] K) : HasDistributionIntegral μ φ (μ φ) := by
  obtain ⟨N₀, hN₀⟩ := PaperLib.LocallyConstant.exists_level_toZModPow_eq φ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N₀] with N hN
  symm; refine distributionSum_locallyConstant_eq μ φ fun x y hxy ↦ hN₀ x y ?_
  rw [← cast_toZModPow N₀ N hN, hxy, cast_toZModPow N₀ N hN]

theorem HasDistributionIntegral.distributionIntegrable {μ : Distribution p K E} {g : ℤ_[p] → K}
    {I : E} (h : HasDistributionIntegral μ g I) : DistributionIntegrable μ g := ⟨I, h⟩

theorem HasDistributionIntegral.add [ContinuousAdd E] {μ : Distribution p K E}
    {g₁ g₂ : ℤ_[p] → K} {I₁ I₂ : E} (h₁ : HasDistributionIntegral μ g₁ I₁)
    (h₂ : HasDistributionIntegral μ g₂ I₂) :
    HasDistributionIntegral μ (fun x ↦ g₁ x + g₂ x) (I₁ + I₂) :=
  (Filter.Tendsto.add h₁ h₂).congr fun N ↦ (distributionSum_add μ g₁ g₂ N).symm
section T2
variable [T2Space E]
theorem HasDistributionIntegral.unique {μ : Distribution p K E} {g : ℤ_[p] → K} {I₁ I₂ : E}
    (h₁ : HasDistributionIntegral μ g I₁) (h₂ : HasDistributionIntegral μ g I₂) : I₁ = I₂ :=
  tendsto_nhds_unique h₁ h₂

theorem HasDistributionIntegral.distributionIntegral_eq {μ : Distribution p K E} {g : ℤ_[p] → K}
    {I : E} (h : HasDistributionIntegral μ g I) : distributionIntegral μ g = I := h.limUnder_eq

theorem DistributionIntegrable.hasDistributionIntegral {μ : Distribution p K E} {g : ℤ_[p] → K}
    (h : DistributionIntegrable μ g) : HasDistributionIntegral μ g (distributionIntegral μ g) := by
  obtain ⟨_, hI⟩ := h; rwa [hI.distributionIntegral_eq]

@[simp]
theorem distributionIntegral_locallyConstant (μ : Distribution p K E)
    (φ : LocallyConstant ℤ_[p] K) : distributionIntegral μ φ = μ φ :=
  (HasDistributionIntegral.locallyConstant μ φ).distributionIntegral_eq
end T2
end DistributionIntegral

section DistributionIntegralCommSMul
variable {p : ℕ} [Fact p.Prime] {K E : Type*} [CommSemiring K] [AddCommMonoid E] [Module K E]
@[simp]
theorem distributionSum_smul (μ : Distribution p K E) (c : K) (g : ℤ_[p] → K) (N : ℕ) :
    distributionSum μ (fun x ↦ c * g x) N = c • distributionSum μ g N := by
  simp only [distributionSum_def, Finset.smul_sum, ← smul_eq_mul, smul_assoc]

theorem HasDistributionIntegral.smul [TopologicalSpace E] [ContinuousConstSMul K E]
    {μ : Distribution p K E} {g : ℤ_[p] → K} {I : E} (c : K)
    (h : HasDistributionIntegral μ g I) : HasDistributionIntegral μ (fun x ↦ c • g x) (c • I) :=
  (h.const_smul c).congr fun N ↦ by simpa only [smul_eq_mul] using
    (distributionSum_smul μ c g N).symm
end DistributionIntegralCommSMul

/-! ### 5. Bounded $p$-adic distributions and extension to `AbstractMeasure` -/

section BoundedDistribution
variable {p : ℕ} [hp : Fact p.Prime] {K E : Type*}
section Defs
variable [Semiring K] [NormedAddCommGroup E] [Module K E]
/-- A distribution `μ` is **bounded** (a $p$-adic measure) if its coset masses `cosetMass μ a N`
are uniformly bounded in norm across all centers `a : ℕ` and levels `N : ℕ`. -/
def IsBoundedDistribution (μ : Distribution p K E) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ a N : ℕ, ‖cosetMass μ (a : ℤ_[p]) N‖ ≤ M

/-- Definitional unfolding of `PaperLib.PadicInt.IsBoundedDistribution`. -/
theorem isBoundedDistribution_def (μ : Distribution p K E) :
    IsBoundedDistribution μ ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ a N : ℕ, ‖cosetMass μ (a : ℤ_[p]) N‖ ≤ M :=
  Iff.rfl

@[grind =]
theorem isBoundedDistribution_iff (μ : Distribution p K E) :
    IsBoundedDistribution μ ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ a N : ℕ, ‖cosetMass μ (a : ℤ_[p]) N‖ ≤ M :=
  Iff.rfl

/-- Boundedness of a distribution is equivalent to uniform boundedness of `cosetMass μ a N` over
all `a : ℤ_[p]` and `N : ℕ`. -/
theorem isBoundedDistribution_iff_forall_padicInt (μ : Distribution p K E) :
    IsBoundedDistribution μ ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : ℤ_[p]) (N : ℕ), ‖cosetMass μ a N‖ ≤ M := by
  refine ⟨fun ⟨M, hM0, hM⟩ ↦ ⟨M, hM0, fun a N ↦ ?_⟩,
    fun ⟨M, hM0, hM⟩ ↦ ⟨M, hM0, fun a N ↦ hM (a : ℤ_[p]) N⟩⟩
  rw [cosetMass_of_toZModPow_eq μ (a := a) (b := (a.appr N : ℤ_[p]))
    (by rw [map_natCast, ← toZModPow_eq_natCast_appr])]
  exact hM (a.appr N) N
end Defs

section NormBound
variable [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E]
/-- **Ultrametric norm bound for bounded distributions**: if `‖cosetMass μ a N‖ ≤ M` for all
`a, N : ℕ`, then `‖μ φ‖ ≤ M * ‖(φ : C(ℤ_[p], K))‖` for every locally constant `φ`. -/
theorem IsBoundedDistribution.norm_apply_le {μ : Distribution p K E} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ a N : ℕ, ‖cosetMass μ (a : ℤ_[p]) N‖ ≤ M) (φ : LocallyConstant ℤ_[p] K) :
    ‖μ φ‖ ≤ M * ‖(φ : C(ℤ_[p], K))‖ := by
  obtain ⟨N, hN⟩ := PaperLib.LocallyConstant.exists_level_eq_sum_ballCharFn φ
  conv_lhs => rw [hN]
  simp only [map_sum, map_smul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hM0 (norm_nonneg _))
    fun r _ ↦ ?_
  rw [norm_smul]
  calc ‖φ (r : ℤ_[p])‖ * ‖cosetMass μ (r : ℤ_[p]) N‖
      ≤ ‖(φ : C(ℤ_[p], K))‖ * M := mul_le_mul
        ((φ : C(ℤ_[p], K)).norm_coe_le_norm (r : ℤ_[p])) (hM r N) (norm_nonneg _) (norm_nonneg _)
    _ = M * ‖(φ : C(ℤ_[p], K))‖ := mul_comm _ _

/-- Existential norm-bound form of `IsBoundedDistribution.norm_apply_le`. -/
theorem IsBoundedDistribution.exists_norm_apply_le {μ : Distribution p K E}
    (hμ : IsBoundedDistribution μ) :
    ∃ M : ℝ, ∀ φ : LocallyConstant ℤ_[p] K, ‖μ φ‖ ≤ M * ‖(φ : C(ℤ_[p], K))‖ :=
  let ⟨M, hM0, hM⟩ := hμ; ⟨M, norm_apply_le hM0 hM⟩
end NormBound

section Extension
variable [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]
/-- The continuous linear extension `C(ℤ_[p], K) →L[K] E` of a bounded distribution, constructed
via `LinearMap.extendOfNorm` and `LocallyConstant.denseRange_toContinuousMap`. -/
noncomputable def IsBoundedDistribution.toContinuousLinearMap {μ : Distribution p K E}
    (_hμ : IsBoundedDistribution μ) : C(ℤ_[p], K) →L[K] E :=
  μ.extendOfNorm (LocallyConstant.toContinuousMapLinearMap K)

@[simp, grind =]
theorem IsBoundedDistribution.toContinuousLinearMap_locallyConstant {μ : Distribution p K E}
    (hμ : IsBoundedDistribution μ) (φ : LocallyConstant ℤ_[p] K) :
    hμ.toContinuousLinearMap (φ : C(ℤ_[p], K)) = μ φ :=
  LinearMap.extendOfNorm_eq LocallyConstant.denseRange_toContinuousMap hμ.exists_norm_apply_le φ

/-- The operator norm of `hμ.toContinuousLinearMap` is bounded by any uniform coset-mass bound
`M`. -/
theorem IsBoundedDistribution.opNorm_toContinuousLinearMap_le {μ : Distribution p K E}
    (hμ : IsBoundedDistribution μ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ a N : ℕ, ‖cosetMass μ (a : ℤ_[p]) N‖ ≤ M) : ‖hμ.toContinuousLinearMap‖ ≤ M :=
  LinearMap.opNorm_extendOfNorm_le LocallyConstant.denseRange_toContinuousMap hM0
    (IsBoundedDistribution.norm_apply_le hM0 hM)

/-- The `AbstractMeasure` associated with a bounded distribution on `ℤ_[p]`. -/
noncomputable def IsBoundedDistribution.toAbstractMeasure {μ : Distribution p K E}
    (hμ : IsBoundedDistribution μ) : AbstractMeasure ℤ_[p] K E :=
  AbstractMeasure.toCLMEquiv.symm hμ.toContinuousLinearMap

@[simp, grind =]
theorem IsBoundedDistribution.toAbstractMeasure_apply {μ : Distribution p K E}
    (hμ : IsBoundedDistribution μ) (f : C(ℤ_[p], K)) :
    hμ.toAbstractMeasure f = hμ.toContinuousLinearMap f :=
  AbstractMeasure.coe_symm_toCLMEquiv hμ.toContinuousLinearMap f

/-- `hμ.toAbstractMeasure` agrees with `μ` on locally constant test functions. -/
theorem IsBoundedDistribution.toAbstractMeasure_locallyConstant {μ : Distribution p K E}
    (hμ : IsBoundedDistribution μ) (φ : LocallyConstant ℤ_[p] K) :
    hμ.toAbstractMeasure (φ : C(ℤ_[p], K)) = μ φ := by
  rw [hμ.toAbstractMeasure_apply, hμ.toContinuousLinearMap_locallyConstant]

/-- For a bounded distribution `μ`, the Riemann sums of any continuous function `g : C(ℤ_[p], K)`
converge to `hμ.toContinuousLinearMap g`. -/
theorem IsBoundedDistribution.hasDistributionIntegral_continuous {μ : Distribution p K E}
    (hμ : IsBoundedDistribution μ) (g : C(ℤ_[p], K)) :
    HasDistributionIntegral μ g (hμ.toContinuousLinearMap g) := by
  let gN : ℕ → LocallyConstant ℤ_[p] K := fun N ↦
    ∑ i ∈ Finset.range (p ^ N), g (i : ℤ_[p]) • ballCharFn p K (i : ℤ_[p]) N
  have hsum (N : ℕ) : hμ.toContinuousLinearMap (gN N : C(ℤ_[p], K)) = distributionSum μ g N := by
    rw [hμ.toContinuousLinearMap_locallyConstant]; simp only [gN, map_sum, map_smul]; rfl
  have htend : Tendsto (fun N ↦ (gN N : C(ℤ_[p], K))) atTop (𝓝 g) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous g.continuous) (ε / 2) (half_pos hε)
    obtain ⟨N₀, hN₀⟩ := exists_pow_neg_lt p hδ
    refine ⟨N₀, fun N hN ↦ ?_⟩
    refine ((ContinuousMap.dist_le (half_pos hε).le).mpr fun x ↦ ?_).trans_lt (half_lt_self hε)
    change dist (gN N x) (g x) ≤ ε / 2
    rw [show gN N x = g (x.appr N : ℤ_[p]) from
      PaperLib.LocallyConstant.sum_ballCharFn_natCast_eval g N x]
    have hdist : dist (x.appr N : ℤ_[p]) x < δ := by
      rw [dist_comm, dist_eq_norm]; exact (norm_sub_appr_le_of_le x hN).trans_lt hN₀
    exact (huc hdist).le
  exact (hμ.toContinuousLinearMap.continuous.continuousAt.tendsto.comp htend).congr hsum

/-- For a bounded distribution `μ`, `distributionIntegral μ g = hμ.toContinuousLinearMap g` for
every `g : C(ℤ_[p], K)`. -/
theorem IsBoundedDistribution.distributionIntegral_continuous {μ : Distribution p K E}
    (hμ : IsBoundedDistribution μ) (g : C(ℤ_[p], K)) :
    distributionIntegral μ g = hμ.toContinuousLinearMap g :=
  (hμ.hasDistributionIntegral_continuous g).distributionIntegral_eq
end Extension
end BoundedDistribution

/-! ### 6. Concrete `[Nontrivial]` positive and negative witnesses on `ℚ_[3]` -/

section Witnesses

/-- Every Dirac distribution `Distribution.dirac K x` is bounded (by `1`). -/
theorem isBoundedDistribution_dirac (K : Type*) [NormedRing K] [NormOneClass K]
    {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) : IsBoundedDistribution (Distribution.dirac K x) := by
  refine ⟨1, zero_le_one, fun a N ↦ ?_⟩; rw [cosetMass_dirac]; split_ifs <;> simp

/-- Under `[NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]`, the
`AbstractMeasure` associated with `Distribution.dirac K x` is `AbstractMeasure.dirac K x`. -/
theorem toAbstractMeasure_dirac (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    (isBoundedDistribution_dirac K x).toAbstractMeasure = AbstractMeasure.dirac K x := by
  refine AbstractMeasure.ext fun f ↦ ?_
  have heq : (fun φ : LocallyConstant ℤ_[p] K ↦
      (isBoundedDistribution_dirac K x).toAbstractMeasure (φ : C(ℤ_[p], K))) =
      fun φ : LocallyConstant ℤ_[p] K ↦ AbstractMeasure.dirac K x (φ : C(ℤ_[p], K)) := by
    funext φ
    rw [IsBoundedDistribution.toAbstractMeasure_locallyConstant, Distribution.dirac_apply,
      AbstractMeasure.dirac_apply, LocallyConstant.coe_continuousMap]
  exact congrFun (LocallyConstant.denseRange_toContinuousMap.equalizer
    (map_continuous (isBoundedDistribution_dirac K x).toAbstractMeasure)
    (map_continuous (AbstractMeasure.dirac K x)) heq) f

private lemma haarFamily_compat (p : ℕ) [hp : Fact p.Prime] (N : ℕ) (_a : ZMod (p ^ N)) :
    ((p : ℚ_[p]) ^ N)⁻¹ = ∑ _j ∈ Finset.range p, ((p : ℚ_[p]) ^ (N + 1))⁻¹ := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel₀ hp0, one_mul]

/-- The uniform Haar distribution on `ℤ_[p]` with values in `ℚ_[p]`, assigning coset mass
`p ^ (-N)` to every coset of level `N`. -/
noncomputable def haarDistribution (p : ℕ) [Fact p.Prime] : Distribution p ℚ_[p] ℚ_[p] :=
  Distribution.ofCosetFamily (fun N _ ↦ ((p : ℚ_[p]) ^ N)⁻¹) (haarFamily_compat p)

@[simp, grind =]
theorem cosetMass_haarDistribution (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (N : ℕ) :
    cosetMass (haarDistribution p) a N = ((p : ℚ_[p]) ^ N)⁻¹ :=
  cosetMass_ofCosetFamily _ (haarFamily_compat p) a N

/-- The uniform Haar distribution on `ℤ_[p]` is unbounded (`¬ IsBoundedDistribution`), since
`‖cosetMass (haarDistribution p) 0 N‖ = p ^ N → ∞`. -/
theorem not_isBoundedDistribution_haarDistribution (p : ℕ) [hp : Fact p.Prime] :
    ¬ IsBoundedDistribution (haarDistribution p) := by
  rintro ⟨M, -, hM⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt M (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)
  have hle := hM 0 N
  rw [Nat.cast_zero, cosetMass_haarDistribution, norm_inv, norm_pow, Padic.norm_p,
    inv_pow, inv_inv] at hle
  exact hN.not_ge hle

/-- Positive nontrivial witness on `ℚ_[3]`: `Distribution.dirac ℚ_[3] 0` is nonzero and bounded,
and its `AbstractMeasure` extension equals `AbstractMeasure.dirac ℚ_[3] 0`. -/
theorem isBoundedDistribution_dirac_three :
    Distribution.dirac ℚ_[3] (0 : ℤ_[3]) ≠ 0 ∧
      IsBoundedDistribution (Distribution.dirac ℚ_[3] (0 : ℤ_[3])) ∧
      (isBoundedDistribution_dirac ℚ_[3] (0 : ℤ_[3])).toAbstractMeasure =
        AbstractMeasure.dirac ℚ_[3] (0 : ℤ_[3]) := by
  have hne : Distribution.dirac ℚ_[3] (0 : ℤ_[3]) ≠ 0 := fun h ↦ by
    have h1 := DFunLike.congr_fun h (1 : LocallyConstant ℤ_[3] ℚ_[3]); simp at h1
  exact ⟨hne, isBoundedDistribution_dirac ℚ_[3] (0 : ℤ_[3]),
    toAbstractMeasure_dirac ℚ_[3] (0 : ℤ_[3])⟩

/-- Negative nontrivial witness on `ℚ_[3]`: the uniform Haar distribution `haarDistribution 3`
assigning coset mass `((3 : ℚ_[3]) ^ N)⁻¹` is a genuine nonzero `Distribution 3 ℚ_[3] ℚ_[3]`
that is not bounded. -/
theorem not_isBoundedDistribution_haarDistribution_three :
    haarDistribution 3 ≠ 0 ∧
      (∀ (a : ℤ_[3]) (N : ℕ), cosetMass (haarDistribution 3) a N = ((3 : ℚ_[3]) ^ N)⁻¹) ∧
      ¬ IsBoundedDistribution (haarDistribution 3) := by
  have hne : haarDistribution 3 ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun μ ↦ cosetMass μ (0 : ℤ_[3]) 0) h; simp at h1
  exact ⟨hne, cosetMass_haarDistribution 3, not_isBoundedDistribution_haarDistribution 3⟩

end Witnesses

end PaperLib.PadicInt
