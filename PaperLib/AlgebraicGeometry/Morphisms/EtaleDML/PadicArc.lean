module

public import PaperLib.AlgebraicGeometry.Endomorphism.DynamicalMordellLang
public import PaperLib.NumberTheory.Padics.ScaledSeries

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.RingTheory.PowerSeries.Weierstrass.Strassmann
import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries

/-!
# Poonen's $p$-adic Interpolation of Iterates and Strassmann Dichotomy

This module develops composition of scaled $p$-adic power series, Poonen's $p$-adic interpolation
of iterates, and the resulting Dynamical Mordell–Lang finiteness theorem for $4$-scaled $p$-adic
endomorphisms (`PaperLib.EtaleDML.isFiniteUnionArithProg_of_scaled_endomorphism`).

For a $4$-scaled $p$-adic endomorphism $G(Y) = p^4 B Y + O(p^7, Y^2)$ with
$B \in \mathrm{GL}_d(\mathbb{Z}_p)$ and $G(0) \equiv 0 \pmod{p^7}$, passing to an iterate
$G^{\circ q}$ with $B^q \equiv I_d \pmod{p^3}$ produces a $1$-scaled map congruent to the
identity modulo $p^2$. Poonen's finite-difference expansion yields Mahler-type restricted
interpolation series $\Theta_\phi \in \mathbb{Q}_p\langle t \rangle$, and Strassmann's theorem
implies that the simultaneous vanishing locus of any finite family of scaled series along the
orbit of $0$ is a finite union of arithmetic progressions.

## Main definitions

* `PaperLib.EtaleDML.HasSmallConst`, `PaperLib.EtaleDML.scaledCompose`,
  `PaperLib.EtaleDML.scaledMap`.

## Main results

* `PaperLib.EtaleDML.isFiniteUnionArithProg_of_scaled_endomorphism`

## References

* J. P. Bell, D. Ghioca, and T. J. Tucker, *The dynamical Mordell-Lang problem for étale maps*,
  Amer. J. Math. **132** (2010), no. 6, 1655–1675, `doi:10.1353/ajm.2010.a404144`.
* B. Poonen, *$p$-adic interpolation of iterates*, Bull. Lond. Math. Soc. **46** (2014), no. 3,
  525–527, `doi:10.1112/blms/bdu009`.
* R. Strassmann, *Über den Wertevorrat von Potenzreihen im Gebiet der $p$-adischen Zahlen*,
  J. Reine Angew. Math. **159** (1928), 13–28, `doi:10.1515/crll.1928.159.13`.
-/

public section

open Filter Topology
open scoped Matrix BigOperators

namespace PaperLib.EtaleDML
open PaperLib.NumberTheory.Padics.ScaledSeries
/-! ### 4. Composition of scaled maps and Poonen–Strassmann interpolation -/

section PoonenInterpolation
variable {p : ℕ} [hp : Fact p.Prime] {d : ℕ}

/-- Helper: a `4`-scaled tuple `G` has **small constant term** if `p ^ 7 ∣ constantCoeff (G i)`
for every `i`. -/
def HasSmallConst (G : Fin d → MvPowerSeries (Fin d) ℤ_[p]) : Prop :=
  ∀ i, ((p : ℤ_[p]) ^ 7) ∣ MvPowerSeries.constantCoeff (G i)

/-- Unfolding lemma for `HasSmallConst`. -/
theorem hasSmallConst_iff (G : Fin d → MvPowerSeries (Fin d) ℤ_[p]) :
    HasSmallConst G ↔ ∀ i, ((p : ℤ_[p]) ^ 7) ∣ MvPowerSeries.constantCoeff (G i) := Iff.rfl

/-- The zero power-series tuple trivially has small constant term. -/
@[simp]
theorem hasSmallConst_zero : HasSmallConst (0 : Fin d → MvPowerSeries (Fin d) ℤ_[p]) :=
  fun _ ↦ by simp

/-- Exact quotient of a `ℤ_[p]` element by `p ^ k`, returning `0` if not divisible. -/
private noncomputable def divPowP (k : ℕ) (x : ℤ_[p]) : ℤ_[p] := by
  classical
  exact if h : ((p : ℤ_[p]) ^ k) ∣ x then h.choose else 0

private lemma mul_divPowP {k : ℕ} {x : ℤ_[p]} (h : ((p : ℤ_[p]) ^ k) ∣ x) :
    (p : ℤ_[p]) ^ k * divPowP k x = x := by
  simp only [divPowP, h, ↓reduceDIte]
  exact h.choose_spec.symm

private lemma divPowP_mul_left (k : ℕ) (y : ℤ_[p]) :
    divPowP k ((p : ℤ_[p]) ^ k * y) = y := by
  have h : ((p : ℤ_[p]) ^ k) ∣ ((p : ℤ_[p]) ^ k * y) := dvd_mul_right _ _
  have hp0 : ((p : ℤ_[p]) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  exact mul_left_cancel₀ hp0 (mul_divPowP h)

private lemma divPowP_eq_of_eq {k : ℕ} {x y : ℤ_[p]} (h : x = (p : ℤ_[p]) ^ k * y) :
    divPowP k x = y := by
  rw [h, divPowP_mul_left]

/-- Divisibility of every monomial coefficient of a product of `s`-scaled series with
`p ^ s ∣ constantCoeff`: the `μ`-th coefficient is divisible by `p ^ (s * max k |μ|)`. -/
private lemma pow_dvd_coeff_prod_scaled {ι : Type*} {s : ℕ} (t : Finset ι)
    (G : ι → MvPowerSeries (Fin d) ℤ_[p])
    (hG : ∀ a ∈ t, IsScaledSeries s (G a))
    (hG0 : ∀ a ∈ t, ((p : ℤ_[p]) ^ s) ∣ MvPowerSeries.constantCoeff (G a)) :
    ∀ μ : Fin d →₀ ℕ,
      ((p : ℤ_[p]) ^ (s * max t.card (multiDeg μ))) ∣
        MvPowerSeries.coeff μ (∏ a ∈ t, G a) := by
  classical
  induction t using Finset.induction with
  | empty =>
    intro μ
    by_cases hμ : μ = 0
    · subst hμ; simp
    · rw [Finset.prod_empty, MvPowerSeries.coeff_one,
        ite_eq_right_iff.mpr fun h ↦ absurd h hμ]
      exact dvd_zero _
  | @insert a t ha ih =>
    intro μ
    rw [Finset.prod_insert ha, MvPowerSeries.coeff_mul]
    refine Finset.dvd_sum fun x hx ↦ ?_
    have hadd := Finset.mem_antidiagonal.mp hx
    have hdeg_add : multiDeg x.1 + multiDeg x.2 = multiDeg μ := by rw [← multiDeg_add, hadd]
    have h1 : ((p : ℤ_[p]) ^ (s * max 1 (multiDeg x.1))) ∣ MvPowerSeries.coeff x.1 (G a) := by
      by_cases hx1 : x.1 = 0
      · rw [hx1]
        simpa [MvPowerSeries.coeff_zero_eq_constantCoeff] using hG0 a (Finset.mem_insert_self a t)
      · have hpos : 1 ≤ multiDeg x.1 :=
          Nat.pos_of_ne_zero fun h ↦ hx1 (eq_zero_of_multiDeg_eq_zero h)
        rw [max_eq_right hpos]
        exact (isScaledSeries_def _ _).mp (hG a (Finset.mem_insert_self a t)) x.1
    have h2 : ((p : ℤ_[p]) ^ (s * max t.card (multiDeg x.2))) ∣
        MvPowerSeries.coeff x.2 (∏ b ∈ t, G b) :=
      ih (fun b hb ↦ hG b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hG0 b (Finset.mem_insert_of_mem hb)) x.2
    have hcard : (insert a t).card = t.card + 1 := Finset.card_insert_of_notMem ha
    have hle : max (insert a t).card (multiDeg μ) ≤
        max 1 (multiDeg x.1) + max t.card (multiDeg x.2) := by rw [hcard]; omega
    have hmul : s * max (insert a t).card (multiDeg μ) ≤
        s * max 1 (multiDeg x.1) + s * max t.card (multiDeg x.2) := by
      rw [← mul_add]; exact Nat.mul_le_mul_left s hle
    exact (pow_dvd_pow (p : ℤ_[p]) hmul).trans (by rw [pow_add]; exact mul_dvd_mul h1 h2)

private lemma pow_dvd_coeff_finsupp_prod_scaled {s : ℕ}
    (G : Fin d → MvPowerSeries (Fin d) ℤ_[p])
    (hG : ∀ i, IsScaledSeries s (G i))
    (hG0 : ∀ i, ((p : ℤ_[p]) ^ s) ∣ MvPowerSeries.constantCoeff (G i))
    (ν μ : Fin d →₀ ℕ) :
    ((p : ℤ_[p]) ^ (s * max (multiDeg ν) (multiDeg μ))) ∣
      MvPowerSeries.coeff μ (ν.prod fun i k ↦ G i ^ k) := by
  classical
  have hpow : ∀ (i : Fin d) (k : ℕ) (η : Fin d →₀ ℕ),
      ((p : ℤ_[p]) ^ (s * max k (multiDeg η))) ∣ MvPowerSeries.coeff η (G i ^ k) := by
    intro i k η
    have h := pow_dvd_coeff_prod_scaled (Finset.univ : Finset (Fin k)) (fun _ ↦ G i)
      (fun _ _ ↦ hG i) (fun _ _ ↦ hG0 i) η
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  have hfin : ∀ (t : Finset (Fin d)) (η : Fin d →₀ ℕ),
      ((p : ℤ_[p]) ^ (s * max (∑ i ∈ t, ν i) (multiDeg η))) ∣
        MvPowerSeries.coeff η (∏ i ∈ t, G i ^ ν i) := by
    intro t
    induction t using Finset.induction with
    | empty =>
      intro η; by_cases hη : η = 0
      · subst hη; simp
      · rw [Finset.prod_empty, MvPowerSeries.coeff_one,
          ite_eq_right_iff.mpr fun h ↦ absurd h hη]
        exact dvd_zero _
    | @insert a t ha ih =>
      intro η
      rw [Finset.prod_insert ha, MvPowerSeries.coeff_mul, Finset.sum_insert ha]
      refine Finset.dvd_sum fun x hx ↦ ?_
      have hadd := Finset.mem_antidiagonal.mp hx
      have hdeg_add : multiDeg x.1 + multiDeg x.2 = multiDeg η := by rw [← multiDeg_add, hadd]
      have h1 := hpow a (ν a) x.1
      have h2 := ih x.2
      have hle : max (ν a + ∑ i ∈ t, ν i) (multiDeg η) ≤
          max (ν a) (multiDeg x.1) + max (∑ i ∈ t, ν i) (multiDeg x.2) := by omega
      have hmul : s * max (ν a + ∑ i ∈ t, ν i) (multiDeg η) ≤
          s * max (ν a) (multiDeg x.1) + s * max (∑ i ∈ t, ν i) (multiDeg x.2) := by
        rw [← mul_add]; exact Nat.mul_le_mul_left s hle
      exact (pow_dvd_pow (p : ℤ_[p]) hmul).trans (by rw [pow_add]; exact mul_dvd_mul h1 h2)
  rw [Finsupp.prod, show multiDeg ν = ∑ i ∈ ν.support, ν i from multiDeg_def ν]
  exact hfin ν.support μ

/-- Pullback composition `(scaledCompose s G φ)(Y) = φ(p⁻ˢ G(Y))` for `s`-scaled `φ` and `G`
with `p ^ s ∣ G(0)`. -/
noncomputable def scaledCompose (s : ℕ) (G : Fin d → MvPowerSeries (Fin d) ℤ_[p])
    (φ : MvPowerSeries (Fin d) ℤ_[p]) : MvPowerSeries (Fin d) ℤ_[p] :=
  fun μ ↦ ∑' ν : Fin d →₀ ℕ,
    divPowP (s * multiDeg ν) (MvPowerSeries.coeff ν φ) *
      MvPowerSeries.coeff μ (ν.prod fun i k ↦ G i ^ k)

private lemma summable_scaledCompose_term {s : ℕ} (hs : 1 ≤ s)
    (G : Fin d → MvPowerSeries (Fin d) ℤ_[p])
    (hG : ∀ i, IsScaledSeries s (G i))
    (hG0 : ∀ i, ((p : ℤ_[p]) ^ s) ∣ MvPowerSeries.constantCoeff (G i))
    (φ : MvPowerSeries (Fin d) ℤ_[p]) (μ : Fin d →₀ ℕ) :
    Summable fun ν : Fin d →₀ ℕ ↦
      divPowP (s * multiDeg ν) (MvPowerSeries.coeff ν φ) *
        MvPowerSeries.coeff μ (ν.prod fun i k ↦ G i ^ k) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    tendsto_zero_iff_norm_tendsto_zero, tendsto_order]
  refine ⟨fun b hb ↦ .of_forall fun _ ↦ hb.trans_le (norm_nonneg _), fun ε hε ↦ ?_⟩
  have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have h0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hlt1
  rw [eventually_cofinite]
  refine (finite_multiDeg_le (σ := Fin d) N).subset fun ν hν ↦ ?_
  change multiDeg ν ≤ N
  by_contra hgt; push Not at hgt; apply hν
  have hdvd := pow_dvd_coeff_finsupp_prod_scaled G hG hG0 ν μ
  have hle : ‖divPowP (s * multiDeg ν) (MvPowerSeries.coeff ν φ) *
      MvPowerSeries.coeff μ (ν.prod fun i k ↦ G i ^ k)‖ ≤
      ((p : ℝ)⁻¹) ^ (s * max (multiDeg ν) (multiDeg μ)) := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans
      (norm_padicInt_pow_le hdvd)
  have hNle : N ≤ s * max (multiDeg ν) (multiDeg μ) := by
    have h1 : N < multiDeg ν := hgt
    have h2 : multiDeg ν ≤ max (multiDeg ν) (multiDeg μ) := le_max_left _ _
    exact (Nat.le_of_lt h1).trans (h2.trans (Nat.le_mul_of_pos_left _ hs))
  exact (hle.trans (pow_le_pow_of_le_one h0 hlt1.le hNle)).trans_lt hN

theorem isScaledSeries_scaledCompose {s : ℕ} (hs : 1 ≤ s)
    (G : Fin d → MvPowerSeries (Fin d) ℤ_[p])
    (hG : ∀ i, IsScaledSeries s (G i))
    (hG0 : ∀ i, ((p : ℤ_[p]) ^ s) ∣ MvPowerSeries.constantCoeff (G i))
    (φ : MvPowerSeries (Fin d) ℤ_[p]) :
    IsScaledSeries s (scaledCompose s G φ) := by
  rw [isScaledSeries_def]
  intro μ
  refine pow_dvd_tsum (summable_scaledCompose_term hs G hG hG0 φ μ) fun ν ↦ ?_
  refine dvd_mul_of_dvd_right ?_ _
  exact (pow_dvd_pow (p : ℤ_[p]) (Nat.mul_le_mul_left s (le_max_right _ _))).trans
    (pow_dvd_coeff_finsupp_prod_scaled G hG hG0 ν μ)

/-- Pointwise evaluation map `u ↦ p⁻ˢ G(u)` on `Fin d → ℤ_[p]`. -/
noncomputable def scaledMap (s : ℕ) (G : Fin d → MvPowerSeries (Fin d) ℤ_[p])
    (u : Fin d → ℤ_[p]) : Fin d → ℤ_[p] :=
  fun i ↦ divPowP s (evalScaled (G i) u)

theorem pow_mul_scaledMap {s : ℕ} (hs : 1 ≤ s) {G : Fin d → MvPowerSeries (Fin d) ℤ_[p]}
    (hG : ∀ i, IsScaledSeries s (G i))
    (hG0 : ∀ i, ((p : ℤ_[p]) ^ s) ∣ MvPowerSeries.constantCoeff (G i))
    (u : Fin d → ℤ_[p]) (i : Fin d) :
    (p : ℤ_[p]) ^ s * scaledMap s G u i = evalScaled (G i) u := by
  have hdvd : ((p : ℤ_[p]) ^ s) ∣ evalScaled (G i) u := by
    have h1 := dvd_evalScaled_sub_constantCoeff hs (hG i) u
    simpa using dvd_add h1 (hG0 i)
  exact mul_divPowP hdvd

theorem evalScaled_scaledCompose {s : ℕ} (hs : 1 ≤ s)
    {G : Fin d → MvPowerSeries (Fin d) ℤ_[p]}
    (hG : ∀ i, IsScaledSeries s (G i))
    (hG0 : ∀ i, ((p : ℤ_[p]) ^ s) ∣ MvPowerSeries.constantCoeff (G i))
    {φ : MvPowerSeries (Fin d) ℤ_[p]} (hφ : IsScaledSeries s φ)
    (u : Fin d → ℤ_[p]) :
    evalScaled (scaledCompose s G φ) u = evalScaled φ (scaledMap s G u) := by
  let f : (Fin d →₀ ℕ) → (Fin d →₀ ℕ) → ℤ_[p] := fun ν μ ↦
    divPowP (s * multiDeg ν) (MvPowerSeries.coeff ν φ) *
      MvPowerSeries.coeff μ (ν.prod fun i k ↦ G i ^ k) *
        (μ.prod fun i k ↦ u i ^ k)
  have hF_sum : Summable (Function.uncurry f) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
      tendsto_zero_iff_norm_tendsto_zero, tendsto_order]
    refine ⟨fun b hb ↦ .of_forall fun _ ↦ hb.trans_le (norm_nonneg _), fun ε hε ↦ ?_⟩
    have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    have h0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hlt1
    rw [eventually_cofinite]
    refine ((finite_multiDeg_le (σ := Fin d) N).prod (finite_multiDeg_le (σ := Fin d) N)).subset ?_
    intro x hx; by_contra hnot; apply hx
    simp only [Set.mem_prod, Set.mem_ofPred_eq, not_and_or, not_le] at hnot
    have hmax : N < max (multiDeg x.1) (multiDeg x.2) := by omega
    have hle : ‖Function.uncurry f x‖ ≤
        ((p : ℝ)⁻¹) ^ (s * max (multiDeg x.1) (multiDeg x.2)) := by
      simp only [Function.uncurry, f, norm_mul]
      calc ‖divPowP (s * multiDeg x.1) (MvPowerSeries.coeff x.1 φ)‖ *
            ‖MvPowerSeries.coeff x.2 (x.1.prod fun i k ↦ G i ^ k)‖ *
            ‖x.2.prod fun i k ↦ u i ^ k‖
          ≤ 1 * ((p : ℝ)⁻¹) ^ (s * max (multiDeg x.1) (multiDeg x.2)) * 1 := by
            gcongr
            · exact PadicInt.norm_le_one _
            · exact norm_padicInt_pow_le (pow_dvd_coeff_finsupp_prod_scaled G hG hG0 x.1 x.2)
            · exact PadicInt.norm_le_one _
        _ = ((p : ℝ)⁻¹) ^ (s * max (multiDeg x.1) (multiDeg x.2)) := by ring
    have hNle : N ≤ s * max (multiDeg x.1) (multiDeg x.2) :=
      (Nat.le_of_lt hmax).trans (Nat.le_mul_of_pos_left _ hs)
    exact (hle.trans (pow_le_pow_of_le_one h0 hlt1.le hNle)).trans_lt hN
  have h1 : evalScaled (scaledCompose s G φ) u = ∑' μ, ∑' ν, f ν μ := by
    rw [evalScaled_def]
    congr 1; funext μ
    change (∑' ν, _) * _ = _
    exact ((summable_scaledCompose_term hs G hG hG0 φ μ).tsum_mul_right _).symm
  have h2 : evalScaled φ (scaledMap s G u) = ∑' ν, ∑' μ, f ν μ := by
    rw [evalScaled_def]
    congr 1; funext ν
    have hprod_sc : IsScaledSeries s (ν.prod fun i k ↦ G i ^ k) := by
      unfold Finsupp.prod
      induction ν.support using Finset.induction with
      | empty => simpa using isScaledSeries_one (p := p) (σ := Fin d) (s := s)
      | @insert a t ha iht => rw [Finset.prod_insert ha]; exact ((hG a).pow _).mul iht
    have hprod_eq : MvPowerSeries.coeff ν φ * (ν.prod fun i k ↦ scaledMap s G u i ^ k) =
        divPowP (s * multiDeg ν) (MvPowerSeries.coeff ν φ) *
          evalScaled (ν.prod fun i k ↦ G i ^ k) u := by
      have heval_prod : evalScaled (ν.prod fun i k ↦ G i ^ k) u =
          ν.prod fun i k ↦ evalScaled (G i) u ^ k := by
        unfold Finsupp.prod
        induction ν.support using Finset.induction with
        | empty => simp [evalScaled_one]
        | @insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, evalScaled_mul hs ((hG a).pow _),
            evalScaled_pow hs (hG a), ih]
          clear ih ha
          induction t using Finset.induction with
          | empty => simpa using isScaledSeries_one (p := p) (σ := Fin d) (s := s)
          | @insert b t' hb iht => rw [Finset.prod_insert hb]; exact ((hG b).pow _).mul iht
      rw [heval_prod]
      have hpull : (ν.prod fun i k ↦ evalScaled (G i) u ^ k) =
          (p : ℤ_[p]) ^ (s * multiDeg ν) * (ν.prod fun i k ↦ scaledMap s G u i ^ k) := by
        have hstep : ∀ (i : Fin d) (k : ℕ),
            evalScaled (G i) u ^ k = ((p : ℤ_[p]) ^ s) ^ k * scaledMap s G u i ^ k :=
          fun i k ↦ by rw [← mul_pow, pow_mul_scaledMap hs hG hG0]
        simp only [Finsupp.prod, multiDeg_def, Finsupp.sum]
        simp_rw [hstep, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
          ← Finset.mul_sum]
      rw [hpull, ← mul_assoc, mul_comm (divPowP _ _),
        mul_divPowP ((isScaledSeries_def _ _).mp hφ ν)]
    rw [hprod_eq, evalScaled_def, ← (summable_evalScaled_term hs hprod_sc u).tsum_mul_left]
    congr 1; funext μ; simp [f, mul_assoc]
  rw [h1, h2]
  exact @Summable.tsum_comm' _ _ _ _ _ _ _ f hF_sum (fun _ ↦ hF_sum.prod_factor _)
    (fun _ ↦ hF_sum.prod_symm.prod_factor _)

private theorem scaledCompose_add {s : ℕ} (hs : 1 ≤ s)
    {G : Fin d → MvPowerSeries (Fin d) ℤ_[p]}
    (hG : ∀ i, IsScaledSeries s (G i))
    (hG0 : ∀ i, ((p : ℤ_[p]) ^ s) ∣ MvPowerSeries.constantCoeff (G i))
    {φ ψ : MvPowerSeries (Fin d) ℤ_[p]}
    (hφ : IsScaledSeries s φ) (hψ : IsScaledSeries s ψ) :
    scaledCompose s G (φ + ψ) = scaledCompose s G φ + scaledCompose s G ψ := by
  refine MvPowerSeries.ext fun μ ↦ ?_
  rw [map_add]
  change (∑' ν : Fin d →₀ ℕ,
      divPowP (s * multiDeg ν) (MvPowerSeries.coeff ν (φ + ψ)) *
        MvPowerSeries.coeff μ (ν.prod fun i k ↦ G i ^ k)) =
    (∑' ν : Fin d →₀ ℕ,
      divPowP (s * multiDeg ν) (MvPowerSeries.coeff ν φ) *
        MvPowerSeries.coeff μ (ν.prod fun i k ↦ G i ^ k)) +
    (∑' ν : Fin d →₀ ℕ,
      divPowP (s * multiDeg ν) (MvPowerSeries.coeff ν ψ) *
        MvPowerSeries.coeff μ (ν.prod fun i k ↦ G i ^ k))
  rw [← (summable_scaledCompose_term hs G hG hG0 φ μ).tsum_add
    (summable_scaledCompose_term hs G hG hG0 ψ μ)]
  congr 1; funext ν
  rw [map_add, ← add_mul]; congr 1
  refine divPowP_eq_of_eq ?_
  rw [mul_add, mul_divPowP ((isScaledSeries_def _ _).mp hφ ν),
    mul_divPowP ((isScaledSeries_def _ _).mp hψ ν)]

private theorem scaledCompose_smul {s : ℕ} (hs : 1 ≤ s)
    {G : Fin d → MvPowerSeries (Fin d) ℤ_[p]}
    (hG : ∀ i, IsScaledSeries s (G i))
    (hG0 : ∀ i, ((p : ℤ_[p]) ^ s) ∣ MvPowerSeries.constantCoeff (G i))
    (c : ℤ_[p]) {φ : MvPowerSeries (Fin d) ℤ_[p]} (hφ : IsScaledSeries s φ) :
    scaledCompose s G (c • φ) = c • scaledCompose s G φ := by
  refine MvPowerSeries.ext fun μ ↦ ?_
  rw [map_smul, smul_eq_mul]
  change (∑' ν : Fin d →₀ ℕ,
      divPowP (s * multiDeg ν) (MvPowerSeries.coeff ν (c • φ)) *
        MvPowerSeries.coeff μ (ν.prod fun i k ↦ G i ^ k)) =
    c * ∑' ν : Fin d →₀ ℕ,
      divPowP (s * multiDeg ν) (MvPowerSeries.coeff ν φ) *
        MvPowerSeries.coeff μ (ν.prod fun i k ↦ G i ^ k)
  rw [← (summable_scaledCompose_term hs G hG hG0 φ μ).tsum_mul_left c]
  congr 1; funext ν
  rw [map_smul, smul_eq_mul, ← mul_assoc]; congr 1
  refine divPowP_eq_of_eq ?_
  rw [← mul_assoc, mul_comm ((p : ℤ_[p]) ^ _), mul_assoc,
    mul_divPowP ((isScaledSeries_def _ _).mp hφ ν)]

/-- Key congruence for Poonen's finite-difference method at scaling `s = 1`:
if `G i = p * X i + p^2 • D i` with `D i` `1`-scaled, then
`scaledCompose 1 G φ - φ = p^2 • ψ` for a `1`-scaled series `ψ`. -/
private theorem exists_p2_smul_scaledCompose_sub
    {G : Fin d → MvPowerSeries (Fin d) ℤ_[p]}
    (hG_form : ∀ i, ∃ D : MvPowerSeries (Fin d) ℤ_[p],
      IsScaledSeries 1 D ∧
      G i = MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i + ((p : ℤ_[p]) ^ 2) • D)
    {φ : MvPowerSeries (Fin d) ℤ_[p]} (hφ : IsScaledSeries 1 φ) :
    ∃ ψ : MvPowerSeries (Fin d) ℤ_[p],
      IsScaledSeries 1 ψ ∧ scaledCompose 1 G φ - φ = ((p : ℤ_[p]) ^ 2) • ψ := by
  classical
  choose D hD hG_eq using hG_form
  have hG : ∀ i, IsScaledSeries 1 (G i) := fun i ↦ by
    rw [hG_eq i]
    have hX : IsScaledSeries 1 (MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i) := by
      simpa using isScaledSeries_pow_mul_X (p := p) (σ := Fin d) (s := 1) i
    exact hX.add ((hD i).smul _)
  have hG0 : ∀ i, ((p : ℤ_[p]) ^ 1) ∣ MvPowerSeries.constantCoeff (G i) := fun i ↦ by
    rw [hG_eq i, ← MvPowerSeries.coeff_zero_eq_constantCoeff, map_add, map_smul, smul_eq_mul,
      MvPowerSeries.coeff_zero_eq_constantCoeff, map_mul, MvPowerSeries.constantCoeff_X, mul_zero,
      zero_add, pow_one]
    exact (dvd_pow_self (p : ℤ_[p]) (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _)
  have hdiff_pow : ∀ (ν μ : Fin d →₀ ℕ),
      ((p : ℤ_[p]) ^ (2 + multiDeg μ)) ∣
        MvPowerSeries.coeff μ ((ν.prod fun i k ↦ G i ^ k) -
          (ν.prod fun i k ↦ (MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i) ^ k)) := by
    intro ν
    have hprod_sub : ∀ (A B : ℕ → MvPowerSeries (Fin d) ℤ_[p]) (n : ℕ),
        (∀ j < n, IsScaledSeries 1 (A j)) → (∀ j < n, IsScaledSeries 1 (B j)) →
        ∀ μ, ((p : ℤ_[p]) ^ (2 + multiDeg μ)) ∣
          MvPowerSeries.coeff μ ((∏ j ∈ Finset.range n, (A j + ((p : ℤ_[p]) ^ 2) • B j)) -
            ∏ j ∈ Finset.range n, A j) := by
      intro A B n
      induction n with
      | zero => intro _ _ μ; simp
      | succ n ih =>
        intro hA hB μ
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        set P1 := ∏ j ∈ Finset.range n, (A j + ((p : ℤ_[p]) ^ 2) • B j)
        set P2 := ∏ j ∈ Finset.range n, A j
        have hsplit : P1 * (A n + ((p : ℤ_[p]) ^ 2) • B n) - P2 * A n =
            (P1 - P2) * A n + ((p : ℤ_[p]) ^ 2) • (P1 * B n) := by
          rw [mul_add, Algebra.mul_smul_comm]; ring
        rw [hsplit, map_add, map_smul, smul_eq_mul]
        refine dvd_add ?_ ?_
        · rw [MvPowerSeries.coeff_mul]
          refine Finset.dvd_sum fun x hx ↦ ?_
          have hadd := Finset.mem_antidiagonal.mp hx
          have h1 := ih (fun j hj ↦ hA j (Nat.lt_succ_of_lt hj))
            (fun j hj ↦ hB j (Nat.lt_succ_of_lt hj)) x.1
          have h2 : ((p : ℤ_[p]) ^ multiDeg x.2) ∣ MvPowerSeries.coeff x.2 (A n) := by
            simpa using (isScaledSeries_def _ _).mp (hA n (Nat.lt_succ_self n)) x.2
          have hpow : 2 + multiDeg μ = (2 + multiDeg x.1) + multiDeg x.2 := by
            rw [← hadd, multiDeg_add]; ring
          rw [hpow, pow_add]
          exact mul_dvd_mul h1 h2
        · have hP1 : IsScaledSeries 1 P1 := by
            clear ih hsplit
            change IsScaledSeries 1 (∏ j ∈ Finset.range n, (A j + ((p : ℤ_[p]) ^ 2) • B j))
            induction n with
            | zero => simpa using isScaledSeries_one (p := p) (σ := Fin d) (s := 1)
            | succ k ihk =>
              rw [Finset.prod_range_succ]
              exact (ihk (fun j hj ↦ hA j (Nat.lt_succ_of_lt hj))
                (fun j hj ↦ hB j (Nat.lt_succ_of_lt hj))).mul
                ((hA k (by omega)).add ((hB k (by omega)).smul _))
          rw [pow_add]
          exact mul_dvd_mul dvd_rfl
            (by simpa using (isScaledSeries_def _ _).mp (hP1.mul (hB n (Nat.lt_succ_self n))) μ)
    have hpow_sub : ∀ (i : Fin d) (k : ℕ) (μ : Fin d →₀ ℕ),
        ((p : ℤ_[p]) ^ (2 + multiDeg μ)) ∣
          MvPowerSeries.coeff μ
            (G i ^ k - (MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i) ^ k) := by
      intro i k μ
      have hX : IsScaledSeries 1 (MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i) := by
        simpa using isScaledSeries_pow_mul_X (p := p) (σ := Fin d) (s := 1) i
      have h := hprod_sub (fun _ ↦ MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i)
        (fun _ ↦ D i) k (fun _ _ ↦ hX) (fun _ _ ↦ hD i) μ
      simpa [Finset.prod_const, Finset.card_range, hG_eq i] using h
    have hfin : ∀ (t : Finset (Fin d)) (μ : Fin d →₀ ℕ),
        ((p : ℤ_[p]) ^ (2 + multiDeg μ)) ∣
          MvPowerSeries.coeff μ ((∏ i ∈ t, G i ^ ν i) -
            ∏ i ∈ t, (MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i) ^ ν i) := by
      intro t
      induction t using Finset.induction with
      | empty => intro μ; simp
      | @insert a t ha ih =>
        intro μ
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        set A1 := G a ^ ν a
        set A2 := (MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X a) ^ ν a
        set B1 := ∏ i ∈ t, G i ^ ν i
        set B2 := ∏ i ∈ t, (MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i) ^ ν i
        have hsplit : A1 * B1 - A2 * B2 = (A1 - A2) * B1 + A2 * (B1 - B2) := by ring
        have hB1 : IsScaledSeries 1 B1 := by
          clear ih hsplit ha
          change IsScaledSeries 1 (∏ i ∈ t, G i ^ ν i)
          induction t using Finset.induction with
          | empty => simpa using isScaledSeries_one (p := p) (σ := Fin d) (s := 1)
          | @insert b t' hb iht => rw [Finset.prod_insert hb]; exact ((hG b).pow _).mul iht
        have hA2 : IsScaledSeries 1 A2 :=
          (by simpa using isScaledSeries_pow_mul_X (p := p) (σ := Fin d) (s := 1) a :
            IsScaledSeries 1 _).pow _
        rw [hsplit, map_add]
        refine dvd_add ?_ ?_
        · rw [MvPowerSeries.coeff_mul]
          refine Finset.dvd_sum fun x hx ↦ ?_
          have hadd := Finset.mem_antidiagonal.mp hx
          have hpow : 2 + multiDeg μ = (2 + multiDeg x.1) + multiDeg x.2 := by
            rw [← hadd, multiDeg_add]; ring
          rw [hpow, pow_add]
          exact mul_dvd_mul (hpow_sub a (ν a) x.1)
            (by simpa using (isScaledSeries_def _ _).mp hB1 x.2)
        · rw [MvPowerSeries.coeff_mul]
          refine Finset.dvd_sum fun x hx ↦ ?_
          have hadd := Finset.mem_antidiagonal.mp hx
          have hpow : 2 + multiDeg μ = multiDeg x.1 + (2 + multiDeg x.2) := by
            rw [← hadd, multiDeg_add]; ring
          rw [hpow, pow_add]
          exact mul_dvd_mul (by simpa using (isScaledSeries_def _ _).mp hA2 x.1) (ih x.2)
    exact hfin ν.support
  have hcoeff_id : ∀ μ : Fin d →₀ ℕ,
      MvPowerSeries.coeff μ φ =
        ∑' ν : Fin d →₀ ℕ, divPowP (1 * multiDeg ν) (MvPowerSeries.coeff ν φ) *
          MvPowerSeries.coeff μ (ν.prod fun i k ↦
            (MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i) ^ k) := by
    intro μ
    have hprod_eq : ∀ ν : Fin d →₀ ℕ,
        (ν.prod fun i k ↦ (MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i) ^ k) =
          MvPowerSeries.monomial ν ((p : ℤ_[p]) ^ multiDeg ν) := by
      intro ν
      have h1 : ∀ (i : Fin d) (k : ℕ),
          (MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i) ^ k =
            MvPowerSeries.monomial (Finsupp.single i k) ((p : ℤ_[p]) ^ k) := by
        intro i k
        refine MvPowerSeries.ext fun η ↦ ?_
        rw [mul_pow, ← map_pow, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow,
          MvPowerSeries.coeff_monomial]
        split_ifs <;> simp
      simp only [Finsupp.prod, multiDeg_def, Finsupp.sum]
      simp_rw [h1]
      have hfin : ∀ t : Finset (Fin d),
          (∏ i ∈ t, MvPowerSeries.monomial (Finsupp.single i (ν i)) ((p : ℤ_[p]) ^ ν i)) =
            MvPowerSeries.monomial (∑ i ∈ t, Finsupp.single i (ν i))
              ((p : ℤ_[p]) ^ ∑ i ∈ t, ν i) := by
        intro t; induction t using Finset.induction with
        | empty => simp [MvPowerSeries.monomial_zero_eq_C]
        | @insert a t ha ih =>
          rw [Finset.prod_insert ha, ih, MvPowerSeries.monomial_mul_monomial, Finset.sum_insert ha,
            Finset.sum_insert ha, pow_add]
      have hsum : ∑ i ∈ ν.support, Finsupp.single i (ν i) = ν := by
        ext j
        rw [Finset.sum_apply']
        by_cases hj : j ∈ ν.support
        · rw [Finset.sum_eq_single j (fun b _ hbj ↦ Finsupp.single_eq_of_ne hbj.symm)
            (fun h ↦ absurd hj h), Finsupp.single_eq_same]
        · rw [Finset.sum_eq_zero fun b hb ↦ Finsupp.single_eq_of_ne fun h ↦ hj (by rwa [h]),
            Finsupp.notMem_support_iff.mp hj]
      rw [hfin ν.support, hsum]
    simp_rw [hprod_eq, MvPowerSeries.coeff_monomial]
    rw [tsum_eq_single μ]
    · simp only [↓reduceIte, mul_comm, one_mul]
      have hm := mul_divPowP ((isScaledSeries_def _ _).mp hφ μ)
      rw [one_mul] at hm
      exact hm.symm
    · intro ν hν
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hν, mul_zero]
  have hdvd_diff : ∀ μ : Fin d →₀ ℕ,
      ((p : ℤ_[p]) ^ (2 + multiDeg μ)) ∣
        MvPowerSeries.coeff μ (scaledCompose 1 G φ - φ) := by
    intro μ
    rw [map_sub, hcoeff_id μ]
    change ((p : ℤ_[p]) ^ (2 + multiDeg μ)) ∣ ((∑' ν, _) - (∑' ν, _))
    have hsum1 := summable_scaledCompose_term le_rfl G hG hG0 φ μ
    have hsum2 : Summable fun ν : Fin d →₀ ℕ ↦
        divPowP (1 * multiDeg ν) (MvPowerSeries.coeff ν φ) *
          MvPowerSeries.coeff μ (ν.prod fun i k ↦
            (MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i) ^ k) :=
      summable_scaledCompose_term le_rfl
        (fun i ↦ MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i)
        (fun i ↦ by simpa using isScaledSeries_pow_mul_X (p := p) (σ := Fin d) (s := 1) i)
        (fun i ↦ by simp) φ μ
    rw [← hsum1.tsum_sub hsum2]
    refine pow_dvd_tsum (hsum1.sub hsum2) fun ν ↦ ?_
    rw [← mul_sub, ← map_sub]
    exact dvd_mul_of_dvd_right (hdiff_pow ν μ) _
  let ψ : MvPowerSeries (Fin d) ℤ_[p] :=
    fun μ ↦ divPowP 2 (MvPowerSeries.coeff μ (scaledCompose 1 G φ - φ))
  refine ⟨ψ, ?_, ?_⟩
  · rw [isScaledSeries_def]
    intro μ
    obtain ⟨c, hc⟩ := hdvd_diff μ
    have hcoeff : MvPowerSeries.coeff μ ψ = (p : ℤ_[p]) ^ (1 * multiDeg μ) * c := by
      refine divPowP_eq_of_eq ?_
      rw [hc, one_mul, pow_add, mul_assoc]
    exact ⟨c, hcoeff⟩
  · refine MvPowerSeries.ext fun μ ↦ ?_
    rw [map_smul, smul_eq_mul]
    have h2 : ((p : ℤ_[p]) ^ 2) ∣ MvPowerSeries.coeff μ (scaledCompose 1 G φ - φ) :=
      (pow_dvd_pow (p : ℤ_[p]) (by omega : 2 ≤ 2 + multiDeg μ)).trans (hdvd_diff μ)
    exact (mul_divPowP h2).symm

/-- Composition of two `4`-scaled maps with `p ^ 7 ∣ constantCoeff` preserves the structure
and multiplies their linear matrices modulo `p ^ 3` (i.e., `p ^ 7` on the `4`-scaled series). -/
private theorem scaledCompose4_tuple_props
    {G₁ G₂ : Fin d → MvPowerSeries (Fin d) ℤ_[p]}
    (hG₁ : ∀ i, IsScaledSeries 4 (G₁ i)) (hG₁0 : HasSmallConst G₁)
    (hG₂ : ∀ i, IsScaledSeries 4 (G₂ i)) (hG₂0 : HasSmallConst G₂)
    (B₁ B₂ : Matrix (Fin d) (Fin d) ℤ_[p])
    (hB₁ : ∀ i j,
      MvPowerSeries.coeff (Finsupp.single j 1) (G₁ i) = (p : ℤ_[p]) ^ 4 * B₁ i j)
    (hB₂ : ∀ i j,
      MvPowerSeries.coeff (Finsupp.single j 1) (G₂ i) = (p : ℤ_[p]) ^ 4 * B₂ i j) :
    let G₃ : Fin d → MvPowerSeries (Fin d) ℤ_[p] := fun i ↦ scaledCompose 4 G₂ (G₁ i)
    (∀ i, IsScaledSeries 4 (G₃ i)) ∧
    HasSmallConst G₃ ∧
    (∀ i j, ((p : ℤ_[p]) ^ 7) ∣
      (MvPowerSeries.coeff (Finsupp.single j 1) (G₃ i) -
        (p : ℤ_[p]) ^ 4 * (B₁ * B₂) i j)) ∧
    (∀ u, scaledMap 4 G₃ u = scaledMap 4 G₁ (scaledMap 4 G₂ u)) := by
  have hG₂0' : ∀ i, ((p : ℤ_[p]) ^ 4) ∣ MvPowerSeries.constantCoeff (G₂ i) := fun i ↦
    (pow_dvd_pow (p : ℤ_[p]) (by decide : 4 ≤ 7)).trans (hG₂0 i)
  have hG₁0' : ∀ i, ((p : ℤ_[p]) ^ 4) ∣ MvPowerSeries.constantCoeff (G₁ i) := fun i ↦
    (pow_dvd_pow (p : ℤ_[p]) (by decide : 4 ≤ 7)).trans (hG₁0 i)
  refine ⟨fun i ↦
      isScaledSeries_scaledCompose (by decide : 1 ≤ 4) G₂ hG₂ hG₂0' (G₁ i),
    fun i ↦ ?_, fun i j ↦ ?_, fun u ↦ ?_⟩
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
    refine pow_dvd_tsum
      (summable_scaledCompose_term (by decide : 1 ≤ 4) G₂ hG₂ hG₂0' (G₁ i) 0)
      fun ν ↦ ?_
    by_cases hν : ν = 0
    · subst hν
      simpa [divPowP, MvPowerSeries.coeff_zero_eq_constantCoeff] using hG₁0 i
    · refine dvd_mul_of_dvd_right ?_ _
      have h0 : MvPowerSeries.coeff 0 (ν.prod fun l k ↦ G₂ l ^ k) =
          ν.prod fun l k ↦ MvPowerSeries.constantCoeff (G₂ l) ^ k := by
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
        unfold Finsupp.prod; rw [map_prod]
        refine Finset.prod_congr rfl fun l _ ↦ map_pow _ _ _
      rw [h0]
      obtain ⟨l, hl⟩ : ∃ l, l ∈ ν.support := Finsupp.support_nonempty_iff.mpr hν
      have hl_pos : 1 ≤ ν l := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hl)
      have h1 : ((p : ℤ_[p]) ^ 7) ∣ MvPowerSeries.constantCoeff (G₂ l) ^ ν l :=
        (hG₂0 l).trans (dvd_pow_self _ (Nat.ne_of_gt hl_pos))
      exact h1.trans (Finset.dvd_prod_of_mem _ hl)
  · have hsum := summable_scaledCompose_term (by decide : 1 ≤ 4) G₂ hG₂ hG₂0' (G₁ i)
      (Finsupp.single j 1)
    let S1 : Finset (Fin d →₀ ℕ) := Finset.univ.image fun k : Fin d ↦ Finsupp.single k 1
    have hsplit : ∑' ν : Fin d →₀ ℕ,
        divPowP (4 * multiDeg ν) (MvPowerSeries.coeff ν (G₁ i)) *
          MvPowerSeries.coeff (Finsupp.single j 1) (ν.prod fun l k ↦ G₂ l ^ k) =
        (∑ ν ∈ S1, divPowP (4 * multiDeg ν) (MvPowerSeries.coeff ν (G₁ i)) *
          MvPowerSeries.coeff (Finsupp.single j 1) (ν.prod fun l k ↦ G₂ l ^ k)) +
        ∑' ν : {ν : Fin d →₀ ℕ // ν ∉ S1},
          divPowP (4 * multiDeg ν.1) (MvPowerSeries.coeff ν.1 (G₁ i)) *
            MvPowerSeries.coeff (Finsupp.single j 1) (ν.1.prod fun l k ↦ G₂ l ^ k) :=
      (hsum.sum_add_tsum_compl (s := S1)).symm
    have hmain : ∑ ν ∈ S1,
        divPowP (4 * multiDeg ν) (MvPowerSeries.coeff ν (G₁ i)) *
          MvPowerSeries.coeff (Finsupp.single j 1) (ν.prod fun l k ↦ G₂ l ^ k) =
        (p : ℤ_[p]) ^ 4 * (B₁ * B₂) i j := by
      rw [Finset.sum_image (fun a _ b _ h ↦ (Finsupp.single_left_inj one_ne_zero).mp h)]
      simp only [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [multiDeg_single, mul_one, hB₁ i k, divPowP_mul_left,
        Finsupp.prod_single_index (by simp), pow_one, hB₂ k j]
      ring
    change ((p : ℤ_[p]) ^ 7) ∣ ((∑' ν, _) - (p : ℤ_[p]) ^ 4 * (B₁ * B₂) i j)
    rw [hsplit, hmain, add_sub_cancel_left]
    refine pow_dvd_tsum (hsum.subtype _) fun ⟨ν, hν⟩ ↦ ?_
    refine dvd_mul_of_dvd_right ?_ _
    by_cases hν0 : ν = 0
    · subst hν0
      rw [Finsupp.prod_zero_index, MvPowerSeries.coeff_one,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finsupp.single_ne_zero.mpr one_ne_zero)]
      exact dvd_zero _
    · have hne1 : multiDeg ν ≠ 1 := by
        intro h1
        obtain ⟨k, rfl⟩ := exists_single_of_multiDeg_eq_one h1
        exact hν (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
      have hge2 : 2 ≤ multiDeg ν := by
        have hpos : 1 ≤ multiDeg ν :=
          Nat.pos_of_ne_zero fun h ↦ hν0 (eq_zero_of_multiDeg_eq_zero h)
        omega
      exact (pow_dvd_pow (p : ℤ_[p])
        (by omega : 7 ≤ 4 * max (multiDeg ν) (multiDeg (Finsupp.single j 1)))).trans
        (pow_dvd_coeff_finsupp_prod_scaled G₂ hG₂ hG₂0' ν (Finsupp.single j 1))
  · funext i
    refine divPowP_eq_of_eq ?_
    rw [evalScaled_scaledCompose (by decide : 1 ≤ 4) hG₂ hG₂0' (hG₁ i),
      pow_mul_scaledMap (by decide : 1 ≤ 4) hG₁ hG₁0']

/-- **Poonen's $p$-adic interpolation + Strassmann dichotomy for a single `1`-scaled series**:
if `F i = p * X_i + p^2 • D_i` with `D_i` `1`-scaled, then for every `1`-scaled `φ`,
`{k : ℕ | evalScaled φ ((scaledMap 1 F)^[k] 0) = 0}` is either `Set.univ` or `Finite`. -/
private theorem univ_or_finite_of_congr_id
    {F : Fin d → MvPowerSeries (Fin d) ℤ_[p]}
    (hF_form : ∀ i, ∃ D : MvPowerSeries (Fin d) ℤ_[p],
      IsScaledSeries 1 D ∧
      F i = MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i + ((p : ℤ_[p]) ^ 2) • D)
    {φ : MvPowerSeries (Fin d) ℤ_[p]} (hφ : IsScaledSeries 1 φ) :
    {k : ℕ | evalScaled φ ((scaledMap 1 F)^[k] 0) = 0} = Set.univ ∨
      {k : ℕ | evalScaled φ ((scaledMap 1 F)^[k] 0) = 0}.Finite := by
  classical
  have hF_form_orig := hF_form
  choose D hD hF_eq using hF_form
  have hF : ∀ i, IsScaledSeries 1 (F i) := fun i ↦ by
    rw [hF_eq i]
    have hX : IsScaledSeries 1 (MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i) := by
      simpa using isScaledSeries_pow_mul_X (p := p) (σ := Fin d) (s := 1) i
    exact hX.add ((hD i).smul _)
  have hF0 : ∀ i, ((p : ℤ_[p]) ^ 1) ∣ MvPowerSeries.constantCoeff (F i) := fun i ↦ by
    rw [hF_eq i, ← MvPowerSeries.coeff_zero_eq_constantCoeff, map_add, map_smul, smul_eq_mul,
      MvPowerSeries.coeff_zero_eq_constantCoeff, map_mul, MvPowerSeries.constantCoeff_X, mul_zero,
      zero_add, pow_one]
    exact (dvd_pow_self (p : ℤ_[p]) (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _)
  let T : MvPowerSeries (Fin d) ℤ_[p] → MvPowerSeries (Fin d) ℤ_[p] := scaledCompose 1 F
  let Δ : MvPowerSeries (Fin d) ℤ_[p] → MvPowerSeries (Fin d) ℤ_[p] := fun ψ ↦ T ψ - ψ
  have hΔ_scaled : ∀ m : ℕ, IsScaledSeries 1 (Δ^[m] φ) ∧
      ∃ ψ : MvPowerSeries (Fin d) ℤ_[p], IsScaledSeries 1 ψ ∧
        Δ^[m] φ = ((p : ℤ_[p]) ^ (2 * m)) • ψ := by
    intro m
    induction m with
    | zero => exact ⟨hφ, φ, hφ, by simp⟩
    | succ m ih =>
      obtain ⟨_, ψ, hψ, hEq⟩ := ih
      obtain ⟨χ, hχ, hχ_eq⟩ := exists_p2_smul_scaledCompose_sub hF_form_orig hψ
      have hstep : Δ^[m + 1] φ = ((p : ℤ_[p]) ^ (2 * (m + 1))) • χ := by
        rw [Function.iterate_succ_apply', show Δ (Δ^[m] φ) = T (Δ^[m] φ) - Δ^[m] φ from rfl,
          hEq, show T (((p : ℤ_[p]) ^ (2 * m)) • ψ) =
            ((p : ℤ_[p]) ^ (2 * m)) • T ψ from scaledCompose_smul le_rfl hF hF0 _ hψ,
          ← smul_sub, hχ_eq, smul_smul, ← pow_add, show 2 * m + 2 = 2 * (m + 1) by ring]
      exact ⟨hstep ▸ hχ.smul _, χ, hχ, hstep⟩
  have hbinom : ∀ n : ℕ, T^[n] φ = ∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℤ_[p]) • Δ^[k] φ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have hT_sum : ∀ (t : Finset ℕ) (f : ℕ → MvPowerSeries (Fin d) ℤ_[p]),
          (∀ k ∈ t, IsScaledSeries 1 (f k)) →
          T (∑ k ∈ t, f k) = ∑ k ∈ t, T (f k) := by
        intro t f hf
        induction t using Finset.induction with
        | empty =>
          refine MvPowerSeries.ext fun μ ↦ ?_
          simp only [Finset.sum_empty, map_zero]
          dsimp only [T, scaledCompose]
          have hz : ∀ ν : Fin d →₀ ℕ,
              divPowP (1 * multiDeg ν) (0 : ℤ_[p]) = 0 := fun ν ↦
            divPowP_eq_of_eq (by simp)
          change ∑' ν : Fin d →₀ ℕ,
            divPowP (1 * multiDeg ν) (0 : ℤ_[p]) *
              MvPowerSeries.coeff μ (ν.prod fun i k ↦ F i ^ k) = 0
          simp only [hz, zero_mul, tsum_zero]
        | @insert a t ha iht =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha,
            ← iht fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]
          dsimp only [T]
          exact scaledCompose_add le_rfl hF hF0 (hf a (Finset.mem_insert_self a t))
            (IsScaledSeries.sum t fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
      rw [hT_sum _ _ fun k _ ↦ (hΔ_scaled k).1.smul _]
      have hterm : ∀ k : ℕ, T ((Nat.choose n k : ℤ_[p]) • Δ^[k] φ) =
          (Nat.choose n k : ℤ_[p]) • Δ^[k] φ +
            (Nat.choose n k : ℤ_[p]) • Δ^[k + 1] φ := by
        intro k
        dsimp only [T]
        rw [scaledCompose_smul le_rfl hF hF0 _ (hΔ_scaled k).1, ← smul_add,
          Function.iterate_succ_apply',
          show Δ^[k] φ + Δ (Δ^[k] φ) = scaledCompose 1 F (Δ^[k] φ) by simp [Δ, T]]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hL1 : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℤ_[p]) • Δ^[k] φ =
          (∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℤ_[p]) • Δ^[k + 1] φ) + φ := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, Function.iterate_zero_apply]
      have hL2 : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℤ_[p]) • Δ^[k + 1] φ =
          (∑ k ∈ Finset.range n,
            (Nat.choose n k : ℤ_[p]) • Δ^[k + 1] φ) + Δ^[n + 1] φ := by
        rw [Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, one_smul]
      have hR : ∑ k ∈ Finset.range (n + 1 + 1), (Nat.choose (n + 1) k : ℤ_[p]) • Δ^[k] φ =
          (∑ k ∈ Finset.range n, (Nat.choose (n + 1) (k + 1) : ℤ_[p]) • Δ^[k + 1] φ) +
            Δ^[n + 1] φ + φ := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul,
          Function.iterate_zero_apply]
      rw [hL1, hL2, hR]
      have hmid :
          (∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℤ_[p]) • Δ^[k + 1] φ) +
            (∑ k ∈ Finset.range n, (Nat.choose n k : ℤ_[p]) • Δ^[k + 1] φ) =
          ∑ k ∈ Finset.range n, (Nat.choose (n + 1) (k + 1) : ℤ_[p]) • Δ^[k + 1] φ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← add_smul, ← Nat.cast_add, add_comm (Nat.choose n (k + 1)),
          ← Nat.choose_succ_succ]
      rw [← hmid]; abel
  have hT_eval : ∀ n : ℕ, ∀ u : Fin d → ℤ_[p],
      evalScaled (T^[n] φ) u = evalScaled φ ((scaledMap 1 F)^[n] u) := by
    intro n
    induction n with
    | zero => intro u; rfl
    | succ n ih =>
      intro u
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
      have hTn : IsScaledSeries 1 (T^[n] φ) := by
        clear ih
        induction n with
        | zero => exact hφ
        | succ k _ =>
          rw [Function.iterate_succ_apply']
          exact isScaledSeries_scaledCompose le_rfl F hF hF0 _
      dsimp only [T]
      rw [evalScaled_scaledCompose le_rfl hF hF0 hTn, ih]
  let a : ℕ → ℤ_[p] := fun k ↦ MvPowerSeries.constantCoeff (Δ^[k] φ)
  have ha_dvd : ∀ k : ℕ, ((p : ℤ_[p]) ^ (2 * k)) ∣ a k := fun k ↦ by
    obtain ⟨_, ψ, _, hEq⟩ := hΔ_scaled k
    simp only [a, ← MvPowerSeries.coeff_zero_eq_constantCoeff, hEq, map_smul, smul_eq_mul]
    exact dvd_mul_right _ _
  have hnorm_ak : ∀ k : ℕ,
      ‖(a k : ℚ_[p]) / (Nat.factorial k : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ k := by
    intro k
    rw [norm_div]
    have ha_le : ‖(a k : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ (2 * k) := by
      simpa using norm_padicInt_pow_le (ha_dvd k)
    have hfac_norm : ‖(Nat.factorial k : ℚ_[p])‖ =
        (p : ℝ) ^ (-(multiplicity p (Nat.factorial k) : ℤ)) := by
      rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),
        Padic.valuation_natCast]
    have hval_le : multiplicity p (Nat.factorial k) ≤ k := multiplicity_factorial_le p k
    rw [hfac_norm, zpow_neg, zpow_natCast, div_inv_eq_mul]
    have hpow_le : (p : ℝ) ^ multiplicity p (Nat.factorial k) ≤ (p : ℝ) ^ k :=
      pow_le_pow_right₀ (by exact_mod_cast hp.out.one_lt.le) hval_le
    calc ‖(a k : ℚ_[p])‖ * (p : ℝ) ^ multiplicity p (Nat.factorial k)
        ≤ ((p : ℝ)⁻¹) ^ (2 * k) * (p : ℝ) ^ k := by gcongr
      _ = ((p : ℝ)⁻¹) ^ k := by
          have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
          rw [show 2 * k = k + k by ring, pow_add, mul_assoc, inv_pow,
            inv_mul_cancel₀ (pow_ne_zero k hp0), mul_one]
  let fall : ℕ → Polynomial ℚ_[p] := fun k ↦
    ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℚ_[p]))
  have hfall_coeff_norm : ∀ k j : ℕ, ‖(fall k).coeff j‖ ≤ 1 := by
    intro k
    let fallZ : ℕ → Polynomial ℤ := fun m ↦
      ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (j : ℤ))
    have hmap : fall k = (fallZ k).map (Int.castRingHom ℚ_[p]) := by
      simp [fall, fallZ, Polynomial.map_prod]
    intro j
    rw [hmap, Polynomial.coeff_map]
    exact Padic.norm_int_le_one _
  have hfall_deg : ∀ k j : ℕ, k < j → (fall k).coeff j = 0 := by
    intro k j hj
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have hdeg : (fall k).natDegree ≤ k := by
      calc (fall k).natDegree
          ≤ ∑ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℚ_[p])).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ k := by simp_rw [Polynomial.natDegree_X_sub_C]; simp
    omega
  have hfall_eval_nat : ∀ k n : ℕ,
      (fall k).eval (n : ℚ_[p]) = (Nat.factorial k : ℚ_[p]) * (Nat.choose n k : ℚ_[p]) := by
    intro k n
    have h1 : (fall k).eval (n : ℚ_[p]) = (Nat.descFactorial n k : ℚ_[p]) := by
      induction k with
      | zero => simp [fall]
      | succ k ih =>
        rw [show fall (k + 1) = fall k * (Polynomial.X - Polynomial.C (k : ℚ_[p])) from
            Finset.prod_range_succ _ k,
          Polynomial.eval_mul, ih, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          Nat.descFactorial_succ]
        by_cases hkn : k ≤ n
        · rw [Nat.cast_mul, Nat.cast_sub hkn, mul_comm]
        · have hzero : Nat.descFactorial n k = 0 :=
            Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          have hzero' : Nat.descFactorial n (k + 1) = 0 :=
            Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          rw [Nat.descFactorial_succ] at hzero'
          rw [hzero, Nat.cast_zero, zero_mul, Nat.mul_zero, Nat.cast_zero]
    rw [h1, ← Nat.cast_mul, Nat.descFactorial_eq_factorial_mul_choose]
  let term : ℕ → ℕ → ℚ_[p] := fun k j ↦
    ((a k : ℚ_[p]) / (Nat.factorial k : ℚ_[p])) * (fall k).coeff j
  have hterm_norm : ∀ k j : ℕ, ‖term k j‖ ≤ ((p : ℝ)⁻¹) ^ k := fun k j ↦ by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hfall_coeff_norm k j)).trans (hnorm_ak k)
  have hterm_zero : ∀ k j : ℕ, k < j → term k j = 0 := fun k j hkj ↦ by
    simp [term, hfall_deg k j hkj]
  have hterm_norm_j : ∀ k j : ℕ, ‖term k j‖ ≤ ((p : ℝ)⁻¹) ^ j := fun k j ↦ by
    by_cases hkj : k < j
    · rw [hterm_zero k j hkj, norm_zero]; positivity
    · have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
      exact (hterm_norm k j).trans (pow_le_pow_of_le_one (by positivity) hlt1.le (by omega))
  have hterm_summable : ∀ j : ℕ, Summable fun k ↦ term k j := fun j ↦ by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
      tendsto_zero_iff_norm_tendsto_zero]
    have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hterm_norm k j) ?_
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1
  let Θ : PowerSeries ℚ_[p] := PowerSeries.mk fun j ↦ ∑' k : ℕ, term k j
  have hΘ_coeff_norm : ∀ j : ℕ, ‖PowerSeries.coeff j Θ‖ ≤ ((p : ℝ)⁻¹) ^ j := by
    intro j
    rw [PowerSeries.coeff_mk]
    refine le_of_tendsto (hterm_summable j).hasSum.norm (Eventually.of_forall fun t ↦ ?_)
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ ↦
      hterm_norm_j k j
  have hΘ_restr : Θ.IsRestricted (1 : ℝ) := by
    rw [PowerSeries.isRestricted_iff]
    have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    rw [Nat.cofinite_eq_atTop]
    simpa only [one_pow, mul_one] using
      squeeze_zero (fun j ↦ norm_nonneg _) hΘ_coeff_norm
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1)
  have hΘ_eval : ∀ n : ℕ, Θ.evalAt (n : ℚ_[p]) =
      (evalScaled φ ((scaledMap 1 F)^[n] 0) : ℚ_[p]) := by
    intro n
    let g : ℕ → ℕ → ℚ_[p] := fun k j ↦ term k j * (n : ℚ_[p]) ^ j
    have hpair : Summable (Function.uncurry g) := by
      rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
        tendsto_zero_iff_norm_tendsto_zero, tendsto_order]
      refine ⟨fun b hb ↦ .of_forall fun _ ↦ hb.trans_le (norm_nonneg _), fun ε hε ↦ ?_⟩
      have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hlt1
      rw [eventually_cofinite]
      refine ((Set.finite_Iic N).prod (Set.finite_Iic N)).subset ?_
      intro x hx; by_contra hnot; apply hx
      simp only [Set.mem_prod, Set.mem_Iic, not_and_or, not_le] at hnot
      have hle : ‖Function.uncurry g x‖ ≤ ((p : ℝ)⁻¹) ^ max x.1 x.2 := by
        simp only [Function.uncurry, g, norm_mul]
        have hn1 : ‖(n : ℚ_[p]) ^ x.2‖ ≤ 1 := by
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg _) (by exact_mod_cast Padic.norm_int_le_one (n : ℤ))
        refine (mul_le_of_le_one_right (norm_nonneg _) hn1).trans ?_
        rcases le_total x.1 x.2 with hle12 | hle21
        · rw [max_eq_right hle12]; exact hterm_norm_j x.1 x.2
        · rw [max_eq_left hle21]; exact hterm_norm x.1 x.2
      exact (hle.trans (pow_le_pow_of_le_one (by positivity) hlt1.le (by omega))).trans_lt hN
    rw [PowerSeries.evalAt_def]
    have hlhs : (∑' j : ℕ, PowerSeries.coeff j Θ • (n : ℚ_[p]) ^ j) =
        ∑' j : ℕ, ∑' k : ℕ, g k j := by
      congr 1; funext j
      rw [PowerSeries.coeff_mk, smul_eq_mul, (hterm_summable j).tsum_mul_right]
    have hcomm : ∑' k, ∑' j, g k j = ∑' j, ∑' k, g k j :=
      (@Summable.tsum_comm' _ _ _ _ _ _ _ g hpair (fun _ ↦ hpair.prod_factor _)
        (fun _ ↦ hpair.prod_symm.prod_factor _)).symm
    rw [hlhs, ← hcomm]
    have hinner : ∀ k : ℕ, (∑' j : ℕ, g k j) =
        (Nat.choose n k : ℚ_[p]) * (a k : ℚ_[p]) := by
      intro k
      rw [tsum_eq_sum (s := Finset.range (k + 1)) fun j hj ↦ by
        simp only [g, hterm_zero k j (by simp [Finset.mem_range] at hj; omega), zero_mul]]
      simp_rw [g, term, mul_assoc, ← Finset.mul_sum]
      have hev : (∑ j ∈ Finset.range (k + 1), (fall k).coeff j * (n : ℚ_[p]) ^ j) =
          (fall k).eval (n : ℚ_[p]) := by
        rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt
          (by
            calc (fall k).natDegree
                ≤ ∑ i ∈ Finset.range k,
                    (Polynomial.X - Polynomial.C (i : ℚ_[p])).natDegree :=
                  Polynomial.natDegree_prod_le _ _
              _ ≤ k := by simp_rw [Polynomial.natDegree_X_sub_C]; simp)
          (Nat.lt_succ_self k))]
      have hk0 : (Nat.factorial k : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [hev, hfall_eval_nat]
      field_simp [hk0]
    simp_rw [hinner]
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
      rw [Nat.choose_eq_zero_of_lt (by simp [Finset.mem_range] at hk; omega), Nat.cast_zero,
        zero_mul]]
    rw [← hT_eval n 0, evalScaled_zero_arg, hbinom n,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff, map_sum]
    simp only [map_smul, smul_eq_mul, MvPowerSeries.coeff_zero_eq_constantCoeff, PadicInt.coe_sum,
      PadicInt.coe_mul, PadicInt.coe_natCast, a]
  by_cases hΘ0 : Θ = 0
  · left
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have h := hΘ_eval n
    rw [hΘ0, PowerSeries.evalAt_zero] at h
    exact PadicInt.coe_inj.mp h.symm
  · right
    have hfin : {z : ℚ_[p] | ‖z‖ ≤ (1 : ℝ) ∧ Θ.evalAt z = 0}.Finite :=
      hΘ_restr.finite_setOf_norm_le_and_evalAt_eq_zero hΘ0
    refine (hfin.preimage (Nat.cast_injective (R := ℚ_[p])).injOn).subset fun n hn ↦ ?_
    exact ⟨by exact_mod_cast Padic.norm_int_le_one (n : ℤ), by rw [hΘ_eval n, hn]; rfl⟩

/-- **Main $p$-adic Dynamical Mordell–Lang Theorem on a scaled disc**:
given a `4`-scaled endomorphism `G : Fin d → MvPowerSeries (Fin d) ℤ_[p]` with `p ^ 7 ∣ G(0)`
and invertible linear part `B` (`coeff (single j 1) (G i) = p^4 * B i j`, `Binv * B = 1`),
for any finite family of `4`-scaled series `φ : Fin s → MvPowerSeries (Fin d) ℤ_[p]`,
the simultaneous return-time set `{k : ℕ | ∀ a, evalScaled (φ a) ((scaledMap 4 G)^[k] 0) = 0}`
is a finite union of arithmetic progressions. -/
theorem isFiniteUnionArithProg_of_scaled_endomorphism
    (G : Fin d → MvPowerSeries (Fin d) ℤ_[p])
    (hG : ∀ i, IsScaledSeries 4 (G i)) (hG0 : HasSmallConst G)
    (B Binv : Matrix (Fin d) (Fin d) ℤ_[p]) (hBinv : Binv * B = 1)
    (hB : ∀ i j, MvPowerSeries.coeff (Finsupp.single j 1) (G i) = (p : ℤ_[p]) ^ 4 * B i j)
    {s : ℕ} (φ : Fin s → MvPowerSeries (Fin d) ℤ_[p])
    (hφ : ∀ a, IsScaledSeries 4 (φ a)) :
    AlgebraicGeometry.IsFiniteUnionArithProg
      {k : ℕ | ∀ a : Fin s, evalScaled (φ a) ((scaledMap 4 G)^[k] 0) = 0} := by
  classical
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.out.ne_zero⟩
  let red : ℤ_[p] →+* ZMod (p ^ 3) := PadicInt.toZModPow 3
  let Bbar : Matrix (Fin d) (Fin d) (ZMod (p ^ 3)) := red.mapMatrix B
  let Binvbar : Matrix (Fin d) (Fin d) (ZMod (p ^ 3)) := red.mapMatrix Binv
  have hunit : IsUnit Bbar := by
    refine ⟨⟨Bbar, Binvbar, ?_, ?_⟩, rfl⟩
    · have hright := mul_eq_one_comm.mp hBinv
      rw [← map_mul red.mapMatrix, hright, map_one]
    · rw [← map_mul red.mapMatrix, hBinv, map_one]
  let uB : (Matrix (Fin d) (Fin d) (ZMod (p ^ 3)))ˣ := hunit.unit
  have hq_ex : ∃ q : ℕ, 0 < q ∧ Bbar ^ q = 1 := by
    have hfin := isOfFinOrder_of_finite uB
    refine ⟨orderOf uB, hfin.orderOf_pos, ?_⟩
    have hval : (uB ^ orderOf uB : (Matrix (Fin d) (Fin d) (ZMod (p ^ 3)))ˣ).val = 1 := by
      rw [pow_orderOf_eq_one]; rfl
    rwa [Units.val_pow_eq_pow_val, hunit.unit_spec] at hval
  obtain ⟨q, hq_pos, hBq⟩ := hq_ex
  let Giter : ℕ → Fin d → MvPowerSeries (Fin d) ℤ_[p] :=
    Nat.rec (fun i ↦ MvPowerSeries.C ((p : ℤ_[p]) ^ 4) * MvPowerSeries.X i)
      (fun _ H i ↦ scaledCompose 4 H (G i))
  have hGiter : ∀ n : ℕ,
      (∀ i, IsScaledSeries 4 (Giter n i)) ∧
      HasSmallConst (Giter n) ∧
      (∀ i j, ((p : ℤ_[p]) ^ 7) ∣
        (MvPowerSeries.coeff (Finsupp.single j 1) (Giter n i) -
          (p : ℤ_[p]) ^ 4 * (B ^ n) i j)) ∧
      (∀ u, scaledMap 4 (Giter n) u = (scaledMap 4 G)^[n] u) := by
    intro n
    induction n with
    | zero =>
      refine ⟨isScaledSeries_pow_mul_X, fun i ↦ by simp [Giter], fun i j ↦ ?_, fun u ↦ ?_⟩
      · change ((p : ℤ_[p]) ^ 7) ∣
          (MvPowerSeries.coeff (Finsupp.single j 1)
            (MvPowerSeries.C ((p : ℤ_[p]) ^ 4) * MvPowerSeries.X i) -
            (p : ℤ_[p]) ^ 4 * (B ^ 0) i j)
        rw [pow_zero, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
        by_cases hij : i = j
        · subst hij; simp
        · rw [ite_eq_right_iff.mpr fun h ↦
              absurd ((Finsupp.single_left_inj one_ne_zero).mp h.symm) hij,
            Matrix.one_apply_ne hij, mul_zero, sub_self]
          exact dvd_zero _
      · funext i
        simp only [Giter, Function.iterate_zero, id_eq]
        exact divPowP_eq_of_eq (evalScaled_pow_mul_X 4 i u)
    | succ n ih =>
      obtain ⟨hSc, hSm, hLin, hMap⟩ := ih
      let Bn : Matrix (Fin d) (Fin d) ℤ_[p] := Matrix.of fun i j ↦
        divPowP 4 (MvPowerSeries.coeff (Finsupp.single j 1) (Giter n i))
      have hBn : ∀ i j, MvPowerSeries.coeff (Finsupp.single j 1) (Giter n i) =
          (p : ℤ_[p]) ^ 4 * Bn i j := fun i j ↦ by
        have hdvd :
            ((p : ℤ_[p]) ^ 4) ∣ MvPowerSeries.coeff (Finsupp.single j 1) (Giter n i) := by
          simpa using (isScaledSeries_def _ _).mp (hSc i) (Finsupp.single j 1)
        exact (mul_divPowP hdvd).symm
      have hBn_mod : ∀ i j, ((p : ℤ_[p]) ^ 3) ∣ (Bn i j - (B ^ n) i j) := by
        intro i j
        obtain ⟨c, hc⟩ := hLin i j
        rw [hBn i j, ← mul_sub] at hc
        have hp4 : ((p : ℤ_[p]) ^ 4) ≠ 0 := pow_ne_zero 4 (Nat.cast_ne_zero.mpr hp.out.ne_zero)
        exact ⟨c, mul_left_cancel₀ hp4 (by rw [hc]; ring)⟩
      obtain ⟨hSc', hSm', hLin', hMap'⟩ :=
        scaledCompose4_tuple_props hG hG0 hSc hSm B Bn hB hBn
      refine ⟨hSc', hSm', fun i j ↦ ?_, fun u ↦ ?_⟩
      · have hmat : ((p : ℤ_[p]) ^ 7) ∣
            ((p : ℤ_[p]) ^ 4 * (B * Bn) i j - (p : ℤ_[p]) ^ 4 * (B ^ (n + 1)) i j) := by
          rw [pow_succ' B n, ← mul_sub, show (B * Bn) i j - (B * B ^ n) i j =
            ∑ k : Fin d, B i k * (Bn k j - (B ^ n) k j) by
            simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib, ← mul_sub]]
          rw [show (7 : ℕ) = 4 + 3 by rfl, pow_add]
          exact mul_dvd_mul dvd_rfl
            (Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (hBn_mod k j) _)
        simpa using dvd_add (hLin' i j) hmat
      · rw [hMap' u, hMap u, Function.iterate_succ_apply']
  -- Define `F1 i := p^(-3) * Giter q i`, which is `1`-scaled and `p * X_i + p^2 • D_i`.
  obtain ⟨hFq_sc, hFq_sm, hFq_lin, hFq_map⟩ := hGiter q
  let F1 : Fin d → MvPowerSeries (Fin d) ℤ_[p] :=
    fun i μ ↦ divPowP 3 (MvPowerSeries.coeff μ (Giter q i))
  have hFq_dvd3 : ∀ (i : Fin d) (μ : Fin d →₀ ℕ),
      ((p : ℤ_[p]) ^ 3) ∣ MvPowerSeries.coeff μ (Giter q i) := by
    intro i μ
    by_cases hμ : μ = 0
    · subst hμ
      exact (pow_dvd_pow (p : ℤ_[p]) (by decide : 3 ≤ 7)).trans (hFq_sm i)
    · have hpos : 1 ≤ multiDeg μ :=
        Nat.pos_of_ne_zero fun h ↦ hμ (eq_zero_of_multiDeg_eq_zero h)
      exact (pow_dvd_pow (p : ℤ_[p]) (by omega : 3 ≤ 4 * multiDeg μ)).trans
        ((isScaledSeries_def _ _).mp (hFq_sc i) μ)
  have hF1_eq_Gq : ∀ i, ((p : ℤ_[p]) ^ 3) • F1 i = Giter q i := by
    intro i
    refine MvPowerSeries.ext fun μ ↦ ?_
    rw [map_smul, smul_eq_mul]
    exact mul_divPowP (hFq_dvd3 i μ)
  have hF1_form : ∀ i, ∃ D : MvPowerSeries (Fin d) ℤ_[p],
      IsScaledSeries 1 D ∧
      F1 i = MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i + ((p : ℤ_[p]) ^ 2) • D := by
    intro i
    have hBq_dvd : ∀ j : Fin d,
        ((p : ℤ_[p]) ^ 3) ∣ ((B ^ q) i j - (1 : Matrix (Fin d) (Fin d) ℤ_[p]) i j) := by
      intro j
      have hker : red ((B ^ q) i j - (1 : Matrix (Fin d) (Fin d) ℤ_[p]) i j) = 0 := by
        rw [map_sub]
        have h1 : red ((B ^ q) i j) = (Bbar ^ q) i j := by
          have := congrFun (congrFun (map_pow red.mapMatrix B q) i) j
          simpa [Bbar] using this
        have h2 : red ((1 : Matrix (Fin d) (Fin d) ℤ_[p]) i j) =
            (1 : Matrix (Fin d) (Fin d) (ZMod (p ^ 3))) i j := by
          by_cases h : i = j <;> simp [Matrix.one_apply, h]
        rw [h1, h2, hBq, sub_self]
      exact Ideal.mem_span_singleton.mp
        (PadicInt.ker_toZModPow (p := p) 3 ▸ RingHom.mem_ker.mp hker)
    have hdiff_dvd : ∀ ν : Fin d →₀ ℕ,
        ((p : ℤ_[p]) ^ (5 + multiDeg ν)) ∣
          MvPowerSeries.coeff ν
            (Giter q i - MvPowerSeries.C ((p : ℤ_[p]) ^ 4) * MvPowerSeries.X i) := by
      intro ν
      by_cases h0 : multiDeg ν = 0
      · have hν0 : ν = 0 := eq_zero_of_multiDeg_eq_zero h0
        subst hν0
        simp only [multiDeg_zero, add_zero, map_sub, MvPowerSeries.coeff_zero_eq_constantCoeff,
          map_mul, MvPowerSeries.constantCoeff_X, mul_zero, sub_zero]
        exact (pow_dvd_pow (p : ℤ_[p]) (by decide : 5 ≤ 7)).trans (hFq_sm i)
      · by_cases h1 : multiDeg ν = 1
        · obtain ⟨j, rfl⟩ := exists_single_of_multiDeg_eq_one h1
          rw [multiDeg_single, map_sub, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
          have hI : ((p : ℤ_[p]) ^ 4 *
                if Finsupp.single j 1 = Finsupp.single i 1 then 1 else 0) =
              (p : ℤ_[p]) ^ 4 * (1 : Matrix (Fin d) (Fin d) ℤ_[p]) i j := by
            by_cases hij : i = j
            · subst hij; simp
            · rw [ite_eq_right_iff.mpr fun h ↦
                absurd ((Finsupp.single_left_inj one_ne_zero).mp h.symm) hij,
                Matrix.one_apply_ne hij]
          rw [hI]
          have h2 : ((p : ℤ_[p]) ^ 7) ∣
              ((p : ℤ_[p]) ^ 4 * (B ^ q) i j -
                (p : ℤ_[p]) ^ 4 * (1 : Matrix (Fin d) (Fin d) ℤ_[p]) i j) := by
            rw [← mul_sub, show (7 : ℕ) = 4 + 3 by rfl, pow_add]
            exact mul_dvd_mul dvd_rfl (hBq_dvd j)
          exact (pow_dvd_pow (p : ℤ_[p]) (by decide : 5 + 1 ≤ 7)).trans
            (by simpa using dvd_add (hFq_lin i j) h2)
        · have hge2 : 2 ≤ multiDeg ν := by omega
          have hneX : ν ≠ Finsupp.single i 1 := fun h ↦ h1 (by simp [h])
          rw [map_sub, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X,
            ite_eq_right_iff.mpr fun h ↦ absurd h hneX, mul_zero, sub_zero]
          exact (pow_dvd_pow (p : ℤ_[p]) (by omega : 5 + multiDeg ν ≤ 4 * multiDeg ν)).trans
            ((isScaledSeries_def _ _).mp (hFq_sc i) ν)
    have hF1_diff_dvd : ∀ ν : Fin d →₀ ℕ,
        ((p : ℤ_[p]) ^ (2 + multiDeg ν)) ∣
          MvPowerSeries.coeff ν (F1 i - MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i) := by
      intro ν
      obtain ⟨c, hc⟩ := hdiff_dvd ν
      have hmul : (p : ℤ_[p]) ^ 3 *
          MvPowerSeries.coeff ν (F1 i - MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i) =
          MvPowerSeries.coeff ν
            (Giter q i - MvPowerSeries.C ((p : ℤ_[p]) ^ 4) * MvPowerSeries.X i) := by
        rw [map_sub, map_sub, mul_sub, ← hF1_eq_Gq i, map_smul, smul_eq_mul]
        congr 1
        rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul, ← mul_assoc]
        ring
      rw [hc] at hmul
      have hp3 : ((p : ℤ_[p]) ^ 3) ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      refine ⟨c, mul_left_cancel₀ hp3 ?_⟩
      rw [hmul, show 5 + multiDeg ν = 3 + (2 + multiDeg ν) by omega, pow_add, mul_assoc]
    let Di : MvPowerSeries (Fin d) ℤ_[p] :=
      fun ν ↦ divPowP 2 (MvPowerSeries.coeff ν
        (F1 i - MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i))
    refine ⟨Di, ?_, ?_⟩
    · rw [isScaledSeries_def]
      intro ν
      obtain ⟨c, hc⟩ := hF1_diff_dvd ν
      refine ⟨c, divPowP_eq_of_eq ?_⟩
      rw [hc, one_mul, pow_add, mul_assoc]
    · refine MvPowerSeries.ext fun ν ↦ ?_
      rw [map_add, map_smul, smul_eq_mul]
      have h2 : ((p : ℤ_[p]) ^ 2) ∣
          MvPowerSeries.coeff ν (F1 i - MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i) :=
        (pow_dvd_pow (p : ℤ_[p]) (by omega : 2 ≤ 2 + multiDeg ν)).trans (hF1_diff_dvd ν)
      change MvPowerSeries.coeff ν (F1 i) =
        MvPowerSeries.coeff ν (MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i) +
          (p : ℤ_[p]) ^ 2 * divPowP 2 (MvPowerSeries.coeff ν
            (F1 i - MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X i))
      rw [mul_divPowP h2, map_sub, add_sub_cancel]
  -- Check `scaledMap 1 F1 = scaledMap 4 (Giter q)`.
  have hF1_map : ∀ u : Fin d → ℤ_[p], scaledMap 1 F1 u = (scaledMap 4 G)^[q] u := by
    intro u
    rw [← hFq_map u]
    funext i
    have hF1_sc : ∀ l, IsScaledSeries 1 (F1 l) := fun l ↦ by
      obtain ⟨D, hD, hEq⟩ := hF1_form l
      rw [hEq]
      have hX : IsScaledSeries 1 (MvPowerSeries.C (p : ℤ_[p]) * MvPowerSeries.X l) := by
        simpa using isScaledSeries_pow_mul_X (p := p) (σ := Fin d) (s := 1) l
      exact hX.add (hD.smul _)
    have hF1_0 : ∀ l, ((p : ℤ_[p]) ^ 1) ∣ MvPowerSeries.constantCoeff (F1 l) := fun l ↦ by
      obtain ⟨D, _, hEq⟩ := hF1_form l
      rw [hEq, ← MvPowerSeries.coeff_zero_eq_constantCoeff, map_add, map_smul, smul_eq_mul,
        MvPowerSeries.coeff_zero_eq_constantCoeff, map_mul, MvPowerSeries.constantCoeff_X, mul_zero,
        zero_add, pow_one]
      exact (dvd_pow_self (p : ℤ_[p]) (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _)
    have h1 : evalScaled (Giter q i) u = (p : ℤ_[p]) ^ 3 * evalScaled (F1 i) u := by
      rw [← hF1_eq_Gq i, evalScaled_smul le_rfl _ (hF1_sc i) u]
    have hGq0' : ∀ l, ((p : ℤ_[p]) ^ 4) ∣ MvPowerSeries.constantCoeff (Giter q l) := fun l ↦
      (pow_dvd_pow (p : ℤ_[p]) (by decide : 4 ≤ 7)).trans (hFq_sm l)
    have h2 := pow_mul_scaledMap (by decide : 1 ≤ 4) hFq_sc hGq0' u i
    have h3 := pow_mul_scaledMap le_rfl hF1_sc hF1_0 u i
    have hp4 : ((p : ℤ_[p]) ^ 4) ≠ 0 := pow_ne_zero 4 (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    apply mul_left_cancel₀ hp4
    rw [h2, h1, ← h3, ← mul_assoc, pow_one, ← pow_succ]
  -- Split by residue classes mod `q`.
  refine AlgebraicGeometry.IsFiniteUnionArithProg.of_forall_mod hq_pos fun r hr ↦ ?_
  let ψ : Fin s → MvPowerSeries (Fin d) ℤ_[p] := fun a ↦ scaledCompose 4 (Giter r) (φ a)
  have hGr0' : ∀ i, ((p : ℤ_[p]) ^ 4) ∣ MvPowerSeries.constantCoeff (Giter r i) := fun i ↦
    (pow_dvd_pow (p : ℤ_[p]) (by decide : 4 ≤ 7)).trans ((hGiter r).2.1 i)
  have hψ : ∀ a, IsScaledSeries 1 (ψ a) := fun a ↦
    (isScaledSeries_scaledCompose (by decide : 1 ≤ 4) (Giter r) (hGiter r).1 hGr0' (φ a)).mono
      (by decide : 1 ≤ 4)
  have hset : {k : ℕ | ∀ a : Fin s, evalScaled (φ a) ((scaledMap 4 G)^[q * k + r] 0) = 0} =
      {k : ℕ | ∀ a : Fin s, evalScaled (ψ a) ((scaledMap 1 F1)^[k] 0) = 0} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    have hiter : (scaledMap 4 G)^[q * k + r] 0 =
        scaledMap 4 (Giter r) ((scaledMap 1 F1)^[k] 0) := by
      rw [add_comm, Function.iterate_add_apply, (hGiter r).2.2.2]
      congr 1
      clear hGr0' ψ hψ
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, Function.iterate_succ_apply',
          ← ih, hF1_map]
    simp_rw [hiter, ψ, evalScaled_scaledCompose (by decide : 1 ≤ 4) (hGiter r).1 hGr0' (hφ _)]
  change AlgebraicGeometry.IsFiniteUnionArithProg
    {k : ℕ | ∀ a : Fin s, evalScaled (φ a) ((scaledMap 4 G)^[q * k + r] 0) = 0}
  rw [hset]
  by_cases hall : ∀ a : Fin s,
      {k : ℕ | evalScaled (ψ a) ((scaledMap 1 F1)^[k] 0) = 0} = Set.univ
  · have huniv :
        {k : ℕ | ∀ a : Fin s, evalScaled (ψ a) ((scaledMap 1 F1)^[k] 0) = 0} = Set.univ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro a; exact Set.eq_univ_iff_forall.mp (hall a) k
    rw [huniv]; exact AlgebraicGeometry.isFiniteUnionArithProg_univ
  · push Not at hall
    obtain ⟨a₀, ha₀⟩ := hall
    have hfin := (univ_or_finite_of_congr_id hF1_form (hψ a₀)).resolve_left ha₀
    exact AlgebraicGeometry.IsFiniteUnionArithProg.of_finite (hfin.subset fun k hk ↦ hk a₀)

end PoonenInterpolation

end PaperLib.EtaleDML

end
