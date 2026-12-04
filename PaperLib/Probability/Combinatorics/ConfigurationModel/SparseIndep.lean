module

public import PaperLib.Probability.Combinatorics.ConfigurationModel.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique

import PaperLib.Probability.Combinatorics.ConfigurationModel.BalancedColoringAnalytic
import PaperLib.Probability.Combinatorics.ConfigurationModel.Concentration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Conditioning Transfer and Independence Number Upper Bound

This module develops conditioning transfer and the independence-number upper bound for the
Frieze--Łuczak (1992) and Cooper--Frieze--Reed--Riordan (2002) asymptotic theorem on random
`r(n)`-regular simple graphs:

1. **Conditioning transfer**: relating `SimpleGraph.uniformPrescribedDegreeMeasure` to
   `SimpleGraph.configPairingMeasure` via the non-asymptotic simplicity lower bound
   `Real.exp (-r^2 / 4)`.
2. **Exact half-edge complement pairing bound & independence upper bound**: proving that for
   `r n → ∞` with `r n ≤ C * log n` and `Even (r n * n)`, the independence number satisfies
   `α(G) ≤ (1 + δ) * (2 * n * log (r n) / r n)` with probability tending to `1`.

## Main declarations

- `PaperLib.SimpleGraph.uniformPrescribedDegreeMeasure_real_eq_div_isSimplePairing`
- `PaperLib.SimpleGraph.uniformPrescribedDegreeMeasure_real_le_mul_exp_of_const`
- `PaperLib.SimpleGraph.eventually_log_pow_le_rpow`
- `PaperLib.SimpleGraph.nat_choose_le_exp_mul_div_pow`
- `PaperLib.SimpleGraph.uniformPairingMeasure_real_disjoint_image_le`
- `PaperLib.SimpleGraph.configPairingMeasure_real_isSimplePairing_indepSet_le`
- `PaperLib.SimpleGraph.tendsto_uniformPrescribedDegreeMeasure_indepNum_le`
-/

public section

namespace PaperLib.SimpleGraph

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Conditioning transfer and asymptotic log-power helper -/

section TransferAndAsymptotics

/-- **Conditioning transfer identity**: for any finite vertex type `V` and degree sequence `d`
with positive simplicity probability in `configPairingMeasure d`, the uniform measure on simple
graphs with degree sequence `d` satisfies
`P_{unif,d}(A) = P_{config,d}(IsSimplePairing ∧ G(σ) ∈ A) / P_{config,d}(IsSimplePairing)`. -/
theorem uniformPrescribedDegreeMeasure_real_eq_div_isSimplePairing
    {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ)
    [MeasurableSpace (Equiv.Perm (_root_.SimpleGraph.HalfEdge d))]
    [MeasurableSingletonClass (Equiv.Perm (_root_.SimpleGraph.HalfEdge d))]
    (A : Set (_root_.SimpleGraph V)) :
    (_root_.SimpleGraph.uniformPrescribedDegreeMeasure d).real A =
      (_root_.SimpleGraph.configPairingMeasure d).real
        {σ | _root_.SimpleGraph.IsSimplePairing σ ∧
          _root_.SimpleGraph.pairingToSimpleGraph σ ∈ A} /
      (_root_.SimpleGraph.configPairingMeasure d).real
        {σ | _root_.SimpleGraph.IsSimplePairing σ} := by
  have hmeasA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hmeasS : MeasurableSet {σ : Equiv.Perm (_root_.SimpleGraph.HalfEdge d) |
      _root_.SimpleGraph.IsSimplePairing σ} := (Set.toFinite _).measurableSet
  have hmeasMap : Measurable (_root_.SimpleGraph.pairingToSimpleGraph (d := d)) :=
    fun s _ ↦ (Set.toFinite _).measurableSet
  rw [measureReal_def, measureReal_def, measureReal_def,
    ← _root_.SimpleGraph.map_cond_isSimplePairing_configPairingMeasure d,
    Measure.map_apply hmeasMap hmeasA,
    ProbabilityTheory.cond_apply hmeasS,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

/-- **Regular conditioning transfer upper bound**: for `Even (n * r)` and `10000 * r ^ 3 ≤ n`,
any event `A` on `SimpleGraph (Fin n)` satisfies
`P_{unif,r}(A) ≤ exp(r^2 / 4) * P_{config,r}(IsSimplePairing ∧ G(σ) ∈ A)`. -/
theorem uniformPrescribedDegreeMeasure_real_le_mul_exp_of_const
    {n r : ℕ}
    [instMS : MeasurableSpace (Equiv.Perm (_root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r)))]
    [instMSC : MeasurableSingletonClass
      (Equiv.Perm (_root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r)))]
    (heven : Even (n * r)) (hL : 10000 * r ^ 3 ≤ n)
    (A : Set (_root_.SimpleGraph (Fin n))) :
    (_root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ r)).real A ≤
      Real.exp ((r : ℝ) ^ 2 / 4) *
        (_root_.SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ r)).real
          {σ | _root_.SimpleGraph.IsSimplePairing σ ∧
            _root_.SimpleGraph.pairingToSimpleGraph σ ∈ A} := by
  rw [uniformPrescribedDegreeMeasure_real_eq_div_isSimplePairing]
  have hsimp := _root_.SimpleGraph.configPairingMeasure_real_isSimplePairing_const_ge (Fin n)
    (by simpa using heven) (by simpa using hL)
  have hexp_pos : 0 < Real.exp (-(r : ℝ) ^ 2 / 4) := Real.exp_pos _
  have hdiv :
      (_root_.SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ r)).real
        {σ | _root_.SimpleGraph.IsSimplePairing σ ∧
          _root_.SimpleGraph.pairingToSimpleGraph σ ∈ A} /
      (_root_.SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ r)).real
        {σ | _root_.SimpleGraph.IsSimplePairing σ} ≤
      (_root_.SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ r)).real
        {σ | _root_.SimpleGraph.IsSimplePairing σ ∧
          _root_.SimpleGraph.pairingToSimpleGraph σ ∈ A} /
      Real.exp (-(r : ℝ) ^ 2 / 4) :=
    div_le_div_of_nonneg_left measureReal_nonneg hexp_pos hsimp
  refine hdiv.trans_eq ?_
  rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  congr 2; ring

/-- Standard asymptotic log-power bound: for every `k ≥ 1`, `p > 0`, and `c > 0`,
`(Real.log n) ^ k ≤ c * (n : ℝ) ^ p` eventually as `n → ∞`. -/
theorem eventually_log_pow_le_rpow {k : ℕ} (hk : 1 ≤ k) {p c : ℝ}
    (hp : 0 < p) (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, (Real.log (n : ℝ)) ^ k ≤ c * (n : ℝ) ^ p := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpk : 0 < p / (k : ℝ) := div_pos hp hkR
  have hc_pow : 0 < c ^ ((k : ℝ)⁻¹) := Real.rpow_pos_of_pos hc _
  have hlo := (isLittleO_log_rpow_atTop hpk).bound hc_pow
  have hnat : ∀ᶠ n : ℕ in Filter.atTop,
      ‖Real.log (n : ℝ)‖ ≤ c ^ ((k : ℝ)⁻¹) * ‖(n : ℝ) ^ (p / (k : ℝ))‖ :=
    Filter.Tendsto.eventually tendsto_natCast_atTop_atTop hlo
  filter_upwards [hnat, Filter.eventually_ge_atTop 2] with n hn hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hrpow_nn : 0 ≤ (n : ℝ) ^ (p / (k : ℝ)) := Real.rpow_nonneg hn_pos.le _
  rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn] at hn
  have hpow := pow_le_pow_left₀ hlog_nn hn k
  refine hpow.trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast (c ^ ((k : ℝ)⁻¹)), ← Real.rpow_mul hc.le,
    inv_mul_cancel₀ hkR.ne', Real.rpow_one, ← Real.rpow_natCast ((n : ℝ) ^ (p / (k : ℝ))),
    ← Real.rpow_mul hn_pos.le, div_mul_cancel₀ _ hkR.ne']

/-- Upper bound on binomial coefficients: `(n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k` for
`1 ≤ k`. -/
theorem nat_choose_le_exp_mul_div_pow {n k : ℕ} (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hdesc : n.choose k * k.factorial = n.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have hle_pow : n.descFactorial k ≤ n ^ k := Nat.descFactorial_le_pow n k
  have hR : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast hdesc.trans_le hle_pow
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hst := config_pow_div_exp_le_factorial k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hbase_pos : (0 : ℝ) < ((k : ℝ) / Real.exp 1) ^ k := by positivity
  calc (n.choose k : ℝ)
      ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := (le_div_iff₀ hfact_pos).mpr hR
    _ ≤ (n : ℝ) ^ k / ((k : ℝ) / Real.exp 1) ^ k :=
        div_le_div_of_nonneg_left (by positivity) hbase_pos hst
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
        rw [← div_pow]
        congr 1
        field_simp [hk_pos.ne', (Real.exp_pos 1).ne']

end TransferAndAsymptotics

/-! ### 2. Exact half-edge complement pairing bound and independence upper bound -/

section ComplementPairingAndIndep

private lemma card_pairingFinset_filter_disjoint_image_aux :
    ∀ a : ℕ, ∀ {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α),
      #A = a → Even (Fintype.card α) → 2 * a ≤ Fintype.card α →
      #((_root_.SimpleGraph.pairingFinset α).filter fun σ ↦ ∀ x ∈ A, σ x ∉ A) *
        ∏ j ∈ Finset.range a, (Fintype.card α - 1 - 2 * j) =
      #(_root_.SimpleGraph.pairingFinset α) *
        ∏ j ∈ Finset.range a, (Fintype.card α - a - j) := by
  intro a
  induction a with
  | zero =>
    intro α _ _ A hA _ _
    have hAe : A = ∅ := Finset.card_eq_zero.mp hA
    subst hAe
    simp
  | succ a ih =>
    intro α _ _ A hA heven h2a
    classical
    obtain ⟨m, hm⟩ := heven
    have hM : Fintype.card α = 2 * m := by omega
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := hA_ne
    let F : Finset (Equiv.Perm α) :=
      (_root_.SimpleGraph.pairingFinset α).filter fun σ ↦ ∀ x ∈ A, σ x ∉ A
    have hmaps : Set.MapsTo (fun σ : Equiv.Perm α ↦ σ x₀) (F : Set (Equiv.Perm α))
        ((Aᶜ : Finset α) : Set α) := by
      intro σ hσ
      exact Finset.mem_compl.mpr ((Finset.mem_filter.mp hσ).2 x₀ hx₀)
    have hpart : #F = ∑ y ∈ Aᶜ, #(F.filter fun σ ↦ σ x₀ = y) :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have hfiber : ∀ y ∈ Aᶜ,
        #(F.filter fun σ ↦ σ x₀ = y) *
          ∏ j ∈ Finset.range a, (Fintype.card α - 3 - 2 * j) =
        #(Finset.univ.filter fun τ : Equiv.Perm {x : α // x ∉ ({x₀, y} : Finset α)} ↦
            _root_.SimpleGraph.IsPairing τ) *
          ∏ j ∈ Finset.range a, (Fintype.card α - (a + 1) - (j + 1)) := by
      intro y hy
      have hynA : y ∉ A := Finset.mem_compl.mp hy
      have hx₀y : x₀ ≠ y := fun h ↦ hynA (h ▸ hx₀)
      let S : Finset α := {x₀, y}
      have hScard : #S = 2 := Finset.card_pair hx₀y
      let α' := {x : α // x ∉ S}
      have hcardα' : Fintype.card α' = Fintype.card α - 2 := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hScard]
      have heven' : Even (Fintype.card α') := ⟨m - 1, by omega⟩
      let A' : Finset α' := Finset.univ.filter fun z : α' ↦ z.1 ∈ A
      have hA'_card : #A' = a := by
        have hbij : #A' = #(A.erase x₀) := by
          refine Finset.card_bij (fun z _ ↦ z.1)
            (fun z hz ↦ Finset.mem_erase.mpr
              ⟨fun h ↦ z.2 (h ▸ Finset.mem_insert_self x₀ {y}),
                (Finset.mem_filter.mp hz).2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun z hz ↦ ?_)
          obtain ⟨hzne, hzA⟩ := Finset.mem_erase.mp hz
          have hzS : z ∉ S := by
            simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hzne, fun h ↦ hynA (h ▸ hzA)⟩
          exact ⟨⟨z, hzS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzA⟩, rfl⟩
        rw [hbij, Finset.card_erase_of_mem hx₀, hA]; omega
      let x₀S : {x : α // x ∈ S} := ⟨x₀, Finset.mem_insert_self x₀ {y}⟩
      let yS : {x : α // x ∈ S} :=
        ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩
      let ρ : Equiv.Perm {x : α // x ∈ S} := Equiv.swap x₀S yS
      have hx₀yS : x₀S ≠ yS := fun h ↦ hx₀y (congrArg Subtype.val h)
      have hρ : _root_.SimpleGraph.IsPairing ρ := by
        refine ⟨fun z ↦ Equiv.swap_apply_self x₀S yS z, fun z hz ↦ ?_⟩
        rcases Finset.mem_insert.mp z.2 with h1 | h2
        · have hz1 : z = x₀S := Subtype.ext h1
          rw [hz1, Equiv.swap_apply_left] at hz
          exact hx₀yS hz.symm
        · have hz2 : z = yS := Subtype.ext (Finset.mem_singleton.mp h2)
          rw [hz2, Equiv.swap_apply_right] at hz
          exact hx₀yS hz
      let F' : Finset (Equiv.Perm α') :=
        (_root_.SimpleGraph.pairingFinset α').filter fun τ ↦ ∀ z ∈ A', τ z ∉ A'
      have hcard_eq : #(F.filter fun σ ↦ σ x₀ = y) = #F' := by
        have hbij := _root_.SimpleGraph.bijOn_restrictPairingOnCompl (S := S) hρ
        refine Finset.card_bij (fun σ _ ↦ _root_.SimpleGraph.restrictPairingOnCompl S σ)
          (fun σ hσ ↦ ?_) (fun σ₁ hσ₁ σ₂ hσ₂ hEq ↦ ?_) (fun τ hτ ↦ ?_)
        · obtain ⟨hσF, hσx₀⟩ := Finset.mem_filter.mp hσ
          obtain ⟨hσP, hσA⟩ := Finset.mem_filter.mp hσF
          have hσP' := _root_.SimpleGraph.mem_pairingFinset.mp hσP
          have hag : ∀ z : {x : α // x ∈ S}, σ z.1 = (ρ z).1 := by
            intro z
            rcases Finset.mem_insert.mp z.2 with h1 | h2
            · have hz1 : z = x₀S := Subtype.ext h1
              rw [hz1, Equiv.swap_apply_left]; exact hσx₀
            · have hz2 : z = yS := Subtype.ext (Finset.mem_singleton.mp h2)
              rw [hz2, Equiv.swap_apply_right]
              exact hσP'.apply_eq_iff.mp hσx₀
          have hpres : ∀ x : α, σ x ∈ S ↔ x ∈ S := by
            intro x
            refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hag ⟨x, hx⟩]; exact (ρ ⟨x, hx⟩).2⟩
            have h := hag ⟨σ x, hx⟩
            rw [hσP'.apply_apply] at h
            exact h ▸ (ρ ⟨σ x, hx⟩).2
          have hτP : _root_.SimpleGraph.IsPairing
              (_root_.SimpleGraph.restrictPairingOnCompl S σ) := hbij.1 ⟨hσP', hag⟩
          refine Finset.mem_filter.mpr
            ⟨_root_.SimpleGraph.mem_pairingFinset.mpr hτP, fun z hz hmem ↦ ?_⟩
          have hzA : z.1 ∈ A := (Finset.mem_filter.mp hz).2
          have himgA : (_root_.SimpleGraph.restrictPairingOnCompl S σ z).1 ∈ A :=
            (Finset.mem_filter.mp hmem).2
          rw [_root_.SimpleGraph.restrictPairingOnCompl_apply hpres] at himgA
          exact hσA z.1 hzA himgA
        · have hag_of : ∀ σ ∈ F.filter (fun σ ↦ σ x₀ = y),
              _root_.SimpleGraph.IsPairing σ ∧
                ∀ z : {x : α // x ∈ S}, σ z.1 = (ρ z).1 := by
            intro σ hσ
            obtain ⟨hσF, hσx₀⟩ := Finset.mem_filter.mp hσ
            have hσP' := _root_.SimpleGraph.mem_pairingFinset.mp (Finset.mem_filter.mp hσF).1
            refine ⟨hσP', fun z ↦ ?_⟩
            rcases Finset.mem_insert.mp z.2 with h1 | h2
            · have hz1 : z = x₀S := Subtype.ext h1
              rw [hz1, Equiv.swap_apply_left]; exact hσx₀
            · have hz2 : z = yS := Subtype.ext (Finset.mem_singleton.mp h2)
              rw [hz2, Equiv.swap_apply_right]; exact hσP'.apply_eq_iff.mp hσx₀
          exact hbij.2.1 (hag_of σ₁ hσ₁) (hag_of σ₂ hσ₂) hEq
        · obtain ⟨hτP, hτA⟩ := Finset.mem_filter.mp hτ
          have hτP' := _root_.SimpleGraph.mem_pairingFinset.mp hτP
          let σ := _root_.SimpleGraph.extendPairing S ρ τ
          have hσP : _root_.SimpleGraph.IsPairing σ :=
            (_root_.SimpleGraph.isPairing_extendPairing_iff ρ τ).mpr ⟨hρ, hτP'⟩
          have hσx₀ : σ x₀ = y := by
            rw [_root_.SimpleGraph.extendPairing_apply_of_mem _ _
              (Finset.mem_insert_self x₀ {y})]
            change (Equiv.swap x₀S yS x₀S).1 = y
            rw [Equiv.swap_apply_left]
          have hσA : ∀ x ∈ A, σ x ∉ A := by
            intro x hx
            by_cases hxS : x ∈ S
            · rcases Finset.mem_insert.mp hxS with rfl | hxy
              · rwa [hσx₀]
              · exact (hynA (Finset.mem_singleton.mp hxy ▸ hx)).elim
            · rw [_root_.SimpleGraph.extendPairing_apply_of_not_mem _ _ hxS]
              intro hmemA
              exact hτA ⟨x, hxS⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemA⟩)
          refine ⟨σ, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr
              ⟨_root_.SimpleGraph.mem_pairingFinset.mpr hσP, hσA⟩, hσx₀⟩,
            _root_.SimpleGraph.restrictPairingOnCompl_extendPairing S ρ τ⟩
      have hih := ih A' hA'_card heven' (by omega)
      rw [hcardα'] at hih
      rw [hcard_eq]
      have hP_eq : #(_root_.SimpleGraph.pairingFinset α') =
          #(Finset.univ.filter fun τ : Equiv.Perm α' ↦ _root_.SimpleGraph.IsPairing τ) := by
        congr 1
      rw [← hP_eq]
      have hprod1 : ∏ j ∈ Finset.range a, (Fintype.card α - 3 - 2 * j) =
          ∏ j ∈ Finset.range a, (Fintype.card α - 2 - 1 - 2 * j) :=
        Finset.prod_congr rfl fun j _ ↦ by omega
      have hprod2 : ∏ j ∈ Finset.range a, (Fintype.card α - (a + 1) - (j + 1)) =
          ∏ j ∈ Finset.range a, (Fintype.card α - 2 - a - j) :=
        Finset.prod_congr rfl fun j _ ↦ by omega
      rw [hprod1, hprod2]
      exact hih
    have hP_step : ∀ y ∈ Aᶜ,
        #(Finset.univ.filter fun τ : Equiv.Perm {x : α // x ∉ ({x₀, y} : Finset α)} ↦
            _root_.SimpleGraph.IsPairing τ) * (Fintype.card α - 1) =
        #(_root_.SimpleGraph.pairingFinset α) := by
      intro y hy
      have hynA : y ∉ A := Finset.mem_compl.mp hy
      have hx₀y : x₀ ≠ y := fun h ↦ hynA (h ▸ hx₀)
      let S : Finset α := {x₀, y}
      have hcardα' : Fintype.card {x : α // x ∉ S} = 2 * (m - 1) := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair hx₀y, hM]; omega
      have hP_eq :
          #(Finset.univ.filter fun τ : Equiv.Perm {x : α // x ∉ S} ↦
            _root_.SimpleGraph.IsPairing τ) =
            #(_root_.SimpleGraph.pairingFinset {x : α // x ∉ S}) := by
        congr 1
      rw [hP_eq, _root_.SimpleGraph.card_pairingFinset_eq_prod hcardα',
        _root_.SimpleGraph.card_pairingFinset_eq_prod hM, hM]
      have hm_pos : 1 ≤ m := by omega
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hm_eq, Finset.prod_range_succ]
      congr 1; omega
    have hprod_split1 :
        ∏ j ∈ Finset.range (a + 1), (Fintype.card α - 1 - 2 * j) =
          (Fintype.card α - 1) * ∏ j ∈ Finset.range a, (Fintype.card α - 3 - 2 * j) := by
      rw [Finset.prod_range_succ']
      simp only [mul_zero, Nat.sub_zero, mul_comm (Fintype.card α - 1)]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ by omega
    have hprod_split2 :
        ∏ j ∈ Finset.range (a + 1), (Fintype.card α - (a + 1) - j) =
          (Fintype.card α - (a + 1)) *
            ∏ j ∈ Finset.range a, (Fintype.card α - (a + 1) - (j + 1)) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.sub_zero, mul_comm]
    have hAc_card : #Aᶜ = Fintype.card α - (a + 1) := by
      rw [Finset.card_compl, hA]
    change #F * ∏ j ∈ Finset.range (a + 1), (Fintype.card α - 1 - 2 * j) = _
    rw [hpart, hprod_split1, Finset.sum_mul]
    have hterm : ∀ y ∈ Aᶜ,
        #(F.filter fun σ ↦ σ x₀ = y) *
          ((Fintype.card α - 1) * ∏ j ∈ Finset.range a, (Fintype.card α - 3 - 2 * j)) =
        #(_root_.SimpleGraph.pairingFinset α) *
          ∏ j ∈ Finset.range a, (Fintype.card α - (a + 1) - (j + 1)) := by
      intro y hy
      calc #(F.filter fun σ ↦ σ x₀ = y) *
              ((Fintype.card α - 1) * ∏ j ∈ Finset.range a, (Fintype.card α - 3 - 2 * j))
          = (Fintype.card α - 1) * (#(F.filter fun σ ↦ σ x₀ = y) *
              ∏ j ∈ Finset.range a, (Fintype.card α - 3 - 2 * j)) := by ring
        _ = (Fintype.card α - 1) *
              (#(Finset.univ.filter fun τ :
                    Equiv.Perm {x : α // x ∉ ({x₀, y} : Finset α)} ↦
                  _root_.SimpleGraph.IsPairing τ) *
                ∏ j ∈ Finset.range a, (Fintype.card α - (a + 1) - (j + 1))) := by
              rw [hfiber y hy]
        _ = (#(Finset.univ.filter fun τ : Equiv.Perm {x : α // x ∉ ({x₀, y} : Finset α)} ↦
                _root_.SimpleGraph.IsPairing τ) * (Fintype.card α - 1)) *
              ∏ j ∈ Finset.range a, (Fintype.card α - (a + 1) - (j + 1)) := by ring
        _ = #(_root_.SimpleGraph.pairingFinset α) *
              ∏ j ∈ Finset.range a, (Fintype.card α - (a + 1) - (j + 1)) := by
              rw [hP_step y hy]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hAc_card, hprod_split2]
    ring

/-- **Half-edge complement pairing upper bound**: on any finite type `α` of even cardinality `M`
and subset `A ⊆ α` with `2 * #A ≤ M`,
`P_{pair}(∀ x ∈ A, σ x ∉ A) ≤ exp(-#A * (#A - 1) / (2 * M))`. -/
theorem uniformPairingMeasure_real_disjoint_image_le
    {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    (A : Finset α) (heven : Even (Fintype.card α)) (h2A : 2 * #A ≤ Fintype.card α) :
    (_root_.SimpleGraph.uniformPairingMeasure α).real {σ | ∀ x ∈ A, σ x ∉ A} ≤
      Real.exp (-((#A : ℝ) * ((#A : ℝ) - 1)) / (2 * (Fintype.card α : ℝ))) := by
  classical
  set a : ℕ := #A
  set M : ℕ := Fintype.card α
  rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
  · have hAe : A = ∅ := Finset.card_eq_zero.mp ha0
    subst hAe
    have hprob : (_root_.SimpleGraph.uniformPairingMeasure α).real Set.univ ≤ 1 := by
      have : IsProbabilityMeasure (_root_.SimpleGraph.uniformPairingMeasure α) :=
        _root_.SimpleGraph.isProbabilityMeasure_uniformPairingMeasure heven
      simp
    have hset : ({σ : Equiv.Perm α | ∀ x ∈ (∅ : Finset α), σ x ∉ (∅ : Finset α)} :
        Set (Equiv.Perm α)) = Set.univ := by ext σ; simp
    rw [hset]
    simpa [a, ha0] using hprob
  have hM_pos : 0 < M := by omega
  have hM_pos_R : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hP_pos : 0 < #(_root_.SimpleGraph.pairingFinset α) :=
    Finset.Nonempty.card_pos ((_root_.SimpleGraph.pairingFinset_nonempty_iff).mpr heven)
  have hid := card_pairingFinset_filter_disjoint_image_aux a A rfl heven h2A
  have hden_pos : (0 : ℝ) < (∏ j ∈ Finset.range a, (M - 1 - 2 * j) : ℕ) := by
    exact_mod_cast Finset.prod_pos fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj; omega
  have hmeas :
      (_root_.SimpleGraph.uniformPairingMeasure α).real {σ | ∀ x ∈ A, σ x ∉ A} =
        (#((_root_.SimpleGraph.pairingFinset α).filter fun σ ↦ ∀ x ∈ A, σ x ∉ A) : ℝ) /
        (#(_root_.SimpleGraph.pairingFinset α) : ℝ) := by
    have hset : ({σ : Equiv.Perm α | ∀ x ∈ A, σ x ∉ A} : Set (Equiv.Perm α)) =
        ((Finset.univ.filter fun σ : Equiv.Perm α ↦ ∀ x ∈ A, σ x ∉ A :
          Finset (Equiv.Perm α)) : Set (Equiv.Perm α)) := by ext σ; simp
    have hinter : _root_.SimpleGraph.pairingFinset α ∩
        Finset.univ.filter (fun σ : Equiv.Perm α ↦ ∀ x ∈ A, σ x ∉ A) =
        (_root_.SimpleGraph.pairingFinset α).filter (fun σ ↦ ∀ x ∈ A, σ x ∉ A) := by
      ext σ; simp
    rw [measureReal_def, _root_.SimpleGraph.uniformPairingMeasure_def, hset,
      ProbabilityTheory.uniformOn_apply_finset, hinter, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hid_R :
      (#((_root_.SimpleGraph.pairingFinset α).filter fun σ ↦ ∀ x ∈ A, σ x ∉ A) : ℝ) *
        ((∏ j ∈ Finset.range a, (M - 1 - 2 * j) : ℕ) : ℝ) =
      (#(_root_.SimpleGraph.pairingFinset α) : ℝ) *
        ((∏ j ∈ Finset.range a, (M - a - j) : ℕ) : ℝ) := by exact_mod_cast hid
  have hratio :
      (#((_root_.SimpleGraph.pairingFinset α).filter fun σ ↦ ∀ x ∈ A, σ x ∉ A) : ℝ) /
        (#(_root_.SimpleGraph.pairingFinset α) : ℝ) =
      ∏ j ∈ Finset.range a, (((M - a - j : ℕ) : ℝ) / ((M - 1 - 2 * j : ℕ) : ℝ)) := by
    rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
      div_eq_div_iff (Nat.cast_ne_zero.mpr hP_pos.ne') hden_pos.ne']
    exact hid_R.trans (mul_comm _ _)
  rw [hmeas, hratio]
  have hfac : ∀ j ∈ Finset.range a,
      (((M - a - j : ℕ) : ℝ) / ((M - 1 - 2 * j : ℕ) : ℝ)) ≤
        Real.exp (-(((a : ℝ) - 1 - (j : ℝ)) / (M : ℝ))) := by
    intro j hj
    have hj' : j < a := Finset.mem_range.mp hj
    have hd_pos : (0 : ℝ) < ((M - 1 - 2 * j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < M - 1 - 2 * j)
    have hd_le : ((M - 1 - 2 * j : ℕ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (by omega : M - 1 - 2 * j ≤ M)
    have hnum : ((M - a - j : ℕ) : ℝ) =
        ((M - 1 - 2 * j : ℕ) : ℝ) - ((a : ℝ) - 1 - (j : ℝ)) := by
      have h1 : M - a - j + (a - 1 - j) = M - 1 - 2 * j := by omega
      have h2 : ((a - 1 - j : ℕ) : ℝ) = (a : ℝ) - 1 - (j : ℝ) := by
        rw [Nat.cast_sub (by omega : j ≤ a - 1), Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
      have h3 : ((M - a - j : ℕ) : ℝ) + ((a - 1 - j : ℕ) : ℝ) =
          ((M - 1 - 2 * j : ℕ) : ℝ) := by
        exact_mod_cast h1
      linarith
    have hdiff_nn : 0 ≤ (a : ℝ) - 1 - (j : ℝ) := by
      have : (j : ℝ) ≤ (a : ℝ) - 1 := by
        have : j + 1 ≤ a := hj'
        have : (j : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast this
        linarith
      linarith
    calc (((M - a - j : ℕ) : ℝ) / ((M - 1 - 2 * j : ℕ) : ℝ))
        = 1 - ((a : ℝ) - 1 - (j : ℝ)) / ((M - 1 - 2 * j : ℕ) : ℝ) := by
            rw [hnum, sub_div, div_self hd_pos.ne']
      _ ≤ 1 - ((a : ℝ) - 1 - (j : ℝ)) / (M : ℝ) := by
            gcongr
      _ ≤ Real.exp (-(((a : ℝ) - 1 - (j : ℝ)) / (M : ℝ))) := by
            linarith [Real.add_one_le_exp (-(((a : ℝ) - 1 - (j : ℝ)) / (M : ℝ)))]
  calc ∏ j ∈ Finset.range a, (((M - a - j : ℕ) : ℝ) / ((M - 1 - 2 * j : ℕ) : ℝ))
      ≤ ∏ j ∈ Finset.range a, Real.exp (-(((a : ℝ) - 1 - (j : ℝ)) / (M : ℝ))) :=
        Finset.prod_le_prod₀ (fun j _ ↦ by positivity) hfac
    _ = Real.exp (∑ j ∈ Finset.range a, -(((a : ℝ) - 1 - (j : ℝ)) / (M : ℝ))) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (-((a : ℝ) * ((a : ℝ) - 1)) / (2 * (M : ℝ))) := by
        congr 1
        have hsum_nat : ∑ j ∈ Finset.range a, (a - 1 - j) = a * (a - 1) / 2 := by
          rw [Finset.sum_range_reflect (fun j ↦ j) a]
          have : ∑ j ∈ Finset.range a, j = a * (a - 1) / 2 := Finset.sum_range_id a
          simpa using this
        have hsum_R : ∑ j ∈ Finset.range a, ((a : ℝ) - 1 - (j : ℝ)) =
            (a : ℝ) * ((a : ℝ) - 1) / 2 := by
          have h2 : 2 * ∑ j ∈ Finset.range a, (a - 1 - j) = a * (a - 1) := by
            rw [hsum_nat, Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd]
          have h2R : (2 : ℝ) * ∑ j ∈ Finset.range a, ((a - 1 - j : ℕ) : ℝ) =
              (a : ℝ) * ((a : ℝ) - 1) := by
            have hcast : ((a * (a - 1) : ℕ) : ℝ) = (a : ℝ) * ((a : ℝ) - 1) := by
              rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
            rw [← hcast, ← Nat.cast_sum, ← Nat.cast_ofNat, ← Nat.cast_mul, h2]
          have hcongr : ∑ j ∈ Finset.range a, ((a : ℝ) - 1 - (j : ℝ)) =
              ∑ j ∈ Finset.range a, ((a - 1 - j : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj' := Finset.mem_range.mp hj
            rw [Nat.cast_sub (by omega : j ≤ a - 1), Nat.cast_sub (by omega : 1 ≤ a),
              Nat.cast_one]
          rw [hcongr]; linarith
        simp_rw [neg_div]
        rw [Finset.sum_neg_distrib, ← Finset.sum_div, hsum_R]
        ring

/-- **Configuration-model independent set upper bound**: in the `r`-regular configuration model on
`Fin n` with `Even (n * r)`, any vertex subset `S` with `2 * #S ≤ n` satisfies
`P_{config,r}(IsSimplePairing σ ∧ IsIndepSet (G σ) S) ≤ exp(-#S * (#S * r - 1) / (2 * n))`. -/
theorem configPairingMeasure_real_isSimplePairing_indepSet_le
    {n r : ℕ}
    [instMS : MeasurableSpace (Equiv.Perm (_root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r)))]
    [instMSC : MeasurableSingletonClass
      (Equiv.Perm (_root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r)))]
    (hr : 1 ≤ r) (heven : Even (n * r))
    (S : Finset (Fin n)) (h2S : 2 * #S ≤ n) :
    (_root_.SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ r)).real
        {σ | _root_.SimpleGraph.IsSimplePairing σ ∧
          (_root_.SimpleGraph.pairingToSimpleGraph σ).IsIndepSet (S : Set (Fin n))} ≤
      Real.exp (-((#S : ℝ) * ((#S : ℝ) * (r : ℝ) - 1)) / (2 * (n : ℝ))) := by
  classical
  let H := _root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r)
  let A : Finset H := Finset.univ.filter fun x : H ↦ x.1 ∈ S
  have hcard_H : Fintype.card H = n * r := by simp [H]
  have hcard_A : #A = #S * r := by
    have hbij : #A = #(S ×ˢ (Finset.univ : Finset (Fin r))) := by
      refine Finset.card_bij (fun x _ ↦ (x.1, x.2))
        (fun x hx ↦ Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hx).2, Finset.mem_univ _⟩)
        (fun x₁ _ x₂ _ h ↦ by
          rcases x₁ with ⟨v₁, j₁⟩; rcases x₂ with ⟨v₂, j₂⟩
          simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl)
        (fun p hp ↦ ⟨⟨p.1, p.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_product.mp hp).1⟩, rfl⟩)
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hsub : {σ : Equiv.Perm H | _root_.SimpleGraph.IsSimplePairing σ ∧
      (_root_.SimpleGraph.pairingToSimpleGraph σ).IsIndepSet (S : Set (Fin n))} ⊆
      {σ : Equiv.Perm H | ∀ x ∈ A, σ x ∉ A} := by
    rintro σ ⟨hsimp, hind⟩ x hx hσx
    have hxS : x.1 ∈ S := (Finset.mem_filter.mp hx).2
    have hσxS : (σ x).1 ∈ S := (Finset.mem_filter.mp hσx).2
    have hne : x.1 ≠ (σ x).1 := (hsimp.2.1 x).symm
    have hadj : (_root_.SimpleGraph.pairingToSimpleGraph σ).Adj x.1 (σ x).1 :=
      hsimp.1.pairingToSimpleGraph_adj.mpr ⟨hne, x.2, rfl⟩
    exact hind hxS hσxS hne hadj
  have : IsProbabilityMeasure (_root_.SimpleGraph.uniformPairingMeasure H) :=
    _root_.SimpleGraph.isProbabilityMeasure_uniformPairingMeasure (hcard_H ▸ heven)
  have hmono :
      (_root_.SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ r)).real
          {σ | _root_.SimpleGraph.IsSimplePairing σ ∧
            (_root_.SimpleGraph.pairingToSimpleGraph σ).IsIndepSet (S : Set (Fin n))} ≤
        (_root_.SimpleGraph.uniformPairingMeasure H).real {σ | ∀ x ∈ A, σ x ∉ A} := by
    rw [_root_.SimpleGraph.configPairingMeasure_eq_uniformPairingMeasure]
    exact measureReal_mono hsub
  have hbound := uniformPairingMeasure_real_disjoint_image_le A
    (hcard_H ▸ heven) (by rw [hcard_A, hcard_H, ← mul_assoc]; exact Nat.mul_le_mul_right r h2S)
  refine hmono.trans (hbound.trans_eq ?_)
  rw [hcard_A, hcard_H]
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  congr 1; push_cast; field_simp [hr_ne]

/-- **Asymptotic independence number upper bound**: for any `C > 0`, degree sequence
`r : ℕ → ℕ` with `Even (r n * n)` eventually, `r n → ∞`, and `r n ≤ C * log n` eventually,
and every `δ > 0`, `P_{unif,r(n)}(α(G) ≤ (1 + δ) * (2 * n * log (r n) / r n)) → 1`. -/
theorem tendsto_uniformPrescribedDegreeMeasure_indepNum_le
    {C : ℝ} (hC : 0 < C) (r : ℕ → ℕ)
    (heven : ∀ᶠ n in Filter.atTop, Even (r n * n))
    (hr_inf : Filter.Tendsto r Filter.atTop Filter.atTop)
    (hr_log : ∀ᶠ n in Filter.atTop, (r n : ℝ) ≤ C * Real.log (n : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun n ↦
        (_root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ r n)).real
          {G : _root_.SimpleGraph (Fin n) |
            (G.indepNum : ℝ) ≤ (1 + δ) * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ))})
      Filter.atTop (nhds 1) := by
  -- Show the complementary failure probability tends to `0`.
  set δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hfail :
      Filter.Tendsto
        (fun n ↦
          (_root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ r n)).real
            {G : _root_.SimpleGraph (Fin n) |
              (1 + δ') * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ)) <
                (G.indepNum : ℝ)})
        Filter.atTop (nhds 0) := by
    have hlog3 := eventually_log_pow_le_rpow (k := 3) (by omega) (p := 1)
      (c := (10000 * C ^ 3)⁻¹) zero_lt_one (by positivity)
    have hlog2 := eventually_log_pow_le_rpow (k := 2) (by omega) (p := 1 / 2)
      (c := (4 * C ^ 2)⁻¹) (by norm_num) (by positivity)
    have hlog1 := eventually_log_pow_le_rpow (k := 1) (by omega) (p := 1 / 2)
      (c := (16 * C)⁻¹) (by norm_num) (by positivity)
    have hr_large : ∀ᶠ n in Filter.atTop,
        max 100 (Nat.ceil (Real.exp (16 / δ'))) ≤ r n :=
      hr_inf.eventually_ge_atTop _
    have hlog_r_le_r : ∀ᶠ n in Filter.atTop,
        Real.log (r n : ℝ) ≤ (1 / 16) * (r n : ℝ) := by
      have hlo := eventually_log_pow_le_rpow (k := 1) (by omega) (p := 1)
        (c := 1 / 16) zero_lt_one (by norm_num)
      filter_upwards [hr_inf.eventually hlo] with n hn
      simpa using hn
    have hev : ∀ᶠ n in Filter.atTop,
        (_root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ r n)).real
          {G : _root_.SimpleGraph (Fin n) |
            (1 + δ') * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ)) <
              (G.indepNum : ℝ)} ≤
        Real.exp (-(n : ℝ) ^ (1 / 4 : ℝ)) := by
      filter_upwards [heven, hr_log, hlog3, hlog2, hlog1, hr_large, hlog_r_le_r,
        Filter.eventually_ge_atTop 100] with n hev_n hrl hl3 hl2 hl1 hrlarge hlr hn100
      have hr_ge100 : 100 ≤ r n := le_trans (le_max_left _ _) hrlarge
      have hr_pos : (0 : ℝ) < (r n : ℝ) := by exact_mod_cast (by omega : 0 < r n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlogr_ge : 16 / δ' ≤ Real.log (r n : ℝ) := by
        have h1 : Real.exp (16 / δ') ≤ (r n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hrlarge))
        calc 16 / δ' = Real.log (Real.exp (16 / δ')) := (Real.log_exp _).symm
          _ ≤ Real.log (r n : ℝ) := Real.log_le_log (Real.exp_pos _) h1
      have hlogr_pos : 0 < Real.log (r n : ℝ) := lt_of_lt_of_le (by positivity) hlogr_ge
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hL : 10000 * (r n) ^ 3 ≤ n := by
        have hR : 10000 * (r n : ℝ) ^ 3 ≤ (n : ℝ) := by
          calc 10000 * (r n : ℝ) ^ 3
              ≤ 10000 * (C * Real.log (n : ℝ)) ^ 3 := by gcongr
            _ = (10000 * C ^ 3) * (Real.log (n : ℝ)) ^ 3 := by ring
            _ ≤ (10000 * C ^ 3) * ((10000 * C ^ 3)⁻¹ * (n : ℝ) ^ (1 : ℝ)) := by
                  gcongr
            _ = (n : ℝ) := by rw [Real.rpow_one]; field_simp [hC.ne']
        exact_mod_cast hR
      have hev_nr : Even (n * r n) := by rwa [mul_comm]
      set k : ℕ := Nat.ceil ((1 + δ') * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ)))
      have hk_ge : (1 + δ') * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ)) ≤ (k : ℝ) :=
        Nat.le_ceil _
      have hk_pos : 1 ≤ k := by
        have : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_ge
        exact_mod_cast this
      have hk_le :
          (k : ℝ) ≤ (1 + δ') * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ)) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h2k_le_n : 2 * k ≤ n := by
        have h1 :
            (1 + δ') * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ)) ≤ (n : ℝ) / 4 := by
          have hδ'1 : 1 + δ' ≤ 2 := by linarith [min_le_right δ 1]
          have h2 : 2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ) ≤ (n : ℝ) / 8 := by
            rw [div_le_iff₀ hr_pos]; nlinarith
          nlinarith
        have h2 : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by
          have hn100R : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
          linarith
        exact_mod_cast h2
      let H := _root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r n)
      let _ : MeasurableSpace (Equiv.Perm H) := ⊤
      have : MeasurableSingletonClass (Equiv.Perm H) := ⟨fun _ ↦ trivial⟩
      have htrans := uniformPrescribedDegreeMeasure_real_le_mul_exp_of_const hev_nr hL
        {G : _root_.SimpleGraph (Fin n) |
          (1 + δ') * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ)) < (G.indepNum : ℝ)}
      -- Any graph with `indepNum > (1+δ') * ...` has an independent set of size `k`.
      let μ := _root_.SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ r n)
      have : IsProbabilityMeasure μ :=
        _root_.SimpleGraph.isProbabilityMeasure_configPairingMeasure (by simpa using hev_nr)
      have hsub_union :
          {σ : Equiv.Perm H | _root_.SimpleGraph.IsSimplePairing σ ∧
            (1 + δ') * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ)) <
              ((_root_.SimpleGraph.pairingToSimpleGraph σ).indepNum : ℝ)} ⊆
          ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            {σ : Equiv.Perm H | _root_.SimpleGraph.IsSimplePairing σ ∧
              (_root_.SimpleGraph.pairingToSimpleGraph σ).IsIndepSet (S : Set (Fin n))} := by
        rintro σ ⟨hsimp, hα⟩
        have hk_le_α : k ≤ (_root_.SimpleGraph.pairingToSimpleGraph σ).indepNum :=
          Nat.ceil_le.mpr hα.le
        obtain ⟨T, hT⟩ :=
          (_root_.SimpleGraph.pairingToSimpleGraph σ).exists_isNIndepSet_indepNum
        obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq (hT.card_eq.symm ▸ hk_le_α)
        refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩) ?_
        exact ⟨hsimp, hT.isIndepSet.mono (Finset.coe_subset.mpr hST)⟩
      have hunion :
          μ.real {σ : Equiv.Perm H | _root_.SimpleGraph.IsSimplePairing σ ∧
            (1 + δ') * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ)) <
              ((_root_.SimpleGraph.pairingToSimpleGraph σ).indepNum : ℝ)} ≤
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            μ.real {σ : Equiv.Perm H | _root_.SimpleGraph.IsSimplePairing σ ∧
              (_root_.SimpleGraph.pairingToSimpleGraph σ).IsIndepSet (S : Set (Fin n))} :=
        (measureReal_mono hsub_union (measure_ne_top μ _)).trans
          (measureReal_biUnion_finset_le _ _)
      have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          μ.real {σ : Equiv.Perm H | _root_.SimpleGraph.IsSimplePairing σ ∧
            (_root_.SimpleGraph.pairingToSimpleGraph σ).IsIndepSet (S : Set (Fin n))} ≤
          Real.exp (-((k : ℝ) * ((k : ℝ) * (r n : ℝ) - 1)) / (2 * (n : ℝ))) := by
        intro S hS
        have hSc : #S = k := (Finset.mem_powersetCard.mp hS).2
        simpa [hSc] using configPairingMeasure_real_isSimplePairing_indepSet_le
          (by omega : 1 ≤ r n) hev_nr S (by omega)
      have hsum_le :
          μ.real {σ : Equiv.Perm H | _root_.SimpleGraph.IsSimplePairing σ ∧
            (1 + δ') * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ)) <
              ((_root_.SimpleGraph.pairingToSimpleGraph σ).indepNum : ℝ)} ≤
          (n.choose k : ℝ) *
            Real.exp (-((k : ℝ) * ((k : ℝ) * (r n : ℝ) - 1)) / (2 * (n : ℝ))) := by
        refine hunion.trans ((Finset.sum_le_sum hterm).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin]
      -- Exponent calculation: `r^2/4 + k*(1 + log(n/k) - (k*r - 1)/(2*n)) ≤ -n^(1/4)`.
      have hk_pos_R : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      have hchoose_exp :
          (n.choose k : ℝ) ≤ Real.exp ((k : ℝ) * (1 + Real.log ((n : ℝ) / (k : ℝ)))) := by
        have h1 := nat_choose_le_exp_mul_div_pow (n := n) hk_pos
        refine h1.trans_eq ?_
        have hbase_pos : 0 < Real.exp 1 * (n : ℝ) / (k : ℝ) := by positivity
        rw [← Real.exp_log hbase_pos, ← Real.exp_nat_mul]
        congr 1
        rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (div_pos hn_pos hk_pos_R).ne',
          Real.log_exp]
      have hlog_nk : Real.log ((n : ℝ) / (k : ℝ)) ≤ Real.log (r n : ℝ) := by
        refine Real.log_le_log (div_pos hn_pos hk_pos_R) ?_
        rw [div_le_iff₀ hk_pos_R]
        have h1 :
            (n : ℝ) ≤ (r n : ℝ) * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ)) := by
          rw [mul_div_cancel₀ _ hr_pos.ne']
          have hlogr1 : 1 ≤ Real.log (r n : ℝ) := by
            have : (16 : ℝ) ≤ 16 / δ' := by
              rw [le_div_iff₀ hδ'_pos]; linarith [min_le_right δ 1]
            linarith
          nlinarith
        have h2 : 2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ) ≤ (k : ℝ) := by
          have : 0 ≤ δ' * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ)) := by positivity
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hr_pos.le)
      have hkr_2n :
          (1 + δ') * Real.log (r n : ℝ) ≤ (k : ℝ) * (r n : ℝ) / (2 * (n : ℝ)) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
        have hmul := mul_le_mul_of_nonneg_right hk_ge hr_pos.le
        rw [mul_assoc, div_mul_cancel₀ _ hr_pos.ne'] at hmul
        linarith
      have h1_div_2n : (1 : ℝ) / (2 * (n : ℝ)) ≤ 1 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        rw [div_le_one (by positivity)]; linarith
      have hbracket :
          1 + Real.log ((n : ℝ) / (k : ℝ)) - ((k : ℝ) * (r n : ℝ) - 1) / (2 * (n : ℝ)) ≤
            -(δ' / 2) * Real.log (r n : ℝ) := by
        have hsub_eq : ((k : ℝ) * (r n : ℝ) - 1) / (2 * (n : ℝ)) =
            (k : ℝ) * (r n : ℝ) / (2 * (n : ℝ)) - 1 / (2 * (n : ℝ)) := sub_div _ _ _
        rw [hsub_eq]
        have h2_le : 2 ≤ (δ' / 2) * Real.log (r n : ℝ) := by
          have := mul_le_mul_of_nonneg_left hlogr_ge (by positivity : (0 : ℝ) ≤ δ' / 2)
          rw [show (δ' / 2) * (16 / δ') = 8 by field_simp [hδ'_pos.ne']; ring] at this
          linarith
        linarith
      have hkr_lb :
          2 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) * (δ' / 2) * Real.log (r n : ℝ) := by
        have h1 : 16 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / (r n : ℝ) := by
          rw [le_div_iff₀ hr_pos]
          have hrl1 : (r n : ℝ) ≤ (1 / 16) * (n : ℝ) ^ (1 / 2 : ℝ) := by
            calc (r n : ℝ) ≤ C * Real.log (n : ℝ) := hrl
              _ = C * (Real.log (n : ℝ)) ^ 1 := by rw [pow_one]
              _ ≤ C * ((16 * C)⁻¹ * (n : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
              _ = (1 / 16) * (n : ℝ) ^ (1 / 2 : ℝ) := by field_simp [hC.ne']
          have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          calc 16 * (n : ℝ) ^ (1 / 2 : ℝ) * (r n : ℝ)
              ≤ 16 * (n : ℝ) ^ (1 / 2 : ℝ) *
                  ((1 / 16) * (n : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
            _ = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by ring
            _ = (n : ℝ) := hsq
        have h2 : ((n : ℝ) / (r n : ℝ)) * Real.log (r n : ℝ) ≤ (k : ℝ) := by
          have : 0 ≤ δ' * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ)) := by positivity
          have hpos_t : 0 ≤ ((n : ℝ) / (r n : ℝ)) * Real.log (r n : ℝ) := by positivity
          linarith [show 2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ) =
            2 * (((n : ℝ) / (r n : ℝ)) * Real.log (r n : ℝ)) by ring]
        have h3 : 8 ≤ (δ' / 2) * Real.log (r n : ℝ) := by
          have := mul_le_mul_of_nonneg_left hlogr_ge (by positivity : (0 : ℝ) ≤ δ' / 2)
          rwa [show (δ' / 2) * (16 / δ') = 8 by field_simp [hδ'_pos.ne']; ring] at this
        have hlogr1 : 1 ≤ Real.log (r n : ℝ) := by
          have : (16 : ℝ) ≤ 16 / δ' := by
            rw [le_div_iff₀ hδ'_pos]; linarith [min_le_right δ 1]
          linarith
        calc 2 * (n : ℝ) ^ (1 / 2 : ℝ)
            ≤ 16 * (n : ℝ) ^ (1 / 2 : ℝ) * 1 := by
                linarith [Real.rpow_nonneg hn_pos.le (1 / 2 : ℝ)]
          _ ≤ ((n : ℝ) / (r n : ℝ)) * Real.log (r n : ℝ) :=
                mul_le_mul h1 hlogr1 zero_le_one (by positivity)
          _ ≤ (k : ℝ) * 1 := by linarith
          _ ≤ (k : ℝ) * ((δ' / 2) * Real.log (r n : ℝ)) :=
                mul_le_mul_of_nonneg_left (by linarith) hk_pos_R.le
          _ = (k : ℝ) * (δ' / 2) * Real.log (r n : ℝ) := by ring
      have hr2_ub : (r n : ℝ) ^ 2 / 4 ≤ (n : ℝ) ^ (1 / 2 : ℝ) / 16 := by
        calc (r n : ℝ) ^ 2 / 4
            ≤ (C * Real.log (n : ℝ)) ^ 2 / 4 := by gcongr
          _ = (C ^ 2 / 4) * (Real.log (n : ℝ)) ^ 2 := by ring
          _ ≤ (C ^ 2 / 4) * ((4 * C ^ 2)⁻¹ * (n : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
          _ = (n : ℝ) ^ (1 / 2 : ℝ) / 16 := by field_simp [hC.ne']; ring
      have hn14_le_12 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      refine htrans.trans ?_
      calc Real.exp ((r n : ℝ) ^ 2 / 4) *
              μ.real {σ : Equiv.Perm H | _root_.SimpleGraph.IsSimplePairing σ ∧
                (1 + δ') * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ)) <
                  ((_root_.SimpleGraph.pairingToSimpleGraph σ).indepNum : ℝ)}
          ≤ Real.exp ((r n : ℝ) ^ 2 / 4) *
              ((n.choose k : ℝ) *
                Real.exp (-((k : ℝ) * ((k : ℝ) * (r n : ℝ) - 1)) / (2 * (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
        _ ≤ Real.exp ((r n : ℝ) ^ 2 / 4) *
              (Real.exp ((k : ℝ) * (1 + Real.log ((n : ℝ) / (k : ℝ)))) *
                Real.exp (-((k : ℝ) * ((k : ℝ) * (r n : ℝ) - 1)) / (2 * (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hchoose_exp (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp ((r n : ℝ) ^ 2 / 4 +
              (k : ℝ) * (1 + Real.log ((n : ℝ) / (k : ℝ)) -
                ((k : ℝ) * (r n : ℝ) - 1) / (2 * (n : ℝ)))) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((r n : ℝ) ^ 2 / 4 + (k : ℝ) * (-(δ' / 2) * Real.log (r n : ℝ))) := by
            gcongr
        _ ≤ Real.exp (-(n : ℝ) ^ (1 / 4 : ℝ)) := by
            gcongr
            linarith [show (k : ℝ) * (-(δ' / 2) * Real.log (r n : ℝ)) =
              -((k : ℝ) * (δ' / 2) * Real.log (r n : ℝ)) by ring,
              Real.rpow_nonneg hn_pos.le (1 / 2 : ℝ)]
    have hexp0 : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) ^ (1 / 4 : ℝ)))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp <| Filter.tendsto_neg_atTop_atBot.comp <|
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hev hexp0
  -- Convert failure probability tending to `0` into success probability tending to `1`.
  have hprob_inst : ∀ᶠ n in Filter.atTop,
      IsProbabilityMeasure
        (_root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ r n)) := by
    have hlog3 := eventually_log_pow_le_rpow (k := 3) (by omega) (p := 1)
      (c := (10000 * C ^ 3)⁻¹) zero_lt_one (by positivity)
    filter_upwards [heven, hr_log, hlog3, hr_inf.eventually_ge_atTop 1,
      Filter.eventually_ge_atTop 2] with n hev_n hrl hl3 hr1 hn2
    have hL : 10000 * (r n) ^ 3 ≤ n := by
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hR : 10000 * (r n : ℝ) ^ 3 ≤ (n : ℝ) := by
        calc 10000 * (r n : ℝ) ^ 3
            ≤ 10000 * (C * Real.log (n : ℝ)) ^ 3 := by gcongr
          _ = (10000 * C ^ 3) * (Real.log (n : ℝ)) ^ 3 := by ring
          _ ≤ (10000 * C ^ 3) * ((10000 * C ^ 3)⁻¹ * (n : ℝ) ^ (1 : ℝ)) := by gcongr
          _ = (n : ℝ) := by rw [Real.rpow_one]; field_simp [hC.ne']
      exact_mod_cast hR
    let H := _root_.SimpleGraph.HalfEdge (fun _ : Fin n ↦ r n)
    let _ : MeasurableSpace (Equiv.Perm H) := ⊤
    have : MeasurableSingletonClass (Equiv.Perm H) := ⟨fun _ ↦ trivial⟩
    have hsimp := _root_.SimpleGraph.configPairingMeasure_real_isSimplePairing_const_ge (Fin n)
      (by simpa [mul_comm] using hev_n) (by simpa using hL)
    have hpos : 0 < (_root_.SimpleGraph.configPairingMeasure (fun _ : Fin n ↦ r n)).real
        {σ | _root_.SimpleGraph.IsSimplePairing σ} :=
      lt_of_lt_of_le (Real.exp_pos _) hsimp
    have hne_simp : {σ : Equiv.Perm H | _root_.SimpleGraph.IsSimplePairing σ}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, measureReal_empty] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨σ, hσ⟩ := hne_simp
    have hne : (_root_.SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ r n)).Nonempty :=
      ⟨_root_.SimpleGraph.pairingToSimpleGraph σ,
        hσ.pairingToSimpleGraph_mem_prescribedDegreeSet⟩
    exact _root_.SimpleGraph.isProbabilityMeasure_uniformPrescribedDegreeMeasure hne
  have h1sub : Filter.Tendsto
      (fun n ↦ 1 -
        (_root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ r n)).real
          {G : _root_.SimpleGraph (Fin n) |
            (1 + δ') * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ)) < (G.indepNum : ℝ)})
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hfail
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1sub tendsto_const_nhds ?_ ?_
  · filter_upwards [hprob_inst, hr_inf.eventually_ge_atTop 2] with n hprob hr2
    set μ := _root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ r n)
    have : IsProbabilityMeasure μ := hprob
    set B : Set (_root_.SimpleGraph (Fin n)) := {G |
      (1 + δ') * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ)) < (G.indepNum : ℝ)}
    set A : Set (_root_.SimpleGraph (Fin n)) := {G |
      (G.indepNum : ℝ) ≤ (1 + δ) * (2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ))}
    have hcompl_sub : Bᶜ ⊆ A := by
      intro G hG
      simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hG
      have hlogr_nn : 0 ≤ Real.log (r n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r n))
      have hmul_nn : 0 ≤ 2 * (n : ℝ) * Real.log (r n : ℝ) / (r n : ℝ) := by positivity
      exact hG.trans (mul_le_mul_of_nonneg_right (by linarith) hmul_nn)
    have hdisj : Disjoint B Bᶜ := disjoint_compl_right
    have hunion_eq : μ.real B + μ.real Bᶜ = 1 := by
      rw [← measureReal_union hdisj (Set.toFinite _).measurableSet, Set.union_compl_self,
        probReal_univ]
    have hle : μ.real Bᶜ ≤ μ.real A := measureReal_mono hcompl_sub
    linarith
  · filter_upwards [hprob_inst] with n hprob
    have : IsProbabilityMeasure
        (_root_.SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n ↦ r n)) := hprob
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

end ComplementPairingAndIndep


end PaperLib.SimpleGraph
