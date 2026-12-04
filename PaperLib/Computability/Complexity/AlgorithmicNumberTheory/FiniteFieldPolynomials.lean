module

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import Mathlib.Basic.Real.Basic

import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Finite-Field Polynomial Algorithms

This module formalizes four algorithmic results for univariate polynomials over finite fields
following Victor Shoup's *A Computational Introduction to Number Theory and Algebra*:

1. **Distinct-degree factorization halt criterion**: a positive-degree polynomial `f ∈ F[X]` over
   a finite field `F` of cardinality `q` is irreducible if and only if
   `IsCoprime f (X ^ (q ^ k) - X)` for every `k` with `1 ≤ k` and `2 * k ≤ f.natDegree`.
2. **Probabilistic polynomial composition testing**: testing whether `f = g(h)` by checking the
   degree bound `f.natDegree ≤ g.natDegree * h.natDegree` and evaluating at `t` independent uniform
   points of `F` has perfect completeness and false-acceptance probability at most `2⁻ᵗ` whenever
   `2 * g.natDegree * h.natDegree ≤ |F|` (in particular detection rate at least `999 / 1000` for
   `t = 10` over `ZMod p`).
3. **Uniform generation of monic irreducible polynomials**: in a degree-`ℓ` finite field extension
   `E / F`, every monic irreducible polynomial `g ∈ F[X]` of degree `ℓ` is the minimal polynomial
   of exactly `ℓ` primitive elements of `E`, and at least half of all elements of `E` have minimal
   polynomial of degree `ℓ`. Conditioning a uniform sample `α ∈ E` on
   `(minpoly F α).natDegree = ℓ` therefore produces an exact uniform monic irreducible polynomial
   of degree `ℓ` with acceptance probability at least `1 / 2`.
4. **Minimal polynomial via power projection and evaluation**: in a nontrivial finite-dimensional
   commutative `F`-algebra `A` (in particular `AdjoinRoot f` for monic `f` of positive degree),
   linear-recurrence annihilation along a projected power sequence `k ↦ φ (α ^ k)` reduces to a
   finite prefix of length `2 * d`, monic divisors of `minpoly F α` are certified by evaluating
   `aeval α h = 0`, and there always exists a separating dual functional `φ : A →ₗ[F] F` whose
   projected-sequence annihilator ideal equals `(minpoly F α)`.

## Main declarations

* `PaperLib.Computability.distinct_degree_factorization_halt_irreducible`,
  `PaperLib.Computability.irreducible_iff_coprime_X_pow_card_pow_sub_X`: exact DDF halt criterion.
* `PaperLib.Computability.compTestAccepts`,
  `PaperLib.Computability.probabilistic_composition_test_soundness`,
  `PaperLib.Computability.probabilistic_composition_test_zmod`: randomized composition test
  `f = g(h)`.
* `PaperLib.Computability.primitiveExtensionElements`,
  `PaperLib.Computability.card_minpoly_fiber_eq_degree`,
  `PaperLib.Computability.card_primitiveExtensionElements_eq_mul`,
  `PaperLib.Computability.uniform_random_monic_irreducible_via_extension`,
  `PaperLib.Computability.two_mul_card_primitiveExtensionElements_ge_card`,
  `PaperLib.Computability.exists_uniform_monic_irreducible_via_adjoinRoot`: exact uniform
  sampling of degree-`ℓ` monic irreducible polynomials (`Polynomial.monicIrreduciblesFinset`).
* `PaperLib.Computability.powerProjection`, `PaperLib.Computability.evalLinearSequence`,
  `PaperLib.Computability.evalLinearSequence_powerProjection`,
  `PaperLib.Computability.eq_minpoly_iff_aeval_eq_zero_of_monic_dvd`,
  `PaperLib.Computability.powerProjection_annihilator_iff_prefix`,
  `PaperLib.Computability.exists_dual_annihilator_eq_minpoly`,
  `PaperLib.Computability.adjoinRoot_minpoly_powerProjection`: power-projection minimal
  polynomial theory.

## References

* Victor Shoup, *A Computational Introduction to Number Theory and Algebra*, 2nd edition,
  Cambridge University Press, 2009.
-/

public section

namespace PaperLib.Computability

open Polynomial
open scoped BigOperators

/-! ### Distinct-degree factorization halt criterion -/

section DistinctDegreeFactorization

/-- **Distinct-degree factorization halt criterion**: if a positive-degree polynomial `f` over a
finite field `F` is coprime to `X ^ (|F| ^ k) - X` for every `1 ≤ k` with `2 * k ≤ f.natDegree`,
then `f` is irreducible. -/
theorem distinct_degree_factorization_halt_irreducible {F : Type*} [Field F] [Fintype F]
    {f : F[X]} (hf_deg : 0 < f.natDegree)
    (hcop : ∀ k : ℕ, 1 ≤ k → 2 * k ≤ f.natDegree →
      IsCoprime f (X ^ (Fintype.card F ^ k) - X)) :
    Irreducible f := by
  have hf_ne : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hf_deg
  have hf_not_unit : ¬ IsUnit f := by
    rw [Polynomial.isUnit_iff_degree_eq_zero]
    intro hdeg
    have : f.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hdeg.le
    omega
  refine ⟨hf_not_unit, fun a b hab ↦ ?_⟩
  by_contra h
  push Not at h
  obtain ⟨ha_nu, hb_nu⟩ := h
  have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hf_ne)
  have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hf_ne)
  have ha_pos : 0 < a.natDegree := by
    by_contra h0
    have h0' : a.natDegree = 0 := by omega
    exact ha_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
      ((Polynomial.degree_eq_natDegree ha_ne).trans (by simp [h0'])))
  have hb_pos : 0 < b.natDegree := by
    by_contra h0
    have h0' : b.natDegree = 0 := by omega
    exact hb_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
      ((Polynomial.degree_eq_natDegree hb_ne).trans (by simp [h0'])))
  have hsum : a.natDegree + b.natDegree = f.natDegree := by
    rw [hab, Polynomial.natDegree_mul ha_ne hb_ne]
  have exists_small_factor :
      ∃ c : F[X], c ∣ f ∧ 0 < c.natDegree ∧ 2 * c.natDegree ≤ f.natDegree := by
    rcases le_total a.natDegree b.natDegree with hle | hle
    · exact ⟨a, ⟨b, hab⟩, ha_pos, by omega⟩
    · exact ⟨b, ⟨a, mul_comm a b ▸ hab⟩, hb_pos, by omega⟩
  obtain ⟨c, hcf, hc_pos, hc_le⟩ := exists_small_factor
  obtain ⟨p, hp_irr, hpc⟩ := Polynomial.exists_irreducible_of_natDegree_pos hc_pos
  have hp_pos : 1 ≤ p.natDegree := hp_irr.natDegree_pos
  have hp_le_c : p.natDegree ≤ c.natDegree :=
    Polynomial.natDegree_le_of_dvd hpc (Polynomial.ne_zero_of_natDegree_gt hc_pos)
  have hp_dvd_pow : p ∣ X ^ (Fintype.card F ^ p.natDegree) - X := by
    have hnat := hp_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl
    simpa [Nat.card_eq_fintype_card] using hnat
  have hcop_p : IsCoprime f (X ^ (Fintype.card F ^ p.natDegree) - X) :=
    hcop p.natDegree hp_pos (by omega)
  exact hp_irr.not_isUnit (hcop_p.isUnit_of_dvd' (hpc.trans hcf) hp_dvd_pow)

/-- Exact characterization of irreducibility over a finite field via the distinct-degree
factorization coprimality checks up to degree `⌊f.natDegree / 2⌋`. -/
theorem irreducible_iff_coprime_X_pow_card_pow_sub_X {F : Type*} [Field F] [Fintype F]
    {f : F[X]} (hf_deg : 0 < f.natDegree) :
    Irreducible f ↔
      ∀ k : ℕ, 1 ≤ k → 2 * k ≤ f.natDegree →
        IsCoprime f (X ^ (Fintype.card F ^ k) - X) := by
  refine ⟨fun hf_irr k hk1 hk2 ↦ ?_, distinct_degree_factorization_halt_irreducible hf_deg⟩
  rw [hf_irr.coprime_iff_not_dvd]
  intro hdvd
  have hdvd' : f ∣ X ^ (Nat.card F ^ k) - X := by
    simpa [Nat.card_eq_fintype_card] using hdvd
  have hdeg_dvd : f.natDegree ∣ k :=
    hf_irr.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hdvd'
  have hle : f.natDegree ≤ k := Nat.le_of_dvd (by omega) hdeg_dvd
  omega

end DistinctDegreeFactorization

/-! ### Probabilistic polynomial composition testing -/

section PolynomialCompositionTest

/-- Acceptance event of the randomized polynomial composition test for `f = g(h)` on a tuple of
`t` sample points `x : Fin t → F`: checks the degree bound `f.natDegree ≤ g.natDegree * h.natDegree`
and agreement `f(xᵢ) = g(h(xᵢ))` at every sample point `xᵢ`. -/
def compTestAccepts {F : Type*} [CommSemiring F] {t : ℕ}
    (f g h : F[X]) (x : Fin t → F) : Prop :=
  f.natDegree ≤ g.natDegree * h.natDegree ∧
    ∀ i : Fin t, f.eval (x i) = g.eval (h.eval (x i))

/-- Definitional unfolding of `compTestAccepts`. -/
theorem compTestAccepts_def {F : Type*} [CommSemiring F] {t : ℕ}
    (f g h : F[X]) (x : Fin t → F) :
    compTestAccepts f g h x ↔
      f.natDegree ≤ g.natDegree * h.natDegree ∧
        ∀ i : Fin t, f.eval (x i) = g.eval (h.eval (x i)) :=
  Iff.rfl

/-- Decidability of `compTestAccepts` over commutative semirings with decidable equality. -/
instance instDecidableCompTestAccepts {F : Type*} [CommSemiring F] [DecidableEq F] {t : ℕ}
    (f g h : F[X]) (x : Fin t → F) : Decidable (compTestAccepts f g h x) :=
  decidable_of_iff' _ (compTestAccepts_def f g h x)

/-- Perfect completeness of the polynomial composition test: when `f = g.comp h`, the test accepts
on every tuple of evaluation points. -/
@[simp]
theorem compTestAccepts_comp {F : Type*} [CommSemiring F] {t : ℕ}
    (g h : F[X]) (x : Fin t → F) :
    compTestAccepts (g.comp h) g h x :=
  ⟨Polynomial.natDegree_comp_le, fun _ ↦ Polynomial.eval_comp⟩

/-- With zero sample points, `compTestAccepts` reduces to the degree check. -/
@[simp]
theorem compTestAccepts_zero_trials {F : Type*} [CommSemiring F]
    (f g h : F[X]) (x : Fin 0 → F) :
    compTestAccepts f g h x ↔ f.natDegree ≤ g.natDegree * h.natDegree := by
  simp [compTestAccepts]

/-- If `f ≠ g.comp h` and `f.natDegree ≤ g.natDegree * h.natDegree`, then `f` and `g ∘ h` agree on
at most `g.natDegree * h.natDegree` points of `F`. -/
theorem card_eval_comp_eq_le_of_ne {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f g h : F[X]} (hne : f ≠ g.comp h) (hdeg : f.natDegree ≤ g.natDegree * h.natDegree) :
    (Finset.univ.filter fun a : F ↦ f.eval a = g.eval (h.eval a)).card ≤
      g.natDegree * h.natDegree := by
  have hsub_ne : f - g.comp h ≠ 0 := sub_ne_zero.mpr hne
  have hsubset :
      (Finset.univ.filter fun a : F ↦ f.eval a = g.eval (h.eval a)) ⊆
        (f - g.comp h).roots.toFinset := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne]
    change (f - g.comp h).eval a = 0
    rw [Polynomial.eval_sub, Polynomial.eval_comp, sub_eq_zero]
    exact ha.2
  exact (Finset.card_le_card hsubset).trans <|
    (Multiset.toFinset_card_le (f - g.comp h).roots).trans <|
      (Polynomial.card_roots' (f - g.comp h)).trans <|
        (Polynomial.natDegree_sub_le f (g.comp h)).trans <|
          max_le hdeg Polynomial.natDegree_comp_le

/-- **Soundness of the randomized polynomial composition test**: whenever
`2 * (g.natDegree * h.natDegree) ≤ |F|` and `f ≠ g.comp h`, the fraction of `t`-tuples in
`Fin t → F` accepted by `compTestAccepts f g h` is at most `2⁻ᵗ`. -/
theorem probabilistic_composition_test_soundness {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f g h : F[X]} (t : ℕ) (hcard : 2 * (g.natDegree * h.natDegree) ≤ Fintype.card F)
    (hne : f ≠ g.comp h) :
    2 ^ t * (Finset.univ.filter fun x : Fin t → F ↦ compTestAccepts f g h x).card ≤
      Fintype.card (Fin t → F) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  by_cases hd : f.natDegree ≤ g.natDegree * h.natDegree
  · let S : Finset F := Finset.univ.filter fun a : F ↦ f.eval a = g.eval (h.eval a)
    have hfilter :
        (Finset.univ.filter fun x : Fin t → F ↦ compTestAccepts f g h x) =
          Fintype.piFinset fun _ : Fin t ↦ S := by
      ext x
      simp [compTestAccepts, S, hd, Fintype.mem_piFinset]
    have hcard_eq :
        (Finset.univ.filter fun x : Fin t → F ↦ compTestAccepts f g h x).card = S.card ^ t := by
      rw [hfilter, Fintype.card_piFinset]
      simp
    have hS : 2 * S.card ≤ Fintype.card F :=
      (Nat.mul_le_mul_left 2 (card_eval_comp_eq_le_of_ne hne hd)).trans hcard
    rw [hcard_eq, ← mul_pow]
    exact Nat.pow_le_pow_left hS t
  · have hempty :
        (Finset.univ.filter fun x : Fin t → F ↦ compTestAccepts f g h x) = ∅ := by
      ext x
      simp [compTestAccepts, hd]
    simp [hempty]

/-- Prime-field specialization with `10` independent trials over `ZMod p`: when
`2 * g.natDegree * h.natDegree ≤ p`, the test always accepts if `f = g.comp h` and rejects with
probability at least `999 / 1000` if `f ≠ g.comp h`. -/
theorem probabilistic_composition_test_zmod (p : ℕ) [Fact p.Prime] (f g h : (ZMod p)[X])
    (hp : 2 * g.natDegree * h.natDegree ≤ p) :
    (f = g.comp h → ∀ x : Fin 10 → ZMod p, compTestAccepts f g h x) ∧
    (f ≠ g.comp h →
      (999 : ℝ) / 1000 ≤
        ((Finset.univ.filter fun x : Fin 10 → ZMod p ↦ ¬ compTestAccepts f g h x).card : ℝ) /
          (Fintype.card (Fin 10 → ZMod p) : ℝ)) := by
  refine ⟨fun heq x ↦ heq ▸ compTestAccepts_comp g h x, fun hne ↦ ?_⟩
  have hcard : 2 * (g.natDegree * h.natDegree) ≤ Fintype.card (ZMod p) := by
    rw [ZMod.card]
    linarith
  have hsound := probabilistic_composition_test_soundness (F := ZMod p) 10 hcard hne
  have hcompl :
      (Finset.univ.filter fun x : Fin 10 → ZMod p ↦ compTestAccepts f g h x).card +
        (Finset.univ.filter fun x : Fin 10 → ZMod p ↦ ¬ compTestAccepts f g h x).card =
        Fintype.card (Fin 10 → ZMod p) := by
    simpa using Finset.card_filter_add_card_filter_not
      (p := fun x : Fin 10 → ZMod p ↦ compTestAccepts f g h x) (s := Finset.univ)
  have hpow : (2 : ℕ) ^ 10 = 1024 := by norm_num
  rw [hpow] at hsound
  have hnat :
      999 * Fintype.card (Fin 10 → ZMod p) ≤
        1000 * (Finset.univ.filter fun x : Fin 10 → ZMod p ↦ ¬ compTestAccepts f g h x).card := by
    omega
  have hpos : (0 : ℝ) < (Fintype.card (Fin 10 → ZMod p) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin 10 → ZMod p)
  have hreal :
      (999 : ℝ) * (Fintype.card (Fin 10 → ZMod p) : ℝ) ≤
        1000 * ((Finset.univ.filter
          fun x : Fin 10 → ZMod p ↦ ¬ compTestAccepts f g h x).card : ℝ) := by
    exact_mod_cast hnat
  rw [div_le_div_iff₀ (by norm_num) hpos]
  linarith

end PolynomialCompositionTest

/-! ### Uniform random generation of monic irreducible polynomials -/

section UniformMonicIrreducible

/-- Elements of an extension field `E / F` whose minimal polynomial over `F` has exact degree `ℓ`
(i.e. primitive generators of a degree-`ℓ` extension). -/
noncomputable def primitiveExtensionElements (F E : Type*) [Field F] [Field E] [Fintype E]
    [Algebra F E] (ℓ : ℕ) : Finset E :=
  Finset.univ.filter fun α : E ↦ (minpoly F α).natDegree = ℓ

/-- Definitional unfolding of `primitiveExtensionElements`. -/
theorem primitiveExtensionElements_def (F E : Type*) [Field F] [Field E] [Fintype E]
    [Algebra F E] (ℓ : ℕ) :
    primitiveExtensionElements F E ℓ =
      Finset.univ.filter fun α : E ↦ (minpoly F α).natDegree = ℓ := by
  rfl

/-- Membership criterion for `primitiveExtensionElements`. -/
@[simp]
theorem mem_primitiveExtensionElements_iff {F E : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] {ℓ : ℕ} {α : E} :
    α ∈ primitiveExtensionElements F E ℓ ↔ (minpoly F α).natDegree = ℓ := by
  simp [primitiveExtensionElements]

/-- In a finite field extension `E / F`, the degree of the minimal polynomial of every element
`α ∈ E` divides `Module.finrank F E`. -/
theorem minpoly_natDegree_dvd_finrank_of_finite {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] (α : E) :
    (minpoly F α).natDegree ∣ Module.finrank F E := by
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype E := Fintype.ofFinite E
  have hint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hcardE : Fintype.card E = Fintype.card F ^ Module.finrank F E :=
    Module.card_eq_pow_finrank (K := F) (V := E)
  have haeval : aeval α (X ^ (Fintype.card F ^ Module.finrank F E) - X : F[X]) = 0 := by
    simp [← hcardE, FiniteField.pow_card]
  have hdvd : minpoly F α ∣ X ^ (Nat.card F ^ Module.finrank F E) - X := by
    simpa [Nat.card_eq_fintype_card] using minpoly.dvd F α haeval
  exact (minpoly.irreducible hint).natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hdvd

/-- Every monic irreducible polynomial `g ∈ F[X]` of degree `ℓ` has exactly `ℓ` roots in any
degree-`ℓ` finite field extension `E / F`, and these roots form the exact fiber of `minpoly F`
over `g` inside `primitiveExtensionElements F E ℓ`. -/
theorem card_minpoly_fiber_eq_degree {F E : Type*} [Field F] [Finite F] [DecidableEq F]
    [Field E] [Fintype E] [Algebra F E] {ℓ : ℕ}
    (hfin : Module.finrank F E = ℓ) {g : F[X]}
    (hg_monic : g.Monic) (hg_irr : Irreducible g) (hg_deg : g.natDegree = ℓ) :
    ((primitiveExtensionElements F E ℓ).filter fun α : E ↦ minpoly F α = g).card = ℓ := by
  let _ : Fintype F := Fintype.ofFinite F
  have hcardE : Fintype.card E = Fintype.card F ^ ℓ := by
    rw [Module.card_eq_pow_finrank (K := F) (V := E), hfin]
  have hdvdF : g ∣ X ^ (Fintype.card F ^ ℓ) - X := by
    have hnat : g ∣ X ^ (Nat.card F ^ ℓ) - X :=
      hg_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (hg_deg ▸ dvd_rfl)
    simpa [Nat.card_eq_fintype_card] using hnat
  have hdvdE : g.map (algebraMap F E) ∣ (X ^ Fintype.card E - X : E[X]) := by
    have hmap := Polynomial.map_dvd (algebraMap F E) hdvdF
    simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, hcardE] using hmap
  have hq_gt : 1 < Fintype.card E := Fintype.one_lt_card
  have hX_ne : (X ^ Fintype.card E - X : E[X]) ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (by rw [Polynomial.natDegree_X_pow_sub_X hq_gt]; omega)
  have hX_splits : (X ^ Fintype.card E - X : E[X]).Splits := by
    rw [Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      Polynomial.natDegree_X_pow_sub_X hq_gt]
    simp
  have hg_splits : (g.map (algebraMap F E)).Splits := hX_splits.of_dvd hX_ne hdvdE
  have hg_roots_card : (g.map (algebraMap F E)).roots.card = ℓ := by
    rw [Polynomial.splits_iff_card_roots.mp hg_splits,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap F E)), hg_deg]
  have hg_roots_le : (g.map (algebraMap F E)).roots ≤ (Finset.univ : Finset E).val := by
    simpa [FiniteField.roots_X_pow_card_sub_X] using Polynomial.roots.le_of_dvd hX_ne hdvdE
  have hg_nodup : (g.map (algebraMap F E)).roots.Nodup :=
    Multiset.nodup_of_le hg_roots_le (Finset.univ : Finset E).nodup
  have hg_map_ne : g.map (algebraMap F E) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective (algebraMap F E))).mpr hg_irr.ne_zero
  classical
  have hfilter_eq :
      ((primitiveExtensionElements F E ℓ).filter fun α : E ↦ minpoly F α = g) =
        (g.map (algebraMap F E)).roots.toFinset := by
    ext α
    rw [Finset.mem_filter, mem_primitiveExtensionElements_iff, Multiset.mem_toFinset,
      Polynomial.mem_roots hg_map_ne, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    constructor
    · rintro ⟨_, hmin⟩
      rw [← hmin]
      exact minpoly.aeval F α
    · intro haeval
      have hmin : minpoly F α = g :=
        (minpoly.eq_of_irreducible_of_monic hg_irr haeval hg_monic).symm
      exact ⟨hmin ▸ hg_deg, hmin⟩
  rw [hfilter_eq, Multiset.toFinset_card_of_nodup hg_nodup, hg_roots_card]

/-- The primitive elements of `E / F` partition into `ℓ`-element fibers indexed by all monic
irreducible polynomials of degree `ℓ` (`Polynomial.monicIrreduciblesFinset F ℓ`). -/
theorem card_primitiveExtensionElements_eq_mul {F E : Type*} [Field F] [Finite F]
    [Field E] [Fintype E] [Algebra F E] {ℓ : ℕ} (hfin : Module.finrank F E = ℓ) :
    (primitiveExtensionElements F E ℓ).card =
      ℓ * (Polynomial.monicIrreduciblesFinset F ℓ).card := by
  classical
  have hmaps : ∀ α ∈ primitiveExtensionElements F E ℓ,
      minpoly F α ∈ Polynomial.monicIrreduciblesFinset F ℓ := by
    intro α hα
    have hint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
    exact Polynomial.mem_monicIrreduciblesFinset.mpr
      ⟨minpoly.monic hint, minpoly.irreducible hint, mem_primitiveExtensionElements_iff.mp hα⟩
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := primitiveExtensionElements F E ℓ) (t := Polynomial.monicIrreduciblesFinset F ℓ)
    (f := minpoly F) hmaps
  rw [hpart]
  have hconst :
      ∑ g ∈ Polynomial.monicIrreduciblesFinset F ℓ,
        ((primitiveExtensionElements F E ℓ).filter fun α : E ↦ minpoly F α = g).card =
      ∑ _g ∈ Polynomial.monicIrreduciblesFinset F ℓ, ℓ := by
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    obtain ⟨hg_monic, hg_irr, hg_deg⟩ := Polynomial.mem_monicIrreduciblesFinset.mp hg
    exact card_minpoly_fiber_eq_degree hfin hg_monic hg_irr hg_deg
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Exact uniformity of minimal-polynomial sampling**: pushing forward the uniform distribution
on `primitiveExtensionElements F E ℓ` along `minpoly F` yields the exact uniform distribution on
all monic irreducible polynomials of degree `ℓ` over `F`
(`Polynomial.monicIrreduciblesFinset F ℓ`). -/
theorem uniform_random_monic_irreducible_via_extension {F E : Type*} [Field F] [Finite F]
    [DecidableEq F] [Field E] [Fintype E] [Algebra F E] {ℓ : ℕ}
    (hfin : Module.finrank F E = ℓ) {g : F[X]}
    (hg_monic : g.Monic) (hg_irr : Irreducible g) (hg_deg : g.natDegree = ℓ) :
    ((primitiveExtensionElements F E ℓ).filter fun α : E ↦ minpoly F α = g).card *
        (Polynomial.monicIrreduciblesFinset F ℓ).card =
      (primitiveExtensionElements F E ℓ).card := by
  rw [card_minpoly_fiber_eq_degree hfin hg_monic hg_irr hg_deg,
    card_primitiveExtensionElements_eq_mul hfin]

/-- **Acceptance-rate lower bound**: in any degree-`ℓ` finite field extension `E / F` (`1 ≤ ℓ`), at
least half of the elements of `E` have minimal polynomial of full degree `ℓ`. -/
theorem two_mul_card_primitiveExtensionElements_ge_card {F E : Type*} [Field F] [Finite F]
    [Field E] [Fintype E] [Algebra F E] {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hfin : Module.finrank F E = ℓ) :
    Fintype.card E ≤ 2 * (primitiveExtensionElements F E ℓ).card := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hcardE : Fintype.card E = Nat.card F ^ ℓ := by
    rw [Module.card_eq_pow_finrank (K := F) (V := E), hfin, Nat.card_eq_fintype_card]
  rw [hcardE, card_primitiveExtensionElements_eq_mul hfin,
    Polynomial.card_monicIrreduciblesFinset, ← mul_assoc]
  exact Polynomial.natCard_pow_le_two_mul_monicIrreducibleCount F (by omega)

/-- Concrete realization starting from any input monic irreducible polynomial `f ∈ F[X]` of degree
`ℓ ≥ 1`: adjoining a root of `f` produces a degree-`ℓ` finite field extension `E = AdjoinRoot f`
whose primitive elements map uniformly onto all monic irreducible polynomials of degree `ℓ`
(`Polynomial.monicIrreduciblesFinset F ℓ`) with acceptance rate at least `1 / 2`. -/
theorem exists_uniform_monic_irreducible_via_adjoinRoot {F : Type*} [Field F] [Finite F]
    [DecidableEq F] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {f : F[X]} [Fact (Irreducible f)]
    (hf_monic : f.Monic) (hf_deg : f.natDegree = ℓ) :
    ∃ _instFin : Fintype (AdjoinRoot f),
      Fintype.card (AdjoinRoot f) ≤ 2 * (primitiveExtensionElements F (AdjoinRoot f) ℓ).card ∧
      (∀ g : F[X], g.Monic → Irreducible g → g.natDegree = ℓ →
        ((primitiveExtensionElements F (AdjoinRoot f) ℓ).filter
            fun α : AdjoinRoot f ↦ minpoly F α = g).card *
            (Polynomial.monicIrreduciblesFinset F ℓ).card =
          (primitiveExtensionElements F (AdjoinRoot f) ℓ).card) := by
  let pb : PowerBasis F (AdjoinRoot f) := AdjoinRoot.powerBasis hf_monic.ne_zero
  have _ : Module.Finite F (AdjoinRoot f) := Module.Finite.of_basis pb.basis
  have _ : Finite (AdjoinRoot f) := Module.finite_of_finite F
  let instFin : Fintype (AdjoinRoot f) := Fintype.ofFinite (AdjoinRoot f)
  have hfin : Module.finrank F (AdjoinRoot f) = ℓ := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim hf_monic.ne_zero, hf_deg]
  refine ⟨instFin,
    two_mul_card_primitiveExtensionElements_ge_card hℓ hfin,
    fun g hgm hgi hgd ↦ uniform_random_monic_irreducible_via_extension hfin hgm hgi hgd⟩

end UniformMonicIrreducible

/-! ### Minimal polynomial via power projection and evaluation -/

section PowerProjectionMinpoly

/-- The power-projection scalar sequence `k ↦ φ (α ^ k)` associated to a linear functional
`φ : A →ₗ[F] F` and an element `α : A`. -/
def powerProjection {F A : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
    (φ : A →ₗ[F] F) (α : A) (k : ℕ) : F :=
  φ (α ^ k)

/-- Definitional unfolding of `powerProjection`. -/
theorem powerProjection_def {F A : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
    (φ : A →ₗ[F] F) (α : A) (k : ℕ) :
    powerProjection φ α k = φ (α ^ k) := by
  rfl

/-- Evaluating `powerProjection` at index `0` gives `φ 1`. -/
@[simp]
theorem powerProjection_zero {F A : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
    (φ : A →ₗ[F] F) (α : A) :
    powerProjection φ α 0 = φ 1 := by
  simp [powerProjection]

/-- Evaluating `powerProjection` at index `1` gives `φ α`. -/
@[simp]
theorem powerProjection_one {F A : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
    (φ : A →ₗ[F] F) (α : A) :
    powerProjection φ α 1 = φ α := by
  simp [powerProjection]

/-- Pairing of a polynomial `g = ∑ cᵢ Xⁱ` against a scalar sequence `s : ℕ → F`, defined by
`∑ cᵢ · s i`. -/
def evalLinearSequence {F : Type*} [CommSemiring F] (s : ℕ → F) (g : F[X]) : F :=
  g.sum fun i c ↦ c * s i

/-- Definitional unfolding of `evalLinearSequence`. -/
theorem evalLinearSequence_def {F : Type*} [CommSemiring F] (s : ℕ → F) (g : F[X]) :
    evalLinearSequence s g = g.sum fun i c ↦ c * s i := by
  rfl

/-- `evalLinearSequence` vanishes on the zero polynomial. -/
@[simp]
theorem evalLinearSequence_zero {F : Type*} [CommSemiring F] (s : ℕ → F) :
    evalLinearSequence s 0 = 0 := by
  simp [evalLinearSequence]

/-- `evalLinearSequence` on a constant polynomial `C c`. -/
@[simp]
theorem evalLinearSequence_C {F : Type*} [CommSemiring F] (s : ℕ → F) (c : F) :
    evalLinearSequence s (C c) = c * s 0 := by
  simp [evalLinearSequence, Polynomial.sum_C_index]

/-- `evalLinearSequence` on a monomial `monomial n c`. -/
@[simp]
theorem evalLinearSequence_monomial {F : Type*} [CommSemiring F] (s : ℕ → F) (n : ℕ) (c : F) :
    evalLinearSequence s (monomial n c) = c * s n := by
  simp [evalLinearSequence, Polynomial.sum_monomial_index]

/-- `evalLinearSequence` on `X`. -/
@[simp]
theorem evalLinearSequence_X {F : Type*} [CommSemiring F] (s : ℕ → F) :
    evalLinearSequence s X = s 1 := by
  rw [← Polynomial.monomial_one_one_eq_X, evalLinearSequence_monomial, one_mul]

/-- Pairing a polynomial `g` against the power-projection sequence `powerProjection φ α` equals
`φ (aeval α g)`. -/
theorem evalLinearSequence_powerProjection {F A : Type*} [CommSemiring F] [Semiring A]
    [Algebra F A] (φ : A →ₗ[F] F) (α : A) (g : F[X]) :
    evalLinearSequence (powerProjection φ α) g = φ (aeval α g) := by
  rw [evalLinearSequence, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
    Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Algebra.smul_def, map_smul, smul_eq_mul, powerProjection]

/-- In any finite-dimensional commutative `F`-algebra `A`, the minimal polynomial of every element
`α : A` has degree at most `Module.finrank F A`. -/
theorem minpoly_natDegree_le_finrank {F A : Type*} [Field F] [CommRing A]
    [Algebra F A] [Module.Finite F A] (α : A) :
    (minpoly F α).natDegree ≤ Module.finrank F A := by
  let P : F[X] := (Algebra.lmul F A α).charpoly
  have hP_monic : P.Monic := LinearMap.charpoly_monic _
  have hP_eval : aeval α P = 0 := by
    have h1 := LinearMap.aeval_self_charpoly (Algebra.lmul F A α)
    rw [Polynomial.aeval_algHom_apply (Algebra.lmul F A) α] at h1
    simpa [P] using LinearMap.congr_fun h1 1
  have hP_deg : P.natDegree = Module.finrank F A := LinearMap.charpoly_natDegree _
  exact hP_deg ▸ Polynomial.natDegree_le_of_dvd (minpoly.dvd F α hP_eval) hP_monic.ne_zero

/-- **Termination check via polynomial evaluation**: a monic divisor `h` of `minpoly F α` equals
`minpoly F α` if and only if `aeval α h = 0`. -/
theorem eq_minpoly_iff_aeval_eq_zero_of_monic_dvd {F A : Type*} [Field F] [CommRing A]
    [Algebra F A] [Module.Finite F A] {α : A} {h : F[X]}
    (hh_monic : h.Monic) (hh_dvd : h ∣ minpoly F α) :
    aeval α h = 0 ↔ h = minpoly F α := by
  have hint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  refine ⟨fun heval ↦ ?_, fun heq ↦ heq ▸ minpoly.aeval F α⟩
  exact Polynomial.eq_of_monic_of_associated hh_monic (minpoly.monic hint)
    (associated_of_dvd_dvd hh_dvd (minpoly.dvd F α heval))

/-- **Prefix reduction for power-projection recurrence checking**: when
`(minpoly F α).natDegree ≤ d` and `g.natDegree ≤ d`, the polynomial `g` annihilates the shifted
projected sequence `k ↦ φ (aeval α h * α ^ k)` for all `k : ℕ` if and only if the linear recurrence
holds on the finite prefix `k < d` (which accesses only indices `< 2 * d + 1`). -/
theorem powerProjection_annihilator_iff_prefix {F A : Type*} [Field F] [CommRing A] [Nontrivial A]
    [Algebra F A] [Module.Finite F A] {α : A} {d : ℕ} (hd : (minpoly F α).natDegree ≤ d)
    (φ : A →ₗ[F] F) (h g : F[X]) (hg : g.natDegree ≤ d) :
    (∀ k : ℕ, φ (aeval α h * α ^ k * aeval α g) = 0) ↔
      ∀ k < d, ∑ i ∈ Finset.range (d + 1), g.coeff i * φ (aeval α h * α ^ (k + i)) = 0 := by
  have hint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hm_monic : (minpoly F α).Monic := minpoly.monic hint
  have hm_pos : 0 < (minpoly F α).natDegree := minpoly.natDegree_pos hint
  have hm_ne_one : minpoly F α ≠ 1 := by
    intro h1
    rw [h1, Polynomial.natDegree_one] at hm_pos
    exact Nat.lt_irrefl 0 hm_pos
  have hsum_eq (k : ℕ) :
      φ (aeval α h * α ^ k * aeval α g) =
        ∑ i ∈ Finset.range (d + 1), g.coeff i * φ (aeval α h * α ^ (k + i)) := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hg), Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul, pow_add, mul_assoc]
  refine ⟨fun hall k _ ↦ hsum_eq k ▸ hall k, fun hsmall k ↦ ?_⟩
  let r : F[X] := X ^ k %ₘ minpoly F α
  have hr_deg : r.natDegree < d :=
    (Polynomial.natDegree_modByMonic_lt (X ^ k) hm_monic hm_ne_one).trans_le hd
  have hdiv : aeval α r = α ^ k := by
    simp [r, map_pow, aeval_X]
  rw [← hdiv, Polynomial.aeval_eq_sum_range' hr_deg, Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, hsum_eq j,
    hsmall j (Finset.mem_range.mp hj), mul_zero]

/-- Specialization of `powerProjection_annihilator_iff_prefix` at `h = 1`, directly expressing the
recurrence check in terms of `powerProjection φ α (k + i)`. -/
theorem powerProjection_annihilator_one_iff_prefix {F A : Type*} [Field F] [CommRing A]
    [Nontrivial A] [Algebra F A] [Module.Finite F A] {α : A} {d : ℕ}
    (hd : (minpoly F α).natDegree ≤ d) (φ : A →ₗ[F] F) (g : F[X]) (hg : g.natDegree ≤ d) :
    (∀ k : ℕ, φ (α ^ k * aeval α g) = 0) ↔
      ∀ k < d, ∑ i ∈ Finset.range (d + 1), g.coeff i * powerProjection φ α (k + i) = 0 := by
  simpa [powerProjection] using powerProjection_annihilator_iff_prefix hd φ 1 g hg

/-- **Existence of a separating dual functional**: for any element `α` in a nontrivial
finite-dimensional commutative `F`-algebra `A`, there exists a linear functional `φ : A →ₗ[F] F`
whose projected-sequence annihilator ideal `{g : F[X] | ∀ k, φ (α ^ k * aeval α g) = 0}` is
precisely the principal ideal generated by `minpoly F α`. -/
theorem exists_dual_annihilator_eq_minpoly {F A : Type*} [Field F] [CommRing A] [Nontrivial A]
    [Algebra F A] [Module.Finite F A] (α : A) :
    ∃ φ : A →ₗ[F] F, ∀ g : F[X],
      (∀ k : ℕ, φ (α ^ k * aeval α g) = 0) ↔ minpoly F α ∣ g := by
  have hint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  set m : F[X] := minpoly F α
  set d : ℕ := m.natDegree
  have hm_monic : m.Monic := minpoly.monic hint
  have hd_pos : 0 < d := minpoly.natDegree_pos hint
  have hm_ne_one : m ≠ 1 := by
    intro h1
    have : d = 0 := by simp [d, h1]
    omega
  let p : Submodule F A := Submodule.span F (Set.range fun i : Fin (d - 1) ↦ α ^ (i : ℕ))
  have hnotmem : α ^ (d - 1) ∉ p := by
    intro hmem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
    let r : F[X] := X ^ (d - 1) - ∑ i : Fin (d - 1), C (c i) * X ^ (i : ℕ)
    have hcoeff_sum : (∑ i : Fin (d - 1), C (c i) * X ^ (i : ℕ)).coeff (d - 1) = 0 := by
      change (Polynomial.lcoeff F (d - 1)) (∑ i : Fin (d - 1), C (c i) * X ^ (i : ℕ)) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      change (C (c i) * X ^ (i : ℕ)).coeff (d - 1) = 0
      rw [Polynomial.coeff_C_mul_X_pow]
      simp [Nat.ne_of_gt i.isLt]
    have hr_ne : r ≠ 0 := by
      intro h0
      have h1 : r.coeff (d - 1) = 1 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, hcoeff_sum, sub_zero]
      rw [h0, Polynomial.coeff_zero] at h1
      exact zero_ne_one h1
    have hr_deg : r.natDegree ≤ d - 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _) ?_)
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le (c i) (i : ℕ)).trans (Nat.le_of_lt i.isLt)
    have hr_eval : aeval α r = 0 := by
      simp only [r, map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C,
        ← Algebra.smul_def]
      rw [← hc]
      simp
    have hdvd : m ∣ r := minpoly.dvd F α hr_eval
    have hle : d ≤ r.natDegree := Polynomial.natDegree_le_of_dvd hdvd hr_ne
    omega
  obtain ⟨φ, hφ_top, hφ_ker⟩ := Submodule.exists_le_ker_of_notMem hnotmem
  refine ⟨φ, fun g ↦ ⟨fun hall ↦ ?_, fun hdvd k ↦ ?_⟩⟩
  · by_contra hndvd
    let r : F[X] := g %ₘ m
    have hr_ne : r ≠ 0 := fun h0 ↦ hndvd ((Polynomial.modByMonic_eq_zero_iff_dvd hm_monic).mp h0)
    have hr_deg : r.natDegree < d := Polynomial.natDegree_modByMonic_lt g hm_monic hm_ne_one
    have hr_eval : aeval α r = aeval α g := by
      simp [r, m]
    set s : ℕ := r.natDegree
    set k : ℕ := d - 1 - s
    have hks : k + s = d - 1 := by omega
    have hzero := hall k
    rw [← hr_eval, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self s), Finset.mul_sum,
      map_sum] at hzero
    rw [Finset.sum_range_succ] at hzero
    have htail :
        ∑ i ∈ Finset.range s, φ (α ^ k * (r.coeff i • α ^ i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt : i < s := Finset.mem_range.mp hi
      have hki_lt : k + i < d - 1 := by omega
      have hmem_p : α ^ (k + i) ∈ p :=
        Submodule.subset_span ⟨⟨k + i, hki_lt⟩, rfl⟩
      have hφ_zero : φ (α ^ (k + i)) = 0 := LinearMap.mem_ker.mp (hφ_ker hmem_p)
      rw [mul_smul_comm, map_smul, ← pow_add, hφ_zero, smul_zero]
    rw [htail, zero_add, mul_smul_comm, map_smul, ← pow_add, hks, smul_eq_mul] at hzero
    have hlead : r.coeff s ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr_ne
    exact mul_ne_zero hlead hφ_top hzero
  · have hzero : aeval α g = 0 := (minpoly.dvd_iff (x := α)).mp hdvd
    simp [hzero]

/-- Specialization of the power-projection minimal polynomial characterization to the quotient
algebra `AdjoinRoot f` for any monic polynomial `f ∈ F[X]` of positive degree. -/
theorem adjoinRoot_minpoly_powerProjection {F : Type*} [Field F] {f : F[X]}
    (hf_monic : f.Monic) (hf_deg : 0 < f.natDegree) (α : AdjoinRoot f) :
    (minpoly F α).natDegree ≤ f.natDegree ∧
    (∀ h : F[X], h.Monic → h ∣ minpoly F α → (aeval α h = 0 ↔ h = minpoly F α)) ∧
    (∀ (φ : AdjoinRoot f →ₗ[F] F) (h g : F[X]), g.natDegree ≤ f.natDegree →
      ((∀ k : ℕ, φ (aeval α h * α ^ k * aeval α g) = 0) ↔
        ∀ k < f.natDegree,
          ∑ i ∈ Finset.range (f.natDegree + 1),
            g.coeff i * φ (aeval α h * α ^ (k + i)) = 0)) ∧
    (∃ φ : AdjoinRoot f →ₗ[F] F, ∀ g : F[X],
      (∀ k : ℕ, φ (α ^ k * aeval α g) = 0) ↔ minpoly F α ∣ g) := by
  let pb : PowerBasis F (AdjoinRoot f) := AdjoinRoot.powerBasis hf_monic.ne_zero
  have hfin_mod : Module.Finite F (AdjoinRoot f) := Module.Finite.of_basis pb.basis
  have hfin_dim : Module.finrank F (AdjoinRoot f) = f.natDegree := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim hf_monic.ne_zero]
  have hnt : Nontrivial (AdjoinRoot f) :=
    Module.nontrivial_of_finrank_pos (hfin_dim ▸ hf_deg)
  have hd : (minpoly F α).natDegree ≤ f.natDegree :=
    hfin_dim ▸ minpoly_natDegree_le_finrank α
  exact ⟨hd,
    fun h hhm hhd ↦ eq_minpoly_iff_aeval_eq_zero_of_monic_dvd hhm hhd,
    fun φ h g hg ↦ powerProjection_annihilator_iff_prefix hd φ h g hg,
    exists_dual_annihilator_eq_minpoly α⟩

end PowerProjectionMinpoly

/-! ### Concrete witnesses -/

/-- Concrete contrast over `ZMod 2`: `X ^ 2 + X + 1` satisfies the distinct-degree factorization
halt criterion and is irreducible, whereas `X ^ 2 + 1` is not irreducible. -/
private theorem exists_finiteField_poly_witness :
    ∃ (p q : (ZMod 2)[X]),
      p.natDegree = 2 ∧ q.natDegree = 2 ∧ Irreducible p ∧ ¬ Irreducible q := by
  refine ⟨X ^ 2 + X + 1, X ^ 2 + 1, ?_, ?_, ?_, ?_⟩
  · compute_degree!
  · compute_degree!
  · have hp_deg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
    refine distinct_degree_factorization_halt_irreducible (by omega) fun k hk1 hk2 ↦ ?_
    have hk : k = 1 := by omega
    subst hk
    have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    rw [hcard, pow_one]
    refine ⟨1, -1, ?_⟩
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      rw [← map_ofNat (C : ZMod 2 →+* (ZMod 2)[X]) 2]
      have hz : (2 : ZMod 2) = 0 := by decide
      rw [hz, map_zero]
    calc
      1 * (X ^ 2 + X + 1) + -1 * (X ^ 2 - X) = 2 * X + 1 := by ring
      _ = 1 := by rw [h2, zero_mul, zero_add]
  · intro hq
    have hfac : (X ^ 2 + 1 : (ZMod 2)[X]) = (X + 1) * (X + 1) := by
      have h2 : (2 : (ZMod 2)[X]) = 0 := by
        rw [← map_ofNat (C : ZMod 2 →+* (ZMod 2)[X]) 2]
        have hz : (2 : ZMod 2) = 0 := by decide
        rw [hz, map_zero]
      calc
        (X ^ 2 + 1 : (ZMod 2)[X]) = X ^ 2 + 2 * X + 1 := by rw [h2, zero_mul, add_zero]
        _ = (X + 1) * (X + 1) := by ring
    have hnu : ¬ IsUnit (X + 1 : (ZMod 2)[X]) := by
      rw [Polynomial.isUnit_iff_degree_eq_zero]
      intro hdeg
      have hnd : (X + 1 : (ZMod 2)[X]).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hdeg.le
      have hnd1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by compute_degree!
      omega
    exact (hq.isUnit_or_isUnit hfac).elim hnu hnu

end PaperLib.Computability
