module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.FieldTheory.FunctionField.Basic
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ChainPlumbing

/-!
# Plumbed Elliptic Chain Function Field

Given an algebraically closed field `K`, a genus-`1` function field `E / K` with distinct places
`O, p, q` and uniformizers `up, uq`, an integer `e ≥ 1`, and a chain length `g ≥ 1`, this file
constructs the algebraic function field `chainField` over `L := LaurentSeries K` arising from the
`A_{e-1}`-smoothed chain of `g` copies of `E`:

1. `laurentMap`: functoriality `LaurentSeries R →+* LaurentSeries S` of `HahnSeries.map`, plus
   exact constants `isIntegrallyClosedIn_laurentSeries` when `K` is algebraically closed.
2. `chainRing`: the `K⟦π⟧`-subalgebra `⋃ m, chainSectionSpace e g m ⊆ (Fin g → E⟦π⟧)`, proved to
   be an integral domain via component-zero propagation across nodes.
3. `existsUnique_coords_of_basis_lift`: every `K`-basis of `chainSpecialSpace g m` lifts to a free
   `K⟦π⟧`-basis of `chainSectionSpace e g m` of rank `d₀ * m * g + 1 - g`.
4. `chainAlg` and `chainField := FractionRing chainAlg` over `L := LaurentSeries K`, with injective
   component evaluations `chainEval i : chainField →+* LaurentSeries E`, exact constant field
   `IsIntegrallyClosedIn L chainField`, and the function-field property
   `IsFunctionField L chainField`.
-/

@[expose] public section

namespace AlgebraicGeometry

open TauCeti
open scoped IntermediateField

universe u

section LaurentHelpers

/-- Functorial ring homomorphism `LaurentSeries R →+* LaurentSeries S` induced by `f : R →+* S`. -/
def laurentMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    LaurentSeries R →+* LaurentSeries S where
  toFun x := x.map f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := by ext n; simp
  map_add' _ _ := by ext n; simp

@[simp]
theorem laurentMap_coeff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : LaurentSeries R) (n : ℤ) :
    (laurentMap f x).coeff n = f (x.coeff n) :=
  rfl

theorem laurentMap_injective {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) : Function.Injective (laurentMap f) := by
  intro x y hxy
  ext n
  exact hf (congrArg (fun z ↦ z.coeff n) hxy)

/-- Negative-index coefficients of `HahnSeries.ofPowerSeries ℤ R x` vanish. -/
theorem ofPowerSeries_coeff_of_neg {R : Type*} [CommSemiring R] (x : PowerSeries R) {n : ℤ}
    (hn : n < 0) : (HahnSeries.ofPowerSeries ℤ R x).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨m, hm⟩
  change (m : ℤ) = n at hm
  omega

theorem laurentMap_ofPowerSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : PowerSeries R) :
    laurentMap f (HahnSeries.ofPowerSeries ℤ R x) =
      HahnSeries.ofPowerSeries ℤ S (PowerSeries.map f x) := by
  ext n
  cases n with
  | ofNat m =>
    change f ((HahnSeries.ofPowerSeries ℤ R x).coeff (m : ℤ)) =
      (HahnSeries.ofPowerSeries ℤ S (PowerSeries.map f x)).coeff (m : ℤ)
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map]
  | negSucc m =>
    have hlt : Int.negSucc m < 0 := Int.negSucc_lt_zero m
    rw [laurentMap_coeff, ofPowerSeries_coeff_of_neg _ hlt, ofPowerSeries_coeff_of_neg _ hlt,
      map_zero]

theorem laurentMap_single {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℤ) (a : R) :
    laurentMap f (HahnSeries.single n a) = HahnSeries.single n (f a) := by
  ext m
  by_cases hm : m = n
  · subst hm; simp [HahnSeries.coeff_single_same]
  · simp [HahnSeries.coeff_single_of_ne hm]

/-- If `K` is algebraically closed and `E / K` is a field extension, then every element of
`LaurentSeries E` algebraic over `LaurentSeries K` already lies in the image of `laurentMap`. -/
theorem mem_range_laurentMap_of_isIntegral {K E : Type u} [Field K] [IsAlgClosed K]
    [Field E] [Algebra K E] {z : LaurentSeries E}
    (hP : ∃ P : Polynomial (LaurentSeries K), P.Monic ∧
      Polynomial.aeval z (P.map (laurentMap (algebraMap K E))) = 0) :
    ∃ c : LaurentSeries K, laurentMap (algebraMap K E) c = z := by
  suffices hcoeff : ∀ n : ℤ, ∃ a : K, algebraMap K E a = z.coeff n by
    let cFun : ℤ → K := fun n ↦ Classical.choose (hcoeff n)
    have hcFun : ∀ n : ℤ, algebraMap K E (cFun n) = z.coeff n := fun n ↦
      Classical.choose_spec (hcoeff n)
    have hwf : (Function.support cFun).IsPWO := by
      refine z.isPWO_support'.mono fun n hn ↦ ?_
      simp only [Function.mem_support, ne_eq] at hn ⊢
      intro hz0
      have : algebraMap K E (cFun n) = 0 := by rw [hcFun n, hz0]
      exact hn ((algebraMap K E).injective (by rwa [map_zero]))
    refine ⟨⟨cFun, hwf⟩, ?_⟩
    ext n
    exact hcFun n
  have hlead : ∀ (w : LaurentSeries E), w ≠ 0 →
      (∃ P : Polynomial (LaurentSeries K), P ≠ 0 ∧
        Polynomial.eval w (P.map (laurentMap (algebraMap K E))) = 0) →
      ∃ a : K, algebraMap K E a = w.leadingCoeff := by
    intro w hw ⟨P, hP0, hPeval⟩
    let S : Finset ℕ := P.support
    have hS : S.Nonempty := Polynomial.support_nonempty.mpr hP0
    let val : ℕ → ℤ := fun j ↦ (P.coeff j).order + (j : ℤ) * w.order
    obtain ⟨j₀, hj₀S, hj₀min⟩ := S.exists_min_image val hS
    let M : ℤ := val j₀
    let Q : Polynomial K := ∑ j ∈ S.filter (fun j ↦ val j = M),
      Polynomial.C (P.coeff j).leadingCoeff * Polynomial.X ^ j
    have hQne : Q ≠ 0 := by
      intro hQ0
      have hj₀mem : j₀ ∈ S.filter (fun j ↦ val j = M) :=
        Finset.mem_filter.mpr ⟨hj₀S, rfl⟩
      have hcj₀ : Q.coeff j₀ = (P.coeff j₀).leadingCoeff := by
        change (Polynomial.lcoeff K j₀) Q = _
        rw [map_sum]
        rw [Finset.sum_eq_single j₀]
        · simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro b _ hbj
          simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Ne.symm hbj]
        · intro hnot; exact absurd hj₀mem hnot
      rw [hQ0, Polynomial.coeff_zero] at hcj₀
      have hPj₀ : P.coeff j₀ ≠ 0 := Polynomial.mem_support_iff.mp hj₀S
      exact HahnSeries.leadingCoeff_ne_zero.mpr hPj₀ hcj₀.symm
    have hQeval : Polynomial.aeval w.leadingCoeff Q = 0 := by
      have hcoeffM := congrArg (fun f : LaurentSeries E ↦ f.coeff M) hPeval
      rw [Polynomial.eval_eq_sum, HahnSeries.coeff_zero] at hcoeffM
      have hsum : (∑ j ∈ S, laurentMap (algebraMap K E) (P.coeff j) * w ^ j).coeff M = 0 := by
        rw [← hcoeffM]
        congr 1
        symm
        rw [Polynomial.sum_def]
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (Finset.sum_subset ?_ fun j _ hnot ↦ ?_)
        · rw [Polynomial.coeff_map]
        · intro j hj
          simp only [Polynomial.mem_support_iff, Polynomial.coeff_map] at hj
          exact Polynomial.mem_support_iff.mpr fun h0 ↦ hj (by rw [h0, map_zero])
        · simp only [Polynomial.mem_support_iff, Polynomial.coeff_map] at hnot
          push Not at hnot
          simp [hnot]
      rw [HahnSeries.coeff_sum] at hsum
      rw [map_sum]
      rw [← hsum]
      have hterm : ∀ j ∈ S,
          (laurentMap (algebraMap K E) (P.coeff j) * w ^ j).coeff M =
            if val j = M then
              algebraMap K E (P.coeff j).leadingCoeff * w.leadingCoeff ^ j
            else 0 := by
        intro j hj
        have hPj : P.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
        have hmap_ne : laurentMap (algebraMap K E) (P.coeff j) ≠ 0 := fun h0 ↦
          hPj (laurentMap_injective (algebraMap K E).injective (by rwa [map_zero]))
        have hlc : (P.coeff j).coeff (P.coeff j).order ≠ 0 := by
          rw [← HahnSeries.leadingCoeff_eq]
          exact HahnSeries.leadingCoeff_ne_zero.mpr hPj
        have hord_map : (laurentMap (algebraMap K E) (P.coeff j)).order = (P.coeff j).order := by
          apply le_antisymm
          · exact HahnSeries.order_le_of_coeff_ne_zero fun h0 ↦
              hlc ((algebraMap K E).injective (h0.trans (map_zero _).symm))
          · by_contra hlt
            push Not at hlt
            have h0 : (laurentMap (algebraMap K E) (P.coeff j)).coeff
                (laurentMap (algebraMap K E) (P.coeff j)).order = 0 := by
              rw [laurentMap_coeff, HahnSeries.coeff_eq_zero_of_lt_order hlt, map_zero]
            exact HahnSeries.coeff_order_eq_zero.not.mpr hmap_ne h0
        have hlead_map : (laurentMap (algebraMap K E) (P.coeff j)).leadingCoeff =
            algebraMap K E (P.coeff j).leadingCoeff := by
          rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hord_map, laurentMap_coeff]
        have hord_pow : ∀ k : ℕ, (w ^ k).order = (k : ℤ) * w.order := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, HahnSeries.order_mul (pow_ne_zero k hw) hw, ih]
            push_cast; ring
        have hlead_pow : ∀ k : ℕ, (w ^ k).leadingCoeff = w.leadingCoeff ^ k := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, HahnSeries.leadingCoeff_mul, ih, pow_succ]
        have hord_prod : (laurentMap (algebraMap K E) (P.coeff j) * w ^ j).order = val j := by
          rw [HahnSeries.order_mul hmap_ne (pow_ne_zero j hw), hord_map, hord_pow j]
        have hge : M ≤ val j := hj₀min j hj
        by_cases heq : val j = M
        · simp only [heq, ↓reduceIte]
          have h1 : (laurentMap (algebraMap K E) (P.coeff j) * w ^ j).coeff M =
              (laurentMap (algebraMap K E) (P.coeff j) * w ^ j).leadingCoeff := by
            rw [HahnSeries.leadingCoeff_eq, hord_prod, heq]
          rw [h1, HahnSeries.leadingCoeff_mul, hlead_map, hlead_pow j]
        · simp only [heq, ↓reduceIte]
          exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hord_prod]; omega)
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Polynomial.aeval_C, Polynomial.aeval_X]
    have halg : IsAlgebraic K w.leadingCoeff := ⟨Q, hQne, hQeval⟩
    exact (isIntegrallyClosedIn_iff.mp isIntegrallyClosedIn_of_isAlgClosed).2 halg.isIntegral
  -- Now prove `∀ k : ℕ, ∃ a : K, algebraMap K E a = z.coeff (z.order + k)` by strong induction!
  obtain ⟨P, hPmonic, hPeval⟩ := hP
  have hP0 : P ≠ 0 := hPmonic.ne_zero
  have hPeval' : Polynomial.eval z (P.map (laurentMap (algebraMap K E))) = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hPeval
  have hind : ∀ k : ℕ, ∃ a : K, algebraMap K E a = z.coeff (z.order + k) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      -- Subtract the first `k` terms (already in `K`).
      let pref' : LaurentSeries K := ∑ j : Fin k,
        HahnSeries.single (z.order + (j.1 : ℤ)) (Classical.choose (ih j.1 j.2))
      let w : LaurentSeries E := z - laurentMap (algebraMap K E) pref'
      have hw_coeff : ∀ m : ℤ, w.coeff m =
          if m < z.order + (k : ℤ) then 0 else z.coeff m := by
        intro m
        simp only [w, HahnSeries.coeff_sub, pref', map_sum, HahnSeries.coeff_sum]
        by_cases hlt : m < z.order + (k : ℤ)
        · simp only [hlt, ↓reduceIte]
          by_cases hlo : m < z.order
          · rw [HahnSeries.coeff_eq_zero_of_lt_order hlo, zero_sub, neg_eq_zero]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [laurentMap_single, HahnSeries.coeff_single_of_ne (by omega)]
          · push Not at hlo
            let j₀ : Fin k := ⟨(m - z.order).toNat, by omega⟩
            have hj₀m : z.order + (j₀.1 : ℤ) = m := by dsimp [j₀]; omega
            rw [Finset.sum_eq_single j₀]
            · have hc : algebraMap K E (Classical.choose (ih j₀.1 j₀.2)) = z.coeff m :=
                (Classical.choose_spec (ih j₀.1 j₀.2)).trans (congrArg z.coeff hj₀m)
              simp only [laurentMap_single, HahnSeries.coeff_single, hj₀m.symm, ↓reduceIte, hc,
                sub_self]
            · intro j _ hne
              rw [laurentMap_single, HahnSeries.coeff_single_of_ne]
              intro heq; apply hne; ext; omega
            · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
        · simp only [hlt, ↓reduceIte]
          have h0 : ∑ j : Fin k,
              (laurentMap (algebraMap K E)
                (HahnSeries.single (z.order + (j.1 : ℤ)) (Classical.choose (ih j.1 j.2)))).coeff
                m = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [laurentMap_single, HahnSeries.coeff_single_of_ne (by omega)]
          rw [h0, sub_zero]
      by_cases hzk : z.coeff (z.order + (k : ℤ)) = 0
      · exact ⟨0, by rw [map_zero, hzk]⟩
      · have hwne : w ≠ 0 := by
          intro hw0
          have := hw_coeff (z.order + (k : ℤ))
          rw [hw0, HahnSeries.coeff_zero] at this
          simp only [lt_self_iff_false, ↓reduceIte] at this
          exact hzk this.symm
        have hword : w.order = z.order + (k : ℤ) := by
          apply le_antisymm
          · refine HahnSeries.order_le_of_coeff_ne_zero ?_
            rw [hw_coeff]; simp [hzk]
          · by_contra hlt; push Not at hlt
            have h0 : w.coeff w.order = 0 := by rw [hw_coeff]; simp [hlt]
            exact HahnSeries.coeff_order_eq_zero.not.mpr hwne h0
        have hwlead : w.leadingCoeff = z.coeff (z.order + (k : ℤ)) := by
          rw [HahnSeries.leadingCoeff_eq, hword, hw_coeff]; simp
        -- Shifted polynomial `P(T + pref')` annihilates `w`!
        let P' : Polynomial (LaurentSeries K) := P.comp (Polynomial.X + Polynomial.C pref')
        have hP'0 : P' ≠ 0 := by
          intro h0
          have := congrArg (fun Q : Polynomial (LaurentSeries K) ↦
            Q.comp (Polynomial.X - Polynomial.C pref')) h0
          have h1 : P = 0 := by
            simpa only [P', Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
              Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X, Polynomial.zero_comp] using this
          exact hP0 h1
        have hP'eval : Polynomial.eval w (P'.map (laurentMap (algebraMap K E))) = 0 := by
          simp only [P', Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X,
            Polynomial.map_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
            Polynomial.eval_C, w, sub_add_cancel]
          exact hPeval'
        obtain ⟨a, ha⟩ := hlead w hwne ⟨P', hP'0, hP'eval⟩
        exact ⟨a, ha.trans hwlead⟩
  intro n
  by_cases hlt : n < z.order
  · exact ⟨0, by rw [map_zero, HahnSeries.coeff_eq_zero_of_lt_order hlt]⟩
  · push Not at hlt
    have heq : z.order + ((n - z.order).toNat : ℤ) = n := by omega
    have h := hind (n - z.order).toNat
    rwa [heq] at h

end LaurentHelpers

section ChainRingAndAlg

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
variable (hE : IsFunctionField K E)
variable (O : Place K E) {p q : Place K E} {up uq : E}
variable (hup : p.ord up = 1) (huq : q.ord uq = 1)

/-- The formal coordinate ring `⋃ m, chainSectionSpace e g m` of the `A_{e-1}`-smoothed chain
of `g` elliptic curves inside `Fin g → PowerSeries E`, as a `PowerSeries K`-subalgebra. -/
noncomputable def chainRing {e : ℕ} (he : 1 ≤ e) (g : ℕ) :
    Subalgebra (PowerSeries K) (Fin g → PowerSeries E) where
  carrier := { s | ∃ m : ℕ, s ∈ chainSectionSpace hE O hup huq he g m }
  mul_mem' := fun ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ ↦ ⟨m₁ + m₂, mul_mem_chainSectionSpace hE O hup huq he h₁ h₂⟩
  one_mem' := ⟨0, by
    refine ⟨fun i n P hne ↦ ?_, fun i hi ↦ ?_⟩
    · change PowerSeries.coeff n (1 : PowerSeries E) ≠ 0 at hne
      rw [PowerSeries.coeff_one] at hne
      have hn0 : n = 0 := by by_contra h; simp [h] at hne
      subst hn0
      change (P = O → -((ellipticPoleDegree K * 0 : ℕ) : ℤ) ≤
          P.ord (PowerSeries.coeff 0 (1 : PowerSeries E))) ∧
        (P ≠ O → (i.1 = 0 ∨ P ≠ p) → (i.1 + 1 = g ∨ P ≠ q) →
          0 ≤ P.ord (PowerSeries.coeff 0 (1 : PowerSeries E)))
      simp [PowerSeries.coeff_one]
    · refine ⟨1, ?_, ?_⟩
      · change nodeToLeft K he 1 = PowerSeries.map (placeLaurentHom hE q huq).toRingHom 1
        rw [map_one, map_one]
      · change nodeToRight K he 1 = PowerSeries.map (placeLaurentHom hE p hup).toRingHom 1
        rw [map_one, map_one]⟩
  add_mem' := fun ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ ↦
    ⟨max m₁ m₂, Submodule.add_mem _
      (chainSectionSpace_mono hE O hup huq he (le_max_left m₁ m₂) h₁)
      (chainSectionSpace_mono hE O hup huq he (le_max_right m₁ m₂) h₂)⟩
  zero_mem' := ⟨0, Submodule.zero_mem _⟩
  algebraMap_mem' := fun c ↦ ⟨0, by
    have h1 : (1 : Fin g → PowerSeries E) ∈ chainSectionSpace hE O hup huq he g 0 := by
      refine ⟨fun i n P hne ↦ ?_, fun i hi ↦ ?_⟩
      · change PowerSeries.coeff n (1 : PowerSeries E) ≠ 0 at hne
        rw [PowerSeries.coeff_one] at hne
        have hn0 : n = 0 := by by_contra h; simp [h] at hne
        subst hn0
        change (P = O → -((ellipticPoleDegree K * 0 : ℕ) : ℤ) ≤
            P.ord (PowerSeries.coeff 0 (1 : PowerSeries E))) ∧
          (P ≠ O → (i.1 = 0 ∨ P ≠ p) → (i.1 + 1 = g ∨ P ≠ q) →
            0 ≤ P.ord (PowerSeries.coeff 0 (1 : PowerSeries E)))
        simp [PowerSeries.coeff_one]
      · exact ⟨1, by rw [map_one]; exact (map_one _).symm,
          by rw [map_one]; exact (map_one _).symm⟩
    simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ c h1⟩

@[simp]
theorem mem_chainRing_iff {e : ℕ} (he : 1 ≤ e) {g : ℕ} {s : Fin g → PowerSeries E} :
    s ∈ chainRing hE O hup huq he g ↔ ∃ m : ℕ, s ∈ chainSectionSpace hE O hup huq he g m :=
  Iff.rfl

/-- Component-zero propagation across nodes: if `s ∈ chainRing e g` vanishes on a single component
`i₀ : Fin g`, then `s = 0` on all components. -/
theorem chainRing_eq_zero_of_component_eq_zero {e : ℕ} (he : 1 ≤ e) {g : ℕ}
    {s : Fin g → PowerSeries E} (hs : s ∈ chainRing hE O hup huq he g)
    {i₀ : Fin g} (hi₀ : s i₀ = 0) : s = 0 := by
  obtain ⟨m, hm⟩ := hs
  have hstep_right : ∀ (i : ℕ) (hi : i + 1 < g),
      s ⟨i, by omega⟩ = 0 → s ⟨i + 1, hi⟩ = 0 := by
    intro i hi hzi
    obtain ⟨h, hL, hR⟩ := hm.2 i hi
    rw [hzi, map_zero] at hL
    have hh0 : h = 0 := injective_nodeToLeft K he (hL.trans (map_zero _).symm)
    rw [hh0, map_zero] at hR
    ext n
    have hn := congrArg (PowerSeries.coeff n) hR.symm
    rw [PowerSeries.coeff_map, map_zero] at hn
    exact (placeLaurentHom hE p hup).injective (by simpa using hn)
  have hstep_left : ∀ (i : ℕ) (hi : i + 1 < g),
      s ⟨i + 1, hi⟩ = 0 → s ⟨i, by omega⟩ = 0 := by
    intro i hi hzi
    obtain ⟨h, hL, hR⟩ := hm.2 i hi
    rw [hzi, map_zero] at hR
    have hh0 : h = 0 := injective_nodeToRight K he (hR.trans (map_zero _).symm)
    rw [hh0, map_zero] at hL
    ext n
    have hn := congrArg (PowerSeries.coeff n) hL.symm
    rw [PowerSeries.coeff_map, map_zero] at hn
    exact (placeLaurentHom hE q huq).injective (by simpa using hn)
  have hup_all : ∀ k : ℕ, ∀ hk : i₀.1 + k < g, s ⟨i₀.1 + k, hk⟩ = 0 := by
    intro k
    induction k with
    | zero => intro hk; simpa using hi₀
    | succ k ih =>
      intro hk
      exact hstep_right (i₀.1 + k) hk (ih (by omega))
  have hdown_all : ∀ k : ℕ, ∀ hk : k ≤ i₀.1, s ⟨i₀.1 - k, by omega⟩ = 0 := by
    intro k
    induction k with
    | zero => intro _; simpa using hi₀
    | succ k ih =>
      intro hk
      have hidx : (⟨i₀.1 - (k + 1) + 1, by omega⟩ : Fin g) = ⟨i₀.1 - k, by omega⟩ := by
        ext; dsimp; omega
      have hprev := ih (by omega)
      rw [← hidx] at hprev
      exact hstep_left (i₀.1 - (k + 1)) (by omega) hprev
  funext i
  change s i = 0
  by_cases hle : i₀.1 ≤ i.1
  · have h1 := hup_all (i.1 - i₀.1) (by omega)
    have hidx : (⟨i₀.1 + (i.1 - i₀.1), by omega⟩ : Fin g) = i := by ext; dsimp; omega
    rwa [hidx] at h1
  · have h1 := hdown_all (i₀.1 - i.1) (by omega)
    have hidx : (⟨i₀.1 - (i₀.1 - i.1), by omega⟩ : Fin g) = i := by ext; dsimp; omega
    rwa [hidx] at h1

/-- `chainRing e g` is an integral domain whenever `NeZero g`. -/
instance instIsDomainChainRing {e : ℕ} (he : 1 ≤ e) {g : ℕ} [NeZero g] :
    IsDomain (chainRing hE O hup huq he g) := by
  have hg : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have _ : Nontrivial (chainRing hE O hup huq he g) :=
    ⟨⟨0, 1, fun h ↦ by
      have h0 := congrFun (congrArg Subtype.val h) ⟨0, hg⟩
      exact zero_ne_one h0⟩⟩
  have _ : NoZeroDivisors (chainRing hE O hup huq he g) := ⟨fun {a b} hab ↦ by
    have h0 : a.1 ⟨0, hg⟩ * b.1 ⟨0, hg⟩ = 0 := congrFun (congrArg Subtype.val hab) ⟨0, hg⟩
    rcases mul_eq_zero.mp h0 with ha0 | hb0
    · exact Or.inl (Subtype.ext (chainRing_eq_zero_of_component_eq_zero hE O hup huq he a.2 ha0))
    · exact Or.inr (Subtype.ext (chainRing_eq_zero_of_component_eq_zero hE O hup huq he b.2 hb0))⟩
  exact NoZeroDivisors.to_isDomain _

/-- **Free `K⟦π⟧`-basis lifting for `chainSectionSpace e g m`**: if `b : Fin N → chainSpecialSpace
g m` is a `K`-basis and `B : Fin N → (Fin g → PowerSeries E)` lifts `b` into
`chainSectionSpace e g m`, then every `s ∈ chainSectionSpace e g m` is uniquely a `K⟦π⟧`-linear
combination `∑ j, c j • B j`. -/
theorem existsUnique_coords_of_basis_lift {e : ℕ} (he : 1 ≤ e) {g m N : ℕ}
    (b : Module.Basis (Fin N) K (chainSpecialSpace hE O hup huq g m))
    {B : Fin N → Fin g → PowerSeries E}
    (hB_mem : ∀ j : Fin N, B j ∈ chainSectionSpace hE O hup huq he g m)
    (hB_const : ∀ (j : Fin N) (i : Fin g), PowerSeries.constantCoeff (B j i) = (b j).1 i)
    {s : Fin g → PowerSeries E} (hs : s ∈ chainSectionSpace hE O hup huq he g m) :
    ∃! c : Fin N → PowerSeries K, s = ∑ j : Fin N, c j • B j := by
  have hstep : ∀ (t : Fin g → PowerSeries E), t ∈ chainSectionSpace hE O hup huq he g m →
      ∃ (a : Fin N → K) (t' : Fin g → PowerSeries E),
        t' ∈ chainSectionSpace hE O hup huq he g m ∧
        t = (∑ j : Fin N, PowerSeries.C (a j) • B j) + (PowerSeries.X : PowerSeries K) • t' := by
    intro t ht
    let t0 : chainSpecialSpace hE O hup huq g m :=
      ⟨fun i ↦ PowerSeries.constantCoeff (t i),
        constantCoeff_mem_chainSpecialSpace hE O hup huq he ht⟩
    let a : Fin N → K := fun j ↦ b.repr t0 j
    let diff : Fin g → PowerSeries E := t - ∑ j : Fin N, PowerSeries.C (a j) • B j
    have hdiff_mem : diff ∈ chainSectionSpace hE O hup huq he g m :=
      Submodule.sub_mem _ ht (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hB_mem j))
    have hdiff0 : ∀ i : Fin g, PowerSeries.constantCoeff (diff i) = 0 := by
      intro i
      have hrepr : ∑ j : Fin N, a j • (b j).1 i = t0.1 i := by
        have hsum := congrFun (congrArg Subtype.val (b.sum_repr t0)) i
        simpa only [a, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply]
          using hsum
      have hci : PowerSeries.constantCoeff ((∑ j : Fin N, PowerSeries.C (a j) • B j) i) =
          t0.1 i := by
        rw [Finset.sum_apply, map_sum, ← hrepr]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change PowerSeries.constantCoeff
            (PowerSeries.map (algebraMap K E) (PowerSeries.C (a j)) * B j i) =
          a j • (b j).1 i
        rw [PowerSeries.map_C, map_mul, PowerSeries.constantCoeff_C, hB_const j i,
          Algebra.smul_def]
      change PowerSeries.constantCoeff (t i - (∑ j : Fin N, PowerSeries.C (a j) • B j) i) = 0
      rw [map_sub, hci]
      exact sub_self _
    obtain ⟨t', ht', heq⟩ := exists_shift_of_constantCoeff_eq_zero hE O hup huq he hdiff_mem hdiff0
    refine ⟨a, t', ht', ?_⟩
    have : t = (∑ j : Fin N, PowerSeries.C (a j) • B j) + diff := by simp [diff]
    rw [this, heq]
  let iter : ℕ → { t : Fin g → PowerSeries E // t ∈ chainSectionSpace hE O hup huq he g m } :=
    Nat.rec ⟨s, hs⟩ fun _ cur ↦
      let h := hstep cur.1 cur.2
      let h2 := Classical.choose_spec h
      ⟨Classical.choose h2, (Classical.choose_spec h2).1⟩
  let aSeq : ℕ → Fin N → K := fun k ↦ Classical.choose (hstep (iter k).1 (iter k).2)
  have hiter_eq : ∀ k : ℕ, (iter k).1 =
      (∑ j : Fin N, PowerSeries.C (aSeq k j) • B j) +
      (PowerSeries.X : PowerSeries K) • (iter (k + 1)).1 := fun k ↦
    (Classical.choose_spec (Classical.choose_spec (hstep (iter k).1 (iter k).2))).2
  let c : Fin N → PowerSeries K := fun j ↦ PowerSeries.mk fun k ↦ aSeq k j
  have hceval : s = ∑ j : Fin N, c j • B j := by
    have htelesc : ∀ (M : ℕ) (i : Fin g),
        (iter 0).1 i =
          (∑ j : Fin N,
            (∑ k ∈ Finset.range M, PowerSeries.C (aSeq k j) * PowerSeries.X ^ k) • B j) i +
          (PowerSeries.X : PowerSeries E) ^ M * (iter M).1 i := by
      intro M i
      induction M with
      | zero => simp
      | succ M ih =>
        rw [ih]
        have hM := congrFun (hiter_eq M) i
        change (iter M).1 i =
          (∑ j : Fin N, PowerSeries.C (aSeq M j) • B j) i +
            PowerSeries.map (algebraMap K E) PowerSeries.X * (iter (M + 1)).1 i at hM
        rw [PowerSeries.map_X] at hM
        rw [hM, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
        have hdist : ∀ j : Fin N,
            ((∑ k ∈ Finset.range (M + 1),
                PowerSeries.C (aSeq k j) * PowerSeries.X ^ k) • B j) i =
              ((∑ k ∈ Finset.range M,
                PowerSeries.C (aSeq k j) * PowerSeries.X ^ k) • B j) i +
              (PowerSeries.X : PowerSeries E) ^ M * (PowerSeries.C (aSeq M j) • B j) i := by
          intro j
          rw [Finset.sum_range_succ, add_smul, Pi.add_apply]
          congr 1
          change PowerSeries.map (algebraMap K E)
              (PowerSeries.C (aSeq M j) * PowerSeries.X ^ M) * B j i =
            PowerSeries.X ^ M * (PowerSeries.map (algebraMap K E) (PowerSeries.C (aSeq M j)) *
              B j i)
          rw [map_mul, map_pow, PowerSeries.map_X]
          ring
        rw [Finset.sum_congr rfl fun j _ ↦ hdist j, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
    ext i n
    have htel := congrArg (PowerSeries.coeff n) (htelesc (n + 1) i)
    have hrem_aux : ∀ f : PowerSeries E,
        PowerSeries.coeff n ((PowerSeries.X : PowerSeries E) ^ (n + 1) * f) = 0 := fun f ↦ by
      rw [PowerSeries.coeff_X_pow_mul']
      simp
    have hrem := hrem_aux ((iter (n + 1)).1 i)
    change PowerSeries.coeff n ((iter 0).1 i) = PowerSeries.coeff n ((∑ j, c j • B j) i)
    rw [htel, map_add, hrem, add_zero, Finset.sum_apply, Finset.sum_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change PowerSeries.coeff n
        (PowerSeries.map (algebraMap K E)
          (∑ k ∈ Finset.range (n + 1), PowerSeries.C (aSeq k j) * PowerSeries.X ^ k) * B j i) =
      PowerSeries.coeff n (PowerSeries.map (algebraMap K E) (c j) * B j i)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun jj hjj ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjj
    congr 1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
    congr 1
    rw [map_sum]
    simp only [c, PowerSeries.coeff_mk]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        PowerSeries.coeff jj.1 (PowerSeries.C (aSeq k j) * PowerSeries.X ^ k) =
          if k = jj.1 then aSeq k j else 0 := fun k _ ↦ by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      by_cases h1 : jj.1 = k
      · subst h1; simp
      · have h2 : k ≠ jj.1 := Ne.symm h1; simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hmem : jj.1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    simp [hmem]
  refine ⟨c, hceval, fun c' hc' ↦ ?_⟩
  let d : Fin N → PowerSeries K := fun j ↦ c' j - c j
  have hd_sum : ∑ j : Fin N, d j • B j = 0 := by
    simp only [d, sub_smul, Finset.sum_sub_distrib, ← hc', ← hceval, sub_self]
  have hd_coeff : ∀ (n : ℕ) (j : Fin N), PowerSeries.coeff n (d j) = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have hlin : ∑ j : Fin N, PowerSeries.coeff n (d j) • b j = 0 := by
        apply Subtype.ext; ext i
        have hi0 := congrArg (PowerSeries.coeff n) (congrFun hd_sum i)
        rw [Finset.sum_apply, Pi.zero_apply, map_sum, map_zero] at hi0
        have hterm : ∀ j : Fin N,
            PowerSeries.coeff n ((d j • B j) i) =
              PowerSeries.coeff n (d j) • (b j).1 i := by
          intro j
          change PowerSeries.coeff n (PowerSeries.map (algebraMap K E) (d j) * B j i) = _
          rw [PowerSeries.coeff_mul]
          rw [Finset.sum_eq_single (n, 0)]
          · rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, hB_const j i,
              Algebra.smul_def]
          · intro jj hjj hne
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjj
            have hlt : jj.1 < n := by
              by_contra hge
              have h1 : jj.1 = n := by omega
              have h2 : jj.2 = 0 := by omega
              exact hne (Prod.ext h1 h2)
            rw [PowerSeries.coeff_map, ih jj.1 hlt j, map_zero, zero_mul]
          · intro hnot
            exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero n)) hnot
        have hsum_eq : ∑ j : Fin N, PowerSeries.coeff n (d j) • (b j).1 i = 0 := by
          rw [← Finset.sum_congr rfl fun j _ ↦ hterm j]
          exact hi0
        simpa using hsum_eq
      have hcoeff0 := Fintype.linearIndependent_iff.mp b.linearIndependent
        (fun j ↦ PowerSeries.coeff n (d j)) hlin
      exact hcoeff0
  funext j
  have hdj : d j = 0 := by ext n; exact hd_coeff n j
  exact sub_eq_zero.mp hdj

/-- Componentwise inclusion `Fin g → PowerSeries E → Fin g → LaurentSeries E`. -/
noncomputable def ofPowerSeriesPi (g : ℕ) :
    (Fin g → PowerSeries E) →+* (Fin g → LaurentSeries E) :=
  RingHom.pi fun i ↦ (HahnSeries.ofPowerSeries ℤ E).comp (Pi.evalRingHom _ i)

@[simp]
theorem ofPowerSeriesPi_apply (g : ℕ) (s : Fin g → PowerSeries E) (i : Fin g) :
    ofPowerSeriesPi (E := E) g s i = HahnSeries.ofPowerSeries ℤ E (s i) :=
  rfl

theorem ofPowerSeriesPi_injective (g : ℕ) :
    Function.Injective (ofPowerSeriesPi (E := E) g) := by
  intro a b hab
  ext i n
  have h1 := congrArg (fun f : LaurentSeries E ↦ f.coeff (n : ℤ)) (congrFun hab i)
  simpa [ofPowerSeriesPi_apply, HahnSeries.ofPowerSeries_apply_coeff] using h1

/-- The generic-fiber coordinate ring `chainAlg e g ⊂ Fin g → LaurentSeries E`, consisting of
elements `π^{-k} · ofPowerSeriesPi s` with `s ∈ chainRing e g` and `k : ℕ`. -/
noncomputable def chainAlg {e : ℕ} (he : 1 ≤ e) (g : ℕ) : Subring (Fin g → LaurentSeries E) where
  carrier :=
    { f | ∃ (k : ℕ) (s : Fin g → PowerSeries E),
        s ∈ chainRing hE O hup huq he g ∧
        ∀ i : Fin g, f i = HahnSeries.single (-(k : ℤ)) (1 : E) *
          HahnSeries.ofPowerSeries ℤ E (s i) }
  mul_mem' := by
    rintro _ _ ⟨k₁, s₁, hs₁, hf₁⟩ ⟨k₂, s₂, hs₂, hf₂⟩
    refine ⟨k₁ + k₂, s₁ * s₂, Subalgebra.mul_mem _ hs₁ hs₂, fun i ↦ ?_⟩
    simp only [Pi.mul_apply, hf₁ i, hf₂ i, map_mul]
    have hsingle : HahnSeries.single (-((k₁ + k₂ : ℕ) : ℤ)) (1 : E) =
        HahnSeries.single (-(k₁ : ℤ)) (1 : E) * HahnSeries.single (-(k₂ : ℤ)) (1 : E) := by
      rw [HahnSeries.single_mul_single, one_mul, Nat.cast_add, neg_add]
    rw [hsingle]; ring
  one_mem' := ⟨0, 1, Subalgebra.one_mem _, fun i ↦ by
    simp only [Nat.cast_zero, neg_zero, Pi.one_apply, map_one, mul_one]
    rfl⟩
  add_mem' := by
    rintro _ _ ⟨k₁, s₁, hs₁, hf₁⟩ ⟨k₂, s₂, hs₂, hf₂⟩
    let k := max k₁ k₂
    let s := (PowerSeries.X : PowerSeries K) ^ (k - k₁) • s₁ +
      (PowerSeries.X : PowerSeries K) ^ (k - k₂) • s₂
    have hs : s ∈ chainRing hE O hup huq he g :=
      Subalgebra.add_mem _ (Subalgebra.smul_mem _ hs₁ _) (Subalgebra.smul_mem _ hs₂ _)
    refine ⟨k, s, hs, fun i ↦ ?_⟩
    simp only [Pi.add_apply, hf₁ i, hf₂ i, s, map_add, mul_add]
    have hshift : ∀ (r : ℕ) (t : PowerSeries E),
        HahnSeries.ofPowerSeries ℤ E
            (PowerSeries.map (algebraMap K E) ((PowerSeries.X : PowerSeries K) ^ r) * t) =
          HahnSeries.single (r : ℤ) (1 : E) * HahnSeries.ofPowerSeries ℤ E t := by
      intro r t
      rw [map_pow, PowerSeries.map_X, map_mul, map_pow]
      congr 1
      have hX : HahnSeries.ofPowerSeries ℤ E (PowerSeries.X : PowerSeries E) =
          HahnSeries.single (1 : ℤ) (1 : E) := by
        ext m
        cases m with
        | negSucc j =>
          rw [ofPowerSeries_coeff_of_neg _ (Int.negSucc_lt_zero j),
            HahnSeries.coeff_single_of_ne (by omega)]
        | ofNat j =>
          change (HahnSeries.ofPowerSeries ℤ E PowerSeries.X).coeff (j : ℤ) =
            (HahnSeries.single (1 : ℤ) (1 : E)).coeff (j : ℤ)
          rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_X]
          by_cases hj : j = 1
          · subst hj; simp [HahnSeries.coeff_single_same]
          · simp [hj, HahnSeries.coeff_single_of_ne (by omega : (j : ℤ) ≠ 1)]
      rw [hX]
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul]
        push_cast; ring
    have h1 : HahnSeries.single (-(k : ℤ)) (1 : E) *
        HahnSeries.ofPowerSeries ℤ E (((PowerSeries.X : PowerSeries K) ^ (k - k₁) • s₁) i) =
        HahnSeries.single (-(k₁ : ℤ)) (1 : E) * HahnSeries.ofPowerSeries ℤ E (s₁ i) := by
      change HahnSeries.single (-(k : ℤ)) (1 : E) *
          HahnSeries.ofPowerSeries ℤ E
            (PowerSeries.map (algebraMap K E) ((PowerSeries.X : PowerSeries K) ^ (k - k₁)) *
              s₁ i) = _
      rw [hshift, ← mul_assoc, HahnSeries.single_mul_single, one_mul]
      have : -(k : ℤ) + ((k - k₁ : ℕ) : ℤ) = -(k₁ : ℤ) := by
        have : k₁ ≤ k := le_max_left k₁ k₂; omega
      rw [this]
    have h2 : HahnSeries.single (-(k : ℤ)) (1 : E) *
        HahnSeries.ofPowerSeries ℤ E (((PowerSeries.X : PowerSeries K) ^ (k - k₂) • s₂) i) =
        HahnSeries.single (-(k₂ : ℤ)) (1 : E) * HahnSeries.ofPowerSeries ℤ E (s₂ i) := by
      change HahnSeries.single (-(k : ℤ)) (1 : E) *
          HahnSeries.ofPowerSeries ℤ E
            (PowerSeries.map (algebraMap K E) ((PowerSeries.X : PowerSeries K) ^ (k - k₂)) *
              s₂ i) = _
      rw [hshift, ← mul_assoc, HahnSeries.single_mul_single, one_mul]
      have : -(k : ℤ) + ((k - k₂ : ℕ) : ℤ) = -(k₂ : ℤ) := by
        have : k₂ ≤ k := le_max_right k₁ k₂; omega
      rw [this]
    rw [h1, h2]
  zero_mem' := ⟨0, 0, Subalgebra.zero_mem _, fun _ ↦ by simp⟩
  neg_mem' := by
    rintro _ ⟨k, s, hs, hf⟩
    refine ⟨k, -s, Subalgebra.neg_mem _ hs, fun i ↦ ?_⟩
    simp [hf i]

@[simp]
theorem mem_chainAlg_iff {e : ℕ} (he : 1 ≤ e) {g : ℕ} {f : Fin g → LaurentSeries E} :
    f ∈ chainAlg hE O hup huq he g ↔
      ∃ (k : ℕ) (s : Fin g → PowerSeries E),
        s ∈ chainRing hE O hup huq he g ∧
        ∀ i : Fin g, f i = HahnSeries.single (-(k : ℤ)) (1 : E) *
          HahnSeries.ofPowerSeries ℤ E (s i) :=
  Iff.rfl

/-- `chainAlg e g` is a `LaurentSeries K`-algebra via `laurentMap (algebraMap K E)` diagonally. -/
noncomputable def chainAlgScalarHom {e : ℕ} (he : 1 ≤ e) (g : ℕ) :
    LaurentSeries K →+* chainAlg hE O hup huq he g where
  toFun c := ⟨fun _ ↦ laurentMap (algebraMap K E) c, by
    by_cases hc : c = 0
    · subst hc
      have h0 : (fun _ : Fin g ↦ laurentMap (algebraMap K E) 0) = 0 := by ext i; simp
      rw [h0]
      exact (chainAlg hE O hup huq he g).zero_mem
    let k : ℕ := (-c.order).toNat
    let cPS : PowerSeries K := PowerSeries.mk fun n ↦ c.coeff ((n : ℤ) - (k : ℤ))
    refine ⟨k, algebraMap (PowerSeries K) (Fin g → PowerSeries E) cPS,
      Subalgebra.algebraMap_mem _ cPS, fun i ↦ ?_⟩
    change laurentMap (algebraMap K E) c =
      HahnSeries.single (-(k : ℤ)) (1 : E) *
        HahnSeries.ofPowerSeries ℤ E (PowerSeries.map (algebraMap K E) cPS)
    ext n
    rw [laurentMap_coeff, HahnSeries.coeff_single_mul, one_mul]
    have hshift : n - -(k : ℤ) = n + (k : ℤ) := by ring
    by_cases hnn : 0 ≤ n + (k : ℤ)
    · have hcast : ((n + (k : ℤ)).toNat : ℤ) = n + (k : ℤ) := Int.toNat_of_nonneg hnn
      have hidx : n - -(k : ℤ) = ((n + (k : ℤ)).toNat : ℤ) := by rw [hshift, hcast]
      rw [hidx, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map]
      simp only [cPS, PowerSeries.coeff_mk, hcast, add_sub_cancel_right]
    · have hlt : n - -(k : ℤ) < 0 := by omega
      rw [ofPowerSeries_coeff_of_neg _ hlt]
      have hlt_ord : n < c.order := by omega
      rw [HahnSeries.coeff_eq_zero_of_lt_order hlt_ord, map_zero]⟩
  map_one' := by apply Subtype.ext; ext i; simp
  map_mul' a b := by apply Subtype.ext; ext i; simp
  map_zero' := by apply Subtype.ext; ext i; simp
  map_add' a b := by apply Subtype.ext; ext i; simp

/-- `Algebra (LaurentSeries K) (chainAlg e g)` instance induced by `chainAlgScalarHom`. -/
noncomputable instance instAlgebraChainAlg {e : ℕ} (he : 1 ≤ e) (g : ℕ) :
    Algebra (LaurentSeries K) (chainAlg hE O hup huq he g) :=
  (chainAlgScalarHom hE O hup huq he g).toAlgebra

/-- Component-zero propagation for `chainAlg e g`. -/
theorem chainAlg_eq_zero_of_component_eq_zero {e : ℕ} (he : 1 ≤ e) {g : ℕ}
    {f : Fin g → LaurentSeries E} (hf : f ∈ chainAlg hE O hup huq he g)
    {i₀ : Fin g} (hi₀ : f i₀ = 0) : f = 0 := by
  obtain ⟨k, s, hs, hfeq⟩ := hf
  have hsi₀ : s i₀ = 0 := by
    have hmul : HahnSeries.single (-(k : ℤ)) (1 : E) * HahnSeries.ofPowerSeries ℤ E (s i₀) = 0 :=
      (hfeq i₀).symm.trans hi₀
    have hne : HahnSeries.single (-(k : ℤ)) (1 : E) ≠ 0 := by
      intro h0
      have := congrArg (fun x : LaurentSeries E ↦ x.coeff (-(k : ℤ))) h0
      simp [HahnSeries.coeff_single_same] at this
    have hof0 : HahnSeries.ofPowerSeries ℤ E (s i₀) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hne
    ext n
    have := congrArg (fun x : LaurentSeries E ↦ x.coeff (n : ℤ)) hof0
    simpa [HahnSeries.ofPowerSeries_apply_coeff] using this
  have hs0 : s = 0 := chainRing_eq_zero_of_component_eq_zero hE O hup huq he hs hsi₀
  ext i
  rw [hfeq i, hs0, Pi.zero_apply, map_zero, mul_zero]; rfl

/-- `chainAlg e g` is an integral domain whenever `NeZero g`. -/
instance instIsDomainChainAlg {e : ℕ} (he : 1 ≤ e) {g : ℕ} [NeZero g] :
    IsDomain (chainAlg hE O hup huq he g) := by
  have hg : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have _ : Nontrivial (chainAlg hE O hup huq he g) :=
    ⟨⟨0, 1, fun h ↦ by
      have h0 := congrFun (congrArg Subtype.val h) ⟨0, hg⟩
      exact zero_ne_one h0⟩⟩
  have _ : NoZeroDivisors (chainAlg hE O hup huq he g) := ⟨fun {a b} hab ↦ by
    have h0 : a.1 ⟨0, hg⟩ * b.1 ⟨0, hg⟩ = 0 := congrFun (congrArg Subtype.val hab) ⟨0, hg⟩
    rcases mul_eq_zero.mp h0 with ha0 | hb0
    · exact Or.inl (Subtype.ext (chainAlg_eq_zero_of_component_eq_zero hE O hup huq he a.2 ha0))
    · exact Or.inr (Subtype.ext (chainAlg_eq_zero_of_component_eq_zero hE O hup huq he b.2 hb0))⟩
  exact NoZeroDivisors.to_isDomain _

/-- Canonical inclusion `chainRing e g →+* chainAlg e g` sending `s ↦ ofPowerSeriesPi s`. -/
noncomputable def chainRingToAlg {e : ℕ} (he : 1 ≤ e) (g : ℕ) :
    chainRing hE O hup huq he g →+* chainAlg hE O hup huq he g where
  toFun s := ⟨ofPowerSeriesPi g s.1, ⟨0, s.1, s.2, fun i ↦ by
    simp only [ofPowerSeriesPi_apply, Nat.cast_zero, neg_zero]
    change HahnSeries.ofPowerSeries ℤ E (s.1 i) = 1 * HahnSeries.ofPowerSeries ℤ E (s.1 i)
    rw [one_mul]⟩⟩
  map_one' := by apply Subtype.ext; ext i; simp
  map_mul' a b := by apply Subtype.ext; ext i; simp
  map_zero' := by apply Subtype.ext; ext i; simp
  map_add' a b := by apply Subtype.ext; ext i; simp

@[simp]
theorem chainRingToAlg_val_apply {e : ℕ} (he : 1 ≤ e) (g : ℕ)
    (s : chainRing hE O hup huq he g) (i : Fin g) :
    (chainRingToAlg hE O hup huq he g s).1 i = HahnSeries.ofPowerSeries ℤ E (s.1 i) :=
  rfl

/-- The function field `chainField e g := FractionRing (chainAlg e g)` of the `A_{e-1}`-smoothed
chain of `g` elliptic curves over `LaurentSeries K`. -/
def chainField {e : ℕ} (he : 1 ≤ e) (g : ℕ) : Type u :=
  FractionRing (chainAlg hE O hup huq he g)

noncomputable instance instFieldChainField {e : ℕ} (he : 1 ≤ e) (g : ℕ) [NeZero g] :
    Field (chainField hE O hup huq he g) :=
  inferInstanceAs (Field (FractionRing (chainAlg hE O hup huq he g)))

noncomputable instance instAlgebraChainAlgChainField {e : ℕ} (he : 1 ≤ e) (g : ℕ) [NeZero g] :
    Algebra (chainAlg hE O hup huq he g) (chainField hE O hup huq he g) :=
  inferInstanceAs (Algebra (chainAlg hE O hup huq he g) (FractionRing (chainAlg hE O hup huq he g)))

noncomputable instance instIsFractionRingChainField {e : ℕ} (he : 1 ≤ e) (g : ℕ) [NeZero g] :
    IsFractionRing (chainAlg hE O hup huq he g) (chainField hE O hup huq he g) :=
  inferInstanceAs
    (IsFractionRing (chainAlg hE O hup huq he g) (FractionRing (chainAlg hE O hup huq he g)))

noncomputable instance instAlgebraLaurentChainField {e : ℕ} (he : 1 ≤ e) (g : ℕ) [NeZero g] :
    Algebra (LaurentSeries K) (chainField hE O hup huq he g) :=
  inferInstanceAs (Algebra (LaurentSeries K) (FractionRing (chainAlg hE O hup huq he g)))

instance instIsScalarTowerChainField {e : ℕ} (he : 1 ≤ e) (g : ℕ) [NeZero g] :
    IsScalarTower (LaurentSeries K) (chainAlg hE O hup huq he g) (chainField hE O hup huq he g) :=
  inferInstanceAs
    (IsScalarTower (LaurentSeries K) (chainAlg hE O hup huq he g)
      (FractionRing (chainAlg hE O hup huq he g)))

/-- Component evaluation `chainEval i : chainField e g →+* LaurentSeries E` on component `i`. -/
noncomputable def chainEval {e : ℕ} (he : 1 ≤ e) {g : ℕ} [NeZero g] (i : Fin g) :
    chainField hE O hup huq he g →+* LaurentSeries E :=
  IsFractionRing.lift (g := (Pi.evalRingHom _ i).comp (chainAlg hE O hup huq he g).subtype)
    fun a b hab ↦ by
      have hsub : (a - b).1 i = 0 := by
        change a.1 i - b.1 i = 0
        exact sub_eq_zero.mpr hab
      exact sub_eq_zero.mp
        (Subtype.ext (chainAlg_eq_zero_of_component_eq_zero hE O hup huq he (a - b).2 hsub))

@[simp]
theorem chainEval_algebraMap {e : ℕ} (he : 1 ≤ e) {g : ℕ} [NeZero g] (i : Fin g)
    (a : chainAlg hE O hup huq he g) :
    chainEval hE O hup huq he i (algebraMap (chainAlg hE O hup huq he g) _ a) = a.1 i :=
  IsFractionRing.lift_algebraMap _ a

theorem chainEval_scalar {e : ℕ} (he : 1 ≤ e) {g : ℕ} [NeZero g] (i : Fin g)
    (c : LaurentSeries K) :
    chainEval hE O hup huq he i (algebraMap (LaurentSeries K) _ c) =
      laurentMap (algebraMap K E) c := by
  rw [IsScalarTower.algebraMap_apply (LaurentSeries K) (chainAlg hE O hup huq he g)
    (chainField hE O hup huq he g), chainEval_algebraMap]
  change (chainAlgScalarHom hE O hup huq he g c).1 i = _
  rfl

theorem chainEval_injective {e : ℕ} (he : 1 ≤ e) {g : ℕ} [NeZero g] (i : Fin g) :
    Function.Injective (chainEval hE O hup huq he i) :=
  RingHom.injective _

/-- Exact constant field: `LaurentSeries K` is integrally closed in `chainField e g`. -/
theorem isIntegrallyClosedIn_chainField {e : ℕ} (he : 1 ≤ e) {g : ℕ} [NeZero g] :
    IsIntegrallyClosedIn (LaurentSeries K) (chainField hE O hup huq he g) := by
  have hg : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  rw [isIntegrallyClosedIn_iff]
  refine ⟨RingHom.injective _, fun {x} hx ↦ ?_⟩
  obtain ⟨P, hPmonic, hPeval⟩ := hx
  let i0 : Fin g := ⟨0, hg⟩
  have hP0 : Polynomial.aeval (chainEval hE O hup huq he i0 x)
      (P.map (laurentMap (algebraMap K E))) = 0 := by
    have hmap := congrArg (chainEval hE O hup huq he i0) hPeval
    rw [map_zero, Polynomial.eval₂_eq_sum_range, map_sum] at hmap
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    have hdeg : (P.map (laurentMap (algebraMap K E))).natDegree = P.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (laurentMap_injective (algebraMap K E).injective) P
    rw [hdeg, ← hmap]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [map_mul, map_pow, chainEval_scalar, Polynomial.coeff_map]
  obtain ⟨c, hc⟩ := mem_range_laurentMap_of_isIntegral ⟨P, hPmonic, hP0⟩
  refine ⟨c, chainEval_injective hE O hup huq he i0 ?_⟩
  rw [chainEval_scalar, hc]

/-- The `LaurentSeries K`-subspace of `chainField e g` spanned by `chainSectionSpace e g m`. -/
noncomputable def chainSectionSubspace {e : ℕ} (he : 1 ≤ e) {g : ℕ} [NeZero g] (m : ℕ) :
    Submodule (LaurentSeries K) (chainField hE O hup huq he g) :=
  Submodule.span (LaurentSeries K)
    { z | ∃ s : Fin g → PowerSeries E,
        ∃ hs : s ∈ chainSectionSpace hE O hup huq he g m,
        z = algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
          (chainRingToAlg hE O hup huq he g ⟨s, ⟨m, hs⟩⟩) }

/-- Dimension of `chainSectionSubspace e g m` over `LaurentSeries K`:
`finrank L (chainSectionSubspace e g m) = d₀ * m * g + 1 - g` for all `g ≥ 1, m ≥ 1`. -/
theorem finrank_chainSectionSubspace (hgE : genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {e : ℕ} (he : 1 ≤ e) {g m : ℕ} [NeZero g] (hm : 1 ≤ m) :
    Module.finrank (LaurentSeries K) (chainSectionSubspace hE O hup huq he (g := g) m) =
      ellipticPoleDegree K * m * g + 1 - g := by
  classical
  have hg : 1 ≤ g := Nat.pos_of_ne_zero (NeZero.ne g)
  have hfin_spec : FiniteDimensional K (chainSpecialSpace hE O hup huq g m) := by
    let D : Divisor K E :=
      ((ellipticPoleDegree K * m : ℕ) : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint O
    have : FiniteDimensional K (riemannRochSpace D) := finiteDimensional_riemannRochSpace hE D
    let ι : chainSpecialSpace hE O hup huq g m →ₗ[K] (Fin g → riemannRochSpace D) :=
      { toFun := fun s i ↦ ⟨s.1 i, s.2.1 i⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective ι := fun a b hab ↦
      Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun hab i))
    exact Module.Finite.of_injective ι hinj
  let N : ℕ := Module.finrank K (chainSpecialSpace hE O hup huq g m)
  have hN : N = ellipticPoleDegree K * m * g + 1 - g :=
    finrank_chainSpecialSpace hE O hup huq hgE hOp hOq hpq hg hm
  let b : Module.Basis (Fin N) K (chainSpecialSpace hE O hup huq g m) :=
    Module.finBasis K (chainSpecialSpace hE O hup huq g m)
  let liftB : ∀ j : Fin N, { s : Fin g → PowerSeries E //
      s ∈ chainSectionSpace hE O hup huq he g m ∧
      ∀ i : Fin g, PowerSeries.constantCoeff (s i) = (b j).1 i } := fun j ↦
    let h := exists_chainSection_lift hE O hup huq hgE hOp hOq hpq he hm (b j).2
    ⟨Classical.choose h, Classical.choose_spec h⟩
  let B : Fin N → Fin g → PowerSeries E := fun j ↦ (liftB j).1
  have hB_mem : ∀ j : Fin N, B j ∈ chainSectionSpace hE O hup huq he g m := fun j ↦ (liftB j).2.1
  have hB_const : ∀ (j : Fin N) (i : Fin g), PowerSeries.constantCoeff (B j i) = (b j).1 i :=
    fun j ↦ (liftB j).2.2
  let imgB : Fin N → chainSectionSubspace hE O hup huq he (g := g) m := fun j ↦
    ⟨algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
        (chainRingToAlg hE O hup huq he g ⟨B j, ⟨m, hB_mem j⟩⟩),
      Submodule.subset_span ⟨B j, hB_mem j, rfl⟩⟩
  have hspan : Submodule.span (LaurentSeries K) (Set.range imgB) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    suffices hsub : chainSectionSubspace hE O hup huq he (g := g) m ≤
        Submodule.map (chainSectionSubspace hE O hup huq he (g := g) m).subtype
          (Submodule.span (LaurentSeries K) (Set.range imgB)) by
      obtain ⟨y, hy, hyeq⟩ := hsub hz
      have hy' : y = ⟨z, hz⟩ := Subtype.ext hyeq
      rwa [← hy']
    refine Submodule.span_le.mpr ?_
    rintro z ⟨s, hs, rfl⟩
    obtain ⟨c, hc, _⟩ := existsUnique_coords_of_basis_lift hE O hup huq he b hB_mem hB_const hs
    refine ⟨∑ j : Fin N, (HahnSeries.ofPowerSeries ℤ K (c j)) • imgB j,
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
    apply chainEval_injective hE O hup huq he ⟨0, hg⟩
    have hsmul : ∀ (a : LaurentSeries K) (w : chainField hE O hup huq he g),
        chainEval hE O hup huq he ⟨0, hg⟩ (a • w) =
          laurentMap (algebraMap K E) a * chainEval hE O hup huq he ⟨0, hg⟩ w := fun a w ↦ by
      rw [Algebra.smul_def, map_mul, chainEval_scalar]
    rw [Submodule.coe_subtype, Submodule.coe_sum]
    change chainEval hE O hup huq he ⟨0, hg⟩
        (∑ j : Fin N, HahnSeries.ofPowerSeries ℤ K (c j) • (imgB j).1) =
      chainEval hE O hup huq he ⟨0, hg⟩
        (algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
          (chainRingToAlg hE O hup huq he g ⟨s, ⟨m, hs⟩⟩))
    rw [map_sum, chainEval_algebraMap, chainRingToAlg_val_apply]
    change _ = HahnSeries.ofPowerSeries ℤ E (s ⟨0, hg⟩)
    have hs0 := congrFun hc ⟨0, hg⟩
    rw [hs0, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsmul, chainEval_algebraMap, chainRingToAlg_val_apply, laurentMap_ofPowerSeries]
    change HahnSeries.ofPowerSeries ℤ E (PowerSeries.map (algebraMap K E) (c j)) *
        HahnSeries.ofPowerSeries ℤ E (B j ⟨0, hg⟩) =
      HahnSeries.ofPowerSeries ℤ E (PowerSeries.map (algebraMap K E) (c j) * B j ⟨0, hg⟩)
    rw [map_mul]
  have hli : LinearIndependent (LaurentSeries K) imgB := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    by_contra hne
    push Not at hne
    obtain ⟨j₀, hj₀⟩ := hne
    let S : Finset (Fin N) := Finset.univ.filter fun j ↦ a j ≠ 0
    have hS : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    obtain ⟨j₁, hj₁S, hj₁min⟩ := S.exists_min_image (fun j ↦ (a j).order) hS
    let M : ℤ := (a j₁).order
    let c : Fin N → PowerSeries K := fun j ↦ PowerSeries.mk fun n ↦ (a j).coeff (M + (n : ℤ))
    have hc_sum : ∑ j : Fin N, c j • B j = 0 := by
      apply ofPowerSeriesPi_injective g
      ext i n
      have hev := congrArg (chainEval hE O hup huq he i) (congrArg Subtype.val ha)
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero, map_sum, map_zero] at hev
      have hcoeff := congrArg (fun f : LaurentSeries E ↦ f.coeff (M + (n : ℤ))) hev
      rw [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hcoeff
      rw [ofPowerSeriesPi_apply, map_zero, Pi.zero_apply, HahnSeries.coeff_zero]
      change (HahnSeries.ofPowerSeries ℤ E ((∑ j : Fin N, c j • B j) i)).coeff n = 0
      cases n with
      | negSucc m => exact ofPowerSeries_coeff_of_neg _ (Int.negSucc_lt_zero m)
      | ofNat m =>
        change (HahnSeries.ofPowerSeries ℤ E ((∑ j : Fin N, c j • B j) i)).coeff (m : ℤ) = 0
        rw [HahnSeries.ofPowerSeries_apply_coeff, Finset.sum_apply, map_sum]
        have hcoeff' : ∑ j : Fin N,
            (chainEval hE O hup huq he i (a j • (imgB j).1)).coeff (M + (m : ℤ)) = 0 := by
          simpa using hcoeff
        rw [← hcoeff']
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsmul : chainEval hE O hup huq he i (a j • (imgB j).1) =
            laurentMap (algebraMap K E) (a j) * HahnSeries.ofPowerSeries ℤ E (B j i) := by
          rw [Algebra.smul_def, map_mul, chainEval_scalar, chainEval_algebraMap]
          rfl
        rw [hsmul]
        by_cases haj : a j = 0
        · have hcj0 : c j = 0 := by ext l; simp [c, haj]
          simp [haj, hcj0]
        · have hMle : M ≤ (a j).order := hj₁min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj⟩)
          have hfact : a j = HahnSeries.single M 1 * HahnSeries.ofPowerSeries ℤ K (c j) := by
            ext l
            rw [HahnSeries.coeff_single_mul, one_mul]
            by_cases hge : M ≤ l
            · have hcast : ((l - M).toNat : ℤ) = l - M := Int.toNat_of_nonneg (by omega)
              rw [← hcast, HahnSeries.ofPowerSeries_apply_coeff]
              simp only [c, PowerSeries.coeff_mk, hcast, add_sub_cancel]
            · rw [ofPowerSeries_coeff_of_neg _ (by omega)]
              exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
          rw [hfact, map_mul, laurentMap_single, map_one, laurentMap_ofPowerSeries, mul_assoc,
            ← map_mul, HahnSeries.coeff_single_mul, one_mul]
          have hsub : M + (m : ℤ) - M = (m : ℤ) := by ring
          rw [hsub, HahnSeries.ofPowerSeries_apply_coeff]
          rfl
    have hzero_eq : (0 : Fin g → PowerSeries E) =
        ∑ j : Fin N, (0 : Fin N → PowerSeries K) j • B j := by
      simp
    have huniq := (existsUnique_coords_of_basis_lift hE O hup huq he b hB_mem hB_const
      (Submodule.zero_mem _)).unique hc_sum.symm hzero_eq
    have hc0 : PowerSeries.coeff 0 (c j₁) = 0 := by
      have := congrFun huniq j₁
      simp [this]
    simp only [c, PowerSeries.coeff_mk, Nat.cast_zero, add_zero] at hc0
    have hj₁_ne : a j₁ ≠ 0 := (Finset.mem_filter.mp hj₁S).2
    exact HahnSeries.leadingCoeff_ne_zero.mpr hj₁_ne (by rwa [HahnSeries.leadingCoeff_eq])
  let B_L : Module.Basis (Fin N) (LaurentSeries K)
      (chainSectionSubspace hE O hup huq he (g := g) m) :=
    Module.Basis.mk hli (le_of_eq hspan.symm)
  rw [Module.finrank_eq_card_basis B_L, Fintype.card_fin, hN]

/-- An integral nonzero element of a subalgebra `A ⊆ F` over a field `K₀` has its inverse in `A`. -/
private theorem inv_mem_subalgebra_of_isIntegral {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    (A : Subalgebra K₀ F) {x : F} (hxA : x ∈ A) (hx0 : x ≠ 0) (hint : IsIntegral K₀ x) :
    x⁻¹ ∈ A := by
  let P := minpoly K₀ x
  have hP0 : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hx0
  have hPeval : Polynomial.aeval x P = 0 := minpoly.aeval K₀ x
  let Q : Polynomial K₀ := -Polynomial.C (P.coeff 0)⁻¹ * P.divX
  have hQeq : x⁻¹ = Polynomial.aeval x Q := by
    have hdiv : P = Polynomial.X * P.divX + Polynomial.C (P.coeff 0) :=
      (Polynomial.X_mul_divX_add P).symm
    have h1 := congrArg (Polynomial.aeval x) hdiv
    rw [hPeval, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h1
    have h2 : x * Polynomial.aeval x Q = 1 := by
      simp only [Q, map_mul, map_neg, Polynomial.aeval_C]
      have h3 : x * Polynomial.aeval x P.divX = -(algebraMap K₀ F (P.coeff 0)) := by
        linear_combination -h1
      calc _ = -(algebraMap K₀ F (P.coeff 0)⁻¹) * (x * Polynomial.aeval x P.divX) := by ring
        _ = -(algebraMap K₀ F (P.coeff 0)⁻¹) * -(algebraMap K₀ F (P.coeff 0)) := by rw [h3]
        _ = algebraMap K₀ F ((P.coeff 0)⁻¹ * P.coeff 0) := by rw [neg_mul_neg, map_mul]
        _ = 1 := by rw [inv_mul_cancel₀ hP0, map_one]
    exact inv_eq_of_mul_eq_one_right h2
  rw [hQeq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  exact A.sum_mem fun j _ ↦ A.mul_mem (A.algebraMap_mem _) (A.pow_mem hxA j)

/-- Transcendence of a lift `xChain` of `fE` in `chainField e g` over `LaurentSeries K`. -/
private theorem transcendental_xF_chainField
    {e : ℕ} (he : 1 ≤ e) {g : ℕ} [NeZero g]
    {fE : E} (hfE_ord : O.ord fE = -(ellipticPoleDegree K : ℤ))
    {xChain : Fin g → PowerSeries E}
    (hx_mem : xChain ∈ chainSectionSpace hE O hup huq he g 1)
    (hx_const : ∀ i : Fin g, PowerSeries.constantCoeff (xChain i) = fE) :
    Transcendental (LaurentSeries K)
      (algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
        (chainRingToAlg hE O hup huq he g ⟨xChain, ⟨1, hx_mem⟩⟩)) := by
  have hg : 1 ≤ g := Nat.pos_of_ne_zero (NeZero.ne g)
  let xF : chainField hE O hup huq he g :=
    algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
      (chainRingToAlg hE O hup huq he g ⟨xChain, ⟨1, hx_mem⟩⟩)
  intro halg
  obtain ⟨P, hP0, hPeval⟩ := halg
  let i0 : Fin g := ⟨0, hg⟩
  let S : Finset ℕ := P.support
  have hS : S.Nonempty := Polynomial.support_nonempty.mpr hP0
  obtain ⟨j₀, hj₀S, hj₀min⟩ := S.exists_min_image (fun j ↦ (P.coeff j).order) hS
  let M : ℤ := (P.coeff j₀).order
  let Q : Polynomial K := ∑ j ∈ S.filter (fun j ↦ (P.coeff j).order = M),
    Polynomial.C (P.coeff j).leadingCoeff * Polynomial.X ^ j
  have hQne : Q ≠ 0 := by
    intro hQ0
    have hj₀mem : j₀ ∈ S.filter (fun j ↦ (P.coeff j).order = M) :=
      Finset.mem_filter.mpr ⟨hj₀S, rfl⟩
    have hcj₀ : Q.coeff j₀ = (P.coeff j₀).leadingCoeff := by
      change (Polynomial.lcoeff K j₀) Q = _
      rw [map_sum, Finset.sum_eq_single j₀]
      · simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro b _ hbj
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Ne.symm hbj]
      · intro hnot; exact absurd hj₀mem hnot
    rw [hQ0, Polynomial.coeff_zero] at hcj₀
    exact HahnSeries.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hj₀S) hcj₀.symm
  have hQeval : Polynomial.aeval fE Q = 0 := by
    have hmap := congrArg (chainEval hE O hup huq he i0) hPeval
    rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum] at hmap
    have hcoeffM := congrArg (fun f : LaurentSeries E ↦ f.coeff M) hmap
    rw [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hcoeffM
    have hsumS : ∑ j ∈ S,
        (laurentMap (algebraMap K E) (P.coeff j) *
          HahnSeries.ofPowerSeries ℤ E (xChain i0) ^ j).coeff M = 0 := by
      rw [← hcoeffM]
      have hterm_map : ∀ j ∈ Finset.range (P.natDegree + 1),
          (chainEval hE O hup huq he i0
            (algebraMap (LaurentSeries K) (chainField hE O hup huq he g) (P.coeff j) *
              xF ^ j)).coeff M =
            (laurentMap (algebraMap K E) (P.coeff j) *
              HahnSeries.ofPowerSeries ℤ E (xChain i0) ^ j).coeff M := fun j _ ↦ by
        rw [map_mul, map_pow, chainEval_scalar, chainEval_algebraMap]; rfl
      rw [Finset.sum_congr rfl hterm_map]
      refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp j hj))) fun j _ hnot ↦ ?_
      have hj0 : P.coeff j = 0 := Polynomial.notMem_support_iff.mp hnot
      simp [hj0]
    have hterm : ∀ j ∈ S,
        (laurentMap (algebraMap K E) (P.coeff j) *
          HahnSeries.ofPowerSeries ℤ E (xChain i0) ^ j).coeff M =
          if (P.coeff j).order = M then
            algebraMap K E (P.coeff j).leadingCoeff * fE ^ j
          else 0 := by
      intro j hj
      have hPj : P.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
      have hMle : M ≤ (P.coeff j).order := hj₀min j hj
      have hfE0 : fE ≠ 0 := by
        intro h; rw [h, Place.ord_zero] at hfE_ord
        have := four_le_ellipticPoleDegree K; omega
      have hpow_ne : HahnSeries.ofPowerSeries ℤ E (xChain i0) ^ j ≠ 0 := by
        rw [← map_pow]
        intro h0
        have hc0 := congrArg (fun f : LaurentSeries E ↦ f.coeff ((0 : ℕ) : ℤ)) h0
        rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff,
          map_pow, hx_const i0, HahnSeries.coeff_zero] at hc0
        exact pow_ne_zero j hfE0 hc0
      have hpow_ord : (HahnSeries.ofPowerSeries ℤ E (xChain i0) ^ j).order = 0 := by
        rw [← map_pow]
        apply le_antisymm
        · refine HahnSeries.order_le_of_coeff_ne_zero (g := ((0 : ℕ) : ℤ)) ?_
          rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff,
            map_pow, hx_const i0]
          exact pow_ne_zero j hfE0
        · by_contra hlt; push Not at hlt
          have h0 := ofPowerSeries_coeff_of_neg (xChain i0 ^ j) hlt
          exact HahnSeries.coeff_order_eq_zero.not.mpr (by simpa [map_pow] using hpow_ne) h0
      have hpow_lead : (HahnSeries.ofPowerSeries ℤ E (xChain i0) ^ j).leadingCoeff = fE ^ j := by
        rw [HahnSeries.leadingCoeff_eq, hpow_ord, ← map_pow]
        change (HahnSeries.ofPowerSeries ℤ E (xChain i0 ^ j)).coeff ((0 : ℕ) : ℤ) = fE ^ j
        rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff,
          map_pow, hx_const i0]
      have hmap_ne : laurentMap (algebraMap K E) (P.coeff j) ≠ 0 := fun h0 ↦
        hPj (laurentMap_injective (algebraMap K E).injective (by rwa [map_zero]))
      have hlc : (P.coeff j).coeff (P.coeff j).order ≠ 0 := by
        rw [← HahnSeries.leadingCoeff_eq]
        exact HahnSeries.leadingCoeff_ne_zero.mpr hPj
      have hord_map : (laurentMap (algebraMap K E) (P.coeff j)).order = (P.coeff j).order := by
        apply le_antisymm
        · exact HahnSeries.order_le_of_coeff_ne_zero fun h0 ↦
            hlc ((algebraMap K E).injective (h0.trans (map_zero _).symm))
        · by_contra hlt
          push Not at hlt
          have h0 : (laurentMap (algebraMap K E) (P.coeff j)).coeff
              (laurentMap (algebraMap K E) (P.coeff j)).order = 0 := by
            rw [laurentMap_coeff, HahnSeries.coeff_eq_zero_of_lt_order hlt, map_zero]
          exact HahnSeries.coeff_order_eq_zero.not.mpr hmap_ne h0
      have hlead_map : (laurentMap (algebraMap K E) (P.coeff j)).leadingCoeff =
          algebraMap K E (P.coeff j).leadingCoeff := by
        rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hord_map, laurentMap_coeff]
      have hord_prod : (laurentMap (algebraMap K E) (P.coeff j) *
          HahnSeries.ofPowerSeries ℤ E (xChain i0) ^ j).order = (P.coeff j).order := by
        rw [HahnSeries.order_mul hmap_ne hpow_ne, hord_map, hpow_ord, add_zero]
      by_cases heq : (P.coeff j).order = M
      · simp only [heq, ↓reduceIte]
        have h1 : (laurentMap (algebraMap K E) (P.coeff j) *
            HahnSeries.ofPowerSeries ℤ E (xChain i0) ^ j).coeff M =
            (laurentMap (algebraMap K E) (P.coeff j) *
              HahnSeries.ofPowerSeries ℤ E (xChain i0) ^ j).leadingCoeff := by
          rw [HahnSeries.leadingCoeff_eq, hord_prod, heq]
        rw [h1, HahnSeries.leadingCoeff_mul, hlead_map, hpow_lead]
      · simp only [heq, ↓reduceIte]
        exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hord_prod]; omega)
    rw [map_sum, ← hsumS, Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Polynomial.aeval_C, Polynomial.aeval_X]
  have halg_fE : IsAlgebraic K fE := ⟨Q, hQne, hQeval⟩
  obtain ⟨a, ha⟩ := (isIntegrallyClosedIn_iff.mp isIntegrallyClosedIn_of_isAlgClosed).2
    halg_fE.isIntegral
  have := O.ord_algebraMap a
  rw [ha, hfE_ord] at this
  have := four_le_ellipticPoleDegree K
  omega

/-- **Algebraic function field property**: `chainField e g` is an algebraic function field over
`LaurentSeries K`, finite-dimensional over `L⟮xChain⟯` for any lift `xChain` of a base elliptic
function `fE` with `O.ord fE = -d₀`, `p.ord fE ≥ 1`, `q.ord fE ≥ 1`. -/
theorem isFunctionField_chainField (hgE : genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {e : ℕ} (he : 1 ≤ e) {g : ℕ} [NeZero g]
    {fE : E}
    (hfE_mem : fE ∈ riemannRochSpace
      (((ellipticPoleDegree K : ℕ) : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint O))
    (hfE_ord : O.ord fE = -(ellipticPoleDegree K : ℤ))
    (hfE_p : 1 ≤ p.ord fE) (hfE_q : 1 ≤ q.ord fE)
    {xChain : Fin g → PowerSeries E}
    (hx_mem : xChain ∈ chainSectionSpace hE O hup huq he g 1)
    (hx_const : ∀ i : Fin g, PowerSeries.constantCoeff (xChain i) = fE) :
    let xF : chainField hE O hup huq he g :=
      algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
        (chainRingToAlg hE O hup huq he g ⟨xChain, ⟨1, hx_mem⟩⟩)
    Transcendental (LaurentSeries K) xF ∧
    FiniteDimensional (LaurentSeries K)⟮xF⟯ (chainField hE O hup huq he g) ∧
    IsFunctionField (LaurentSeries K) (chainField hE O hup huq he g) := by
  have hg : 1 ≤ g := Nat.pos_of_ne_zero (NeZero.ne g)
  let xF : chainField hE O hup huq he g :=
    algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
      (chainRingToAlg hE O hup huq he g ⟨xChain, ⟨1, hx_mem⟩⟩)
  have hx_trans : Transcendental (LaurentSeries K) xF :=
    transcendental_xF_chainField hE O hup huq he hfE_ord hx_mem hx_const
  let V2 : Submodule (LaurentSeries K) (chainField hE O hup huq he g) :=
    chainSectionSubspace hE O hup huq he (g := g) 2
  have hV2_fin : FiniteDimensional (LaurentSeries K) V2 := by
    have hfr := finrank_chainSectionSubspace hE O hup huq hgE hOp hOq hpq he (g := g)
      (by omega : 1 ≤ 2)
    have hpos : 0 < Module.finrank (LaurentSeries K) V2 := by
      rw [hfr]
      have hd0 : 4 ≤ ellipticPoleDegree K := four_le_ellipticPoleDegree K
      have hmul : 8 * g ≤ ellipticPoleDegree K * 2 * g := by nlinarith
      omega
    exact Module.finite_of_finrank_pos hpos
  let S2 : Submodule (LaurentSeries K)⟮xF⟯ (chainField hE O hup huq he g) :=
    Submodule.span (LaurentSeries K)⟮xF⟯ (V2 : Set (chainField hE O hup huq he g))
  have hS2_fin : FiniteDimensional (LaurentSeries K)⟮xF⟯ S2 := by
    obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := LaurentSeries K) (M := V2)
    have hspan_eq : S2 = Submodule.span (LaurentSeries K)⟮xF⟯
        (Subtype.val '' (T : Set V2)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        intro v hv
        have hvT : (⟨v, hv⟩ : V2) ∈ Submodule.span (LaurentSeries K) (T : Set V2) := by
          rw [hT]; trivial
        exact Submodule.span_induction (x := (⟨v, hv⟩ : V2))
          (p := fun (w : V2) _ ↦ (w : chainField hE O hup huq he g) ∈
            Submodule.span (LaurentSeries K)⟮xF⟯ (Subtype.val '' (T : Set V2)))
          (fun (w : V2) hw ↦ Submodule.subset_span ⟨w, hw, rfl⟩)
          (Submodule.zero_mem _)
          (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
          (fun c (a : V2) _ ha ↦ by
            have hc : (algebraMap (LaurentSeries K) (LaurentSeries K)⟮xF⟯ c) •
                (a : chainField hE O hup huq he g) = c • (a : chainField hE O hup huq he g) :=
              algebraMap_smul (LaurentSeries K)⟮xF⟯ c (a : chainField hE O hup huq he g)
            rw [SetLike.val_smul, ← hc]
            exact Submodule.smul_mem _ _ ha)
          hvT
      · rw [Submodule.span_le]
        rintro _ ⟨w, _, rfl⟩
        exact Submodule.subset_span w.2
    rw [hspan_eq]
    exact Module.Finite.span_of_finite _ (T.finite_toSet.image Subtype.val)
  have hmem_V2 : ∀ {m : ℕ} (hm : m ≤ 2) (s : Fin g → PowerSeries E)
      (hs : s ∈ chainSectionSpace hE O hup huq he g m),
      algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
        (chainRingToAlg hE O hup huq he g ⟨s, ⟨m, hs⟩⟩) ∈ V2 := fun hm s hs ↦
    Submodule.subset_span ⟨s, chainSectionSpace_mono hE O hup huq he hm hs, rfl⟩
  have hmem_S2 : ∀ (m : ℕ) (s : Fin g → PowerSeries E)
      (hs : s ∈ chainSectionSpace hE O hup huq he g m),
      algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
        (chainRingToAlg hE O hup huq he g ⟨s, ⟨m, hs⟩⟩) ∈ S2 := by
    intro m
    induction m with
    | zero =>
      intro s hs
      exact Submodule.subset_span (hmem_V2 (by omega) s hs)
    | succ m ih =>
      intro s hs
      by_cases hm2 : m + 1 ≤ 2
      · exact Submodule.subset_span (hmem_V2 hm2 s hs)
      · have hm3 : 3 ≤ m + 1 := by omega
        obtain ⟨qS, hqS, rS, hrS, hdecomp⟩ := chainSectionSpace_decomp hE O hup huq hgE
          hOp hOq hpq hfE_mem hfE_ord hfE_p hfE_q he hm3 hx_mem hx_const hs
        have hq_mem : algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
            (chainRingToAlg hE O hup huq he g ⟨qS, ⟨m, by simpa using hqS⟩⟩) ∈ S2 :=
          ih qS (by simpa using hqS)
        have hr_mem : algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
            (chainRingToAlg hE O hup huq he g ⟨rS, ⟨2, hrS⟩⟩) ∈ S2 :=
          Submodule.subset_span (hmem_V2 le_rfl rS hrS)
        have heqF : algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
            (chainRingToAlg hE O hup huq he g ⟨s, ⟨m + 1, hs⟩⟩) =
            (⟨xF, IntermediateField.mem_adjoin_simple_self _ _⟩ : (LaurentSeries K)⟮xF⟯) •
              algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
                (chainRingToAlg hE O hup huq he g ⟨qS, ⟨m, by simpa using hqS⟩⟩) +
            algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
              (chainRingToAlg hE O hup huq he g ⟨rS, ⟨2, hrS⟩⟩) := by
          apply chainEval_injective hE O hup huq he ⟨0, hg⟩
          simp only [map_add, IntermediateField.smul_def, smul_eq_mul, map_mul,
            chainEval_algebraMap, chainRingToAlg_val_apply, xF]
          have h0 := congrFun hdecomp ⟨0, hg⟩
          rw [h0, Pi.add_apply, Pi.mul_apply, map_add, map_mul]
        rw [heqF]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hq_mem) hr_mem
  have halg_S2 : ∀ a : chainAlg hE O hup huq he g,
      algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g) a ∈ S2 := by
    intro a
    obtain ⟨k, s, ⟨m, hs⟩, haeq⟩ := a.2
    have hsmul_eq : algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g) a =
        (algebraMap (LaurentSeries K) (LaurentSeries K)⟮xF⟯ (HahnSeries.single (-(k : ℤ)) 1)) •
          algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
            (chainRingToAlg hE O hup huq he g ⟨s, ⟨m, hs⟩⟩) := by
      apply chainEval_injective hE O hup huq he ⟨0, hg⟩
      change chainEval hE O hup huq he ⟨0, hg⟩ _ =
        chainEval hE O hup huq he ⟨0, hg⟩
          (algebraMap (LaurentSeries K) _ (HahnSeries.single (-(k : ℤ)) 1) * _)
      rw [map_mul, chainEval_scalar, chainEval_algebraMap, chainEval_algebraMap,
        chainRingToAlg_val_apply, laurentMap_single, map_one]
      exact haeq ⟨0, hg⟩
    rw [hsmul_eq]
    exact Submodule.smul_mem _ _ (hmem_S2 m s hs)
  have hS2_mul : ∀ u ∈ S2, ∀ v ∈ S2, u * v ∈ S2 := by
    intro u hu v hv
    have hV2_mul : ∀ w₁ ∈ V2, ∀ w₂ ∈ V2, w₁ * w₂ ∈ S2 := by
      intro w₁ hw₁ w₂ hw₂
      refine Submodule.span_induction (p := fun x _ ↦ x * w₂ ∈ S2) ?_ ?_ ?_ ?_ hw₁
      · rintro _ ⟨s₁, hs₁, rfl⟩
        refine Submodule.span_induction (p := fun y _ ↦
            algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
              (chainRingToAlg hE O hup huq he g ⟨s₁, ⟨2, hs₁⟩⟩) * y ∈ S2) ?_ ?_ ?_ ?_ hw₂
        · rintro _ ⟨s₂, hs₂, rfl⟩
          have hmul_eq : algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
              (chainRingToAlg hE O hup huq he g ⟨s₁, ⟨2, hs₁⟩⟩) *
            algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
              (chainRingToAlg hE O hup huq he g ⟨s₂, ⟨2, hs₂⟩⟩) =
            algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
              (chainRingToAlg hE O hup huq he g
                ⟨s₁ * s₂, ⟨4, mul_mem_chainSectionSpace hE O hup huq he hs₁ hs₂⟩⟩) := by
            rw [← map_mul, ← map_mul]; rfl
          rw [hmul_eq]
          exact hmem_S2 4 (s₁ * s₂) (mul_mem_chainSectionSpace hE O hup huq he hs₁ hs₂)
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
        · intro c x _ hx
          have hc : (algebraMap (LaurentSeries K) (LaurentSeries K)⟮xF⟯ c) •
              (algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
                (chainRingToAlg hE O hup huq he g ⟨s₁, ⟨2, hs₁⟩⟩) * x) =
              algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
                (chainRingToAlg hE O hup huq he g ⟨s₁, ⟨2, hs₁⟩⟩) * (c • x) := by
            rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]; rfl
          rw [← hc]; exact Submodule.smul_mem _ _ hx
      · rw [zero_mul]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx
        have hc : (algebraMap (LaurentSeries K) (LaurentSeries K)⟮xF⟯ c) • (x * w₂) =
            (c • x) * w₂ := by
          rw [Algebra.smul_def, Algebra.smul_def, mul_assoc]; rfl
        rw [← hc]; exact Submodule.smul_mem _ _ hx
    refine Submodule.span_induction (p := fun x _ ↦ x * v ∈ S2) ?_ ?_ ?_ ?_ hu
    · intro w₁ hw₁
      refine Submodule.span_induction (p := fun y _ ↦ w₁ * y ∈ S2) ?_ ?_ ?_ ?_ hv
      · intro w₂ hw₂; exact hV2_mul w₁ hw₁ w₂ hw₂
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  let A2 : Subalgebra (LaurentSeries K)⟮xF⟯ (chainField hE O hup huq he g) :=
    { carrier := S2
      mul_mem' := fun {a b} ha hb ↦ hS2_mul a ha b hb
      one_mem' := by
        have h1 : (1 : chainField hE O hup huq he g) =
            algebraMap (chainAlg hE O hup huq he g) _ 1 := (map_one _).symm
        rw [h1]; exact halg_S2 1
      add_mem' := fun {a b} ha hb ↦ S2.add_mem ha hb
      zero_mem' := S2.zero_mem
      algebraMap_mem' := fun c ↦ by
        have h1 : (1 : chainField hE O hup huq he g) ∈ S2 := by
          rw [← map_one (algebraMap (chainAlg hE O hup huq he g) _)]
          exact halg_S2 1
        simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ c h1 }
  have hA2_fin : FiniteDimensional (LaurentSeries K)⟮xF⟯ A2 :=
    Module.Finite.equiv (LinearEquiv.ofEq S2 A2.toSubmodule rfl)
  have hS2_top : S2 = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := chainAlg hE O hup huq he g) z
    let aF : chainField hE O hup huq he g :=
      algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g) a
    let bF : chainField hE O hup huq he g :=
      algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g) b
    have hba : aF ∈ A2 := halg_S2 a
    have hbb : bF ∈ A2 := halg_S2 b
    have hbne : bF ≠ 0 := fun h0 ↦ (mem_nonZeroDivisors_iff_ne_zero.mp hb)
      ((IsFractionRing.injective (chainAlg hE O hup huq he g)
        (chainField hE O hup huq he g)) (by rwa [map_zero]))
    have hintA : IsIntegral (LaurentSeries K)⟮xF⟯ (⟨bF, hbb⟩ : A2) :=
      (Algebra.IsIntegral.of_finite (R := (LaurentSeries K)⟮xF⟯) (B := A2)).isIntegral ⟨bF, hbb⟩
    have hintF : IsIntegral (LaurentSeries K)⟮xF⟯ bF := hintA.map A2.val
    have hinv : bF⁻¹ ∈ A2 := inv_mem_subalgebra_of_isIntegral A2 hbb hbne hintF
    rw [div_eq_mul_inv]
    exact A2.mul_mem hba hinv
  have hfinF : FiniteDimensional (LaurentSeries K)⟮xF⟯ (chainField hE O hup huq he g) := by
    have eTop := Submodule.topEquiv (R := (LaurentSeries K)⟮xF⟯)
      (M := chainField hE O hup huq he g)
    rw [← hS2_top] at eTop
    exact Module.Finite.equiv eTop
  exact ⟨hx_trans, hfinF, IsFunctionField.of_finiteDimensional_adjoin hx_trans⟩

end ChainRingAndAlg

end AlgebraicGeometry
