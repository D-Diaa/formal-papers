module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.DirectrixRidge
public import Mathlib.RingTheory.Derivation.Basic

import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.Derivation.Ideal
import TauCeti.RingTheory.Ideal.GoingDown
import TauCeti.RingTheory.Ideal.Height

/-!
# Hironaka's Characteristic Polyhedron, Solvable Vertices, and the 3-Line Derivation Lemma

This module provides the characteristic-free local invariant infrastructure for 3-dimensional
hypersurface singularities over arbitrary fields:

1. **Continuous Extension of Derivations & 3-Line Derivation Lemma** (`derivationAdicCompletion`,
   `not_mem_sq_height_one_adicCompletion_of_derivation`, `not_sq_dvd_adicCompletion_of_derivation`,
   `height_comap_eq_two_of_mem_sq_adicCompletion`).
2. **Hironaka's Newton Polyhedron `Δ(f; u, v; z)` and `δ`-Invariant** (`projPoint`,
   `polyhedronPoints`, `inNewtonPolyhedron`, `deltaInv`): convexity, completion invariance,
   permissibility criterion `f ∈ ⟨u, z⟩^m ↔ ∀ (a, b) ∈ Δ, 1 ≤ a`, attainment of `δ` in
   `(1 / m!) · ℕ` (discrete well-foundedness), and equivalence with `weightedIdeal`.
3. **Coordinate Changes & Dissolving Solvable Vertices** (`span_param_change_z`,
   `weightedIdeal_param_change_z`, `weightedInitialForm_param_change_z`,
   `dissolve_solvable_vertex`, `deltaInv_lt_of_dissolve_solvable`).
-/

universe u

namespace AlgebraicGeometry

open IsLocalRing MvPolynomial

public section

/-! ### 1. Continuous Extension of Derivations and the 3-Line Derivation Lemma -/

section DerivationLemma

variable {S : Type u} [CommRing S]

/-- Extend any `ℤ`-derivation `E : Derivation ℤ S S` by continuity to `AdicCompletion I S`. -/
noncomputable def derivationAdicCompletion (I : Ideal S) (E : Derivation ℤ S S) :
    Derivation ℤ (AdicCompletion I S) (AdicCompletion I S) :=
  let step (n : ℕ) :
      S ⧸ (I ^ (n + 1) • ⊤ : Submodule S S) →+ S ⧸ (I ^ n • ⊤ : Submodule S S) :=
    QuotientAddGroup.lift (I ^ (n + 1) • ⊤ : Submodule S S).toAddSubgroup
      ((Submodule.mkQ (I ^ n • ⊤ : Submodule S S)).toAddMonoidHom.comp
        E.toLinearMap.toAddMonoidHom)
      (fun x hx ↦ by
        change Submodule.mkQ (I ^ n • ⊤ : Submodule S S) (E x) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact E.apply_mem_pow_smul_top_of_mem_pow_succ
          (by simpa [Ideal.smul_top_eq_map] using hx))
  { toFun := fun x ↦ ⟨fun n ↦ step n (x.val (n + 1)), fun {m n} hmn ↦ by
      have hcomp := (x.property (Nat.add_le_add_right hmn 1)).symm
      change AdicCompletion.transitionMap I S hmn (step n (x.val (n + 1))) =
        step m (x.val (m + 1))
      rw [hcomp]
      exact Quotient.inductionOn' (x.val (n + 1)) fun _ ↦ rfl⟩
    map_add' := fun _ _ ↦ Subtype.ext <| funext fun n ↦ map_add (step n) _ _
    map_smul' := fun r _ ↦ Subtype.ext <| funext fun n ↦ map_zsmul (step n) r _
    map_one_eq_zero' := Subtype.ext <| funext fun n ↦ by
      change Submodule.Quotient.mk (E 1) = (0 : S ⧸ (I ^ n • ⊤ : Submodule S S))
      rw [E.map_one_eq_zero]; rfl
    leibniz' := fun x y ↦ Subtype.ext <| funext fun n ↦ by
      have hx := (x.property (Nat.le_succ n)).symm
      have hy := (y.property (Nat.le_succ n)).symm
      change step n (x.val (n + 1) * y.val (n + 1)) =
        x.val n * step n (y.val (n + 1)) + y.val n * step n (x.val (n + 1))
      rw [hx, hy]
      refine Quotient.inductionOn₂' (x.val (n + 1)) (y.val (n + 1)) fun a b ↦ ?_
      change Submodule.Quotient.mk (E (a * b)) =
        (Ideal.Quotient.mk _ a) * Submodule.Quotient.mk (E b) +
          (Ideal.Quotient.mk _ b) * Submodule.Quotient.mk (E a)
      rw [E.leibniz a b, smul_eq_mul, smul_eq_mul]; rfl }

@[simp]
theorem derivationAdicCompletion_algebraMap (I : Ideal S) (E : Derivation ℤ S S) (s : S) :
    derivationAdicCompletion I E (algebraMap S (AdicCompletion I S) s) =
      algebraMap S (AdicCompletion I S) (E s) :=
  Subtype.ext <| funext fun _ ↦ rfl

private lemma height_comap_le_of_goingDown {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.HasGoingDown A B] (P : Ideal B) [P.IsPrime] :
    (P.comap (algebraMap A B)).height ≤ P.height := by
  rw [PrimeSpectrum.height_eq_orderHeight ⟨P.comap (algebraMap A B), inferInstance⟩,
    PrimeSpectrum.height_eq_orderHeight ⟨P, inferInstance⟩, Order.height_eq_iSup_last_eq]
  refine iSup₂_le fun l hl ↦ ?_
  have : P.LiesOver l.last.asIdeal := ⟨by rw [hl]⟩
  obtain ⟨L, hlen, hlast, _⟩ := Ideal.exists_ltSeries_of_hasGoingDown l P
  rw [← hlen]; exact Order.length_le_height (by rw [hlast])

private lemma derivation_apply_mem_of_mem_sq {A : Type*} [CommRing A]
    (D : Derivation ℤ A A) (P : Ideal A) {x : A} (hx : x ∈ P ^ 2) : D x ∈ P := by
  simpa [pow_one, Ideal.smul_top_eq_map] using
    D.apply_mem_pow_smul_top_of_mem_pow_succ (I := P) (n := 1) hx

/-- **3-Line Derivation Lemma (part 1)**: If `(S, 𝔪)` is a regular local ring, `f ∈ S` is prime,
and `E : Derivation ℤ S S` satisfies `E f ∉ Ideal.span {f}`, then `ι f ∉ P^2` for any height-1
prime `P` of `S^∧`. -/
theorem not_mem_sq_height_one_adicCompletion_of_derivation [IsRegularLocalRing S]
    {f : S} (hf : Prime f) (E : Derivation ℤ S S) (hEf : E f ∉ Ideal.span {f})
    (P : Ideal (AdicCompletion (maximalIdeal S) S)) [P.IsPrime] (hP : P.height = 1) :
    algebraMap S (AdicCompletion (maximalIdeal S) S) f ∉ P ^ 2 := by
  intro hf2
  let ι := algebraMap S (AdicCompletion (maximalIdeal S) S)
  have hEfP : ι (E f) ∈ P := by
    rw [← derivationAdicCompletion_algebraMap (maximalIdeal S) E f]
    exact derivation_apply_mem_of_mem_sq (derivationAdicCompletion (maximalIdeal S) E) P hf2
  have hfP : ι f ∈ P := Ideal.pow_le_self (by norm_num) hf2
  let 𝔭 : Ideal S := P.comap ι
  have : Algebra.HasGoingDown S (AdicCompletion (maximalIdeal S) S) :=
    Algebra.HasGoingDown.of_flat
  have h𝔭_le : 𝔭.height ≤ 1 := (height_comap_le_of_goingDown P).trans_eq hP
  have : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  have hspan_le : Ideal.span {f} ≤ 𝔭 := (Ideal.span_singleton_le_iff_mem 𝔭).mpr hfP
  have heq : Ideal.span {f} = 𝔭 := by
    by_contra hne
    have h1 : (1 : ℕ∞) ≤ (Ideal.span {f}).height := le_trans (by simp)
      (Ideal.height_add_one_le_of_lt_of_isPrime (I := ⊥)
        (bot_lt_iff_ne_bot.mpr (by simp [hf.ne_zero])))
    have h2 : (2 : ℕ∞) ≤ 𝔭.height :=
      (add_le_add_left h1 1).trans (by
        simpa [add_comm] using Ideal.height_add_one_le_of_lt_of_isPrime
          (lt_of_le_of_ne hspan_le hne))
    exact absurd (h2.trans h𝔭_le) (by norm_num)
  exact hEf (heq ▸ hEfP)

/-- **3-Line Derivation Lemma (squarefree form)**: Under the same hypotheses, no prime element
`g ∈ S^∧` satisfies `g ^ 2 ∣ algebraMap S S^∧ f`. -/
theorem not_sq_dvd_adicCompletion_of_derivation [IsRegularLocalRing S]
    {f : S} (hf : Prime f) (E : Derivation ℤ S S) (hEf : E f ∉ Ideal.span {f})
    (g : AdicCompletion (maximalIdeal S) S) (hg : Prime g) :
    ¬ (g ^ 2 ∣ algebraMap S (AdicCompletion (maximalIdeal S) S) f) := by
  intro hdvd
  let P : Ideal (AdicCompletion (maximalIdeal S) S) := Ideal.span {g}
  have : P.IsPrime := (Ideal.span_singleton_prime hg.ne_zero).mpr hg
  have hP_min : P ∈ P.minimalPrimes := ⟨⟨inferInstance, le_rfl⟩, fun _ h _ ↦ h.2⟩
  have hP_ht : P.height = 1 := le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes P P hP_min)
    (le_trans (by simp) (Ideal.height_add_one_le_of_lt_of_isPrime (I := ⊥)
      (bot_lt_iff_ne_bot.mpr (by simp [P, hg.ne_zero]))))
  exact not_mem_sq_height_one_adicCompletion_of_derivation hf E hEf P hP_ht
    (by rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton])

/-- **3-Line Derivation Lemma (part 2)**: Under the same hypotheses, for every height-2 prime `P`
of `S^∧` with `algebraMap S S^∧ f ∈ P ^ 2`, its contraction `P.comap (algebraMap S S^∧)` in `S`
has height `2`. -/
theorem height_comap_eq_two_of_mem_sq_adicCompletion [IsRegularLocalRing S]
    {f : S} (hf : Prime f) (E : Derivation ℤ S S) (hEf : E f ∉ Ideal.span {f})
    (P : Ideal (AdicCompletion (maximalIdeal S) S)) [P.IsPrime] (hP : P.height = 2)
    (hf2 : algebraMap S (AdicCompletion (maximalIdeal S) S) f ∈ P ^ 2) :
    (P.comap (algebraMap S (AdicCompletion (maximalIdeal S) S))).height = 2 := by
  let ι := algebraMap S (AdicCompletion (maximalIdeal S) S)
  have hEfP : ι (E f) ∈ P := by
    rw [← derivationAdicCompletion_algebraMap (maximalIdeal S) E f]
    exact derivation_apply_mem_of_mem_sq (derivationAdicCompletion (maximalIdeal S) E) P hf2
  have hfP : ι f ∈ P := Ideal.pow_le_self (by norm_num) hf2
  let 𝔭 : Ideal S := P.comap ι
  have : Algebra.HasGoingDown S (AdicCompletion (maximalIdeal S) S) :=
    Algebra.HasGoingDown.of_flat
  have h𝔭_le : 𝔭.height ≤ 2 := (height_comap_le_of_goingDown P).trans_eq hP
  have : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  have hspan_lt : Ideal.span {f} < 𝔭 :=
    lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem 𝔭).mpr hfP) fun heq ↦ hEf (heq ▸ hEfP)
  have h1 : (1 : ℕ∞) ≤ (Ideal.span {f}).height := le_trans (by simp)
    (Ideal.height_add_one_le_of_lt_of_isPrime (I := ⊥)
      (bot_lt_iff_ne_bot.mpr (by simp [hf.ne_zero])))
  exact le_antisymm h𝔭_le
    ((add_le_add_left h1 1).trans (by
      simpa [add_comm] using Ideal.height_add_one_le_of_lt_of_isPrime hspan_lt))

end DerivationLemma

/-! ### 2. Hironaka's Characteristic Polyhedron `Δ(f; u, v; z)` and `δ`-Invariant -/

section NewtonPolyhedron

variable {S : Type u} [CommRing S]

/-- The projected point `(i / (m - l), j / (m - l)) ∈ ℚ²` of a monomial exponent `(i, j, l)`
with respect to level `m` (meaningful when `l < m`). -/
@[expose] def projPoint (m : ℕ) (s : Fin 3 →₀ ℕ) : ℚ × ℚ :=
  ((s 0 : ℚ) / ((m : ℚ) - (s 2 : ℚ)), (s 1 : ℚ) / ((m : ℚ) - (s 2 : ℚ)))

@[simp]
theorem projPoint_zero (m : ℕ) : projPoint m 0 = (0, 0) := by simp [projPoint]

theorem projPoint_nonneg {m : ℕ} {s : Fin 3 →₀ ℕ} (hs : s 2 < m) :
    0 ≤ (projPoint m s).1 ∧ 0 ≤ (projPoint m s).2 := by
  have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hden.le, div_nonneg (Nat.cast_nonneg _) hden.le⟩

theorem monomialWeight_ge_iff_projPoint {α β : ℚ} {m : ℕ} {s : Fin 3 →₀ ℕ} (hs : s 2 < m) :
    (m : ℚ) ≤ monomialWeight α β s ↔
      1 ≤ (projPoint m s).1 * α + (projPoint m s).2 * β := by
  have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
  rw [monomialWeight_def]; dsimp only [projPoint]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, one_le_div hden]
  constructor <;> intro h <;> linarith

theorem monomialWeight_gt_iff_projPoint {α β : ℚ} {m : ℕ} {s : Fin 3 →₀ ℕ} (hs : s 2 < m) :
    (m : ℚ) < monomialWeight α β s ↔
      1 < (projPoint m s).1 * α + (projPoint m s).2 * β := by
  have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
  rw [monomialWeight_def]; dsimp only [projPoint]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, one_lt_div hden]
  constructor <;> intro h <;> linarith

/-- The set of projected Newton support points of `f` at level `m` with respect to `(u, v; z)`. -/
@[expose] def polyhedronPoints [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) (f : S) (m : ℕ) :
    Set (ℚ × ℚ) :=
  {p | ∃ s : Fin 3 →₀ ℕ, s 2 < m ∧ taylorCoeff hdim hspan f s ≠ 0 ∧ p = projPoint m s}

/-- Hironaka's Newton polyhedron `Δ(f; u, v; z) ⊆ ℚ²_{\ge 0}` at level `m`, defined intrinsically
by its support inequalities `f ∈ weightedIdeal u v z α β m → 1 ≤ a * α + b * β`. -/
@[expose] def inNewtonPolyhedron (u v z f : S) (m : ℕ) (p : ℚ × ℚ) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2 ∧
    ∀ α β : ℚ, 0 < α → 0 < β → f ∈ weightedIdeal u v z α β m → 1 ≤ p.1 * α + p.2 * β

theorem inNewtonPolyhedron_mono {u v z f : S} {m : ℕ} {p q : ℚ × ℚ}
    (hp : inNewtonPolyhedron u v z f m p) (h1 : p.1 ≤ q.1) (h2 : p.2 ≤ q.2) :
    inNewtonPolyhedron u v z f m q :=
  ⟨hp.1.trans h1, hp.2.1.trans h2, fun α β hα hβ hf ↦
    (hp.2.2 α β hα hβ hf).trans (add_le_add (mul_le_mul_of_nonneg_right h1 hα.le)
      (mul_le_mul_of_nonneg_right h2 hβ.le))⟩

theorem inNewtonPolyhedron_convex {u v z f : S} {m : ℕ} {p q : ℚ × ℚ} {t : ℚ}
    (hp : inNewtonPolyhedron u v z f m p) (hq : inNewtonPolyhedron u v z f m q)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    inNewtonPolyhedron u v z f m (t * p.1 + (1 - t) * q.1, t * p.2 + (1 - t) * q.2) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  refine ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2.1, hq.2.1], fun α β hα hβ hf ↦ ?_⟩
  have h1 := hp.2.2 α β hα hβ hf
  have h2 := hq.2.2 α β hα hβ hf
  nlinarith

/-- Hironaka's Newton polyhedron `Δ(f; u, v; z)` is unchanged by `𝔪`-adic completion `S → S^∧`. -/
theorem inNewtonPolyhedron_adicCompletion [IsLocalRing S] [IsNoetherianRing S]
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) (f : S) (m : ℕ) (p : ℚ × ℚ) :
    inNewtonPolyhedron (algebraMap S (AdicCompletion (maximalIdeal S) S) u)
      (algebraMap S (AdicCompletion (maximalIdeal S) S) v)
      (algebraMap S (AdicCompletion (maximalIdeal S) S) z)
      (algebraMap S (AdicCompletion (maximalIdeal S) S) f) m p ↔
      inNewtonPolyhedron u v z f m p := by
  simp only [inNewtonPolyhedron]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun α ↦ forall_congr' fun β ↦ forall_congr' fun hα ↦ forall_congr' fun hβ ↦ ?_
  rw [algebraMap_mem_weightedIdeal_iff hspan hα hβ (m : ℚ) f]

theorem mem_weightedIdeal_iff_polyhedronPoints [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) (m : ℕ) (f : S) :
    f ∈ weightedIdeal u v z α β m ↔
      ∀ p ∈ polyhedronPoints hdim hspan f m, 1 ≤ p.1 * α + p.2 * β := by
  rw [mem_weightedIdeal_iff_taylorCoeff hdim hspan hα hβ (m : ℚ) f]
  constructor
  · rintro hall _ ⟨s, hs, hcs, rfl⟩
    exact (monomialWeight_ge_iff_projPoint hs).mp (hall s hcs)
  · intro hall s hcs
    by_cases hs : s 2 < m
    · exact (monomialWeight_ge_iff_projPoint hs).mpr (hall _ ⟨s, hs, hcs, rfl⟩)
    · have hge : (m : ℚ) ≤ (s 2 : ℚ) := Nat.cast_le.mpr (not_lt.mp hs)
      rw [monomialWeight_def]
      nlinarith [Nat.cast_nonneg (α := ℚ) (s 0), Nat.cast_nonneg (α := ℚ) (s 1)]

theorem mem_weightedIdealGT_iff_polyhedronPoints [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) (m : ℕ) (f : S) :
    f ∈ weightedIdealGT u v z α β m ↔
      taylorCoeff hdim hspan f (Finsupp.single 2 m) = 0 ∧
        ∀ p ∈ polyhedronPoints hdim hspan f m, 1 < p.1 * α + p.2 * β := by
  rw [mem_weightedIdealGT_iff_taylorCoeff hdim hspan hα hβ (m : ℚ) f]
  constructor
  · intro hall
    refine ⟨?_, ?_⟩
    · by_contra hne
      have hgt := hall (Finsupp.single 2 m) hne
      simp [monomialWeight_def] at hgt
    · rintro _ ⟨s, hs, hcs, rfl⟩
      exact (monomialWeight_gt_iff_projPoint hs).mp (hall s hcs)
  · rintro ⟨hz0, hall⟩ s hcs
    by_cases hs : s 2 < m
    · exact (monomialWeight_gt_iff_projPoint hs).mpr (hall _ ⟨s, hs, hcs, rfl⟩)
    · have hge : m ≤ s 2 := not_lt.mp hs
      by_cases hgt : m < s 2
      · have hgtq : (m : ℚ) < (s 2 : ℚ) := Nat.cast_lt.mpr hgt
        rw [monomialWeight_def]
        nlinarith [Nat.cast_nonneg (α := ℚ) (s 0), Nat.cast_nonneg (α := ℚ) (s 1)]
      · have hs2 : s 2 = m := by omega
        by_cases h01 : s 0 = 0 ∧ s 1 = 0
        · exfalso; apply hcs
          have hseq : s = Finsupp.single 2 m := by
            ext i; fin_cases i <;> simp [h01.1, h01.2, hs2]
          exact hseq ▸ hz0
        · have hpos : (0 : ℚ) < (s 0 : ℚ) * α + (s 1 : ℚ) * β := by
            by_cases h0 : s 0 = 0
            · have h1 : 0 < s 1 := Nat.pos_of_ne_zero fun h1 ↦ h01 ⟨h0, h1⟩
              have h1q : (0 : ℚ) < (s 1 : ℚ) := Nat.cast_pos.mpr h1
              nlinarith
            · have h0q : (0 : ℚ) < (s 0 : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
              have h1q : (0 : ℚ) ≤ (s 1 : ℚ) := Nat.cast_nonneg _
              nlinarith
          rw [monomialWeight_def]; rw [hs2]; linarith

theorem polyhedronPoints_subset_newtonPolyhedron [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) {p : ℚ × ℚ} (hp : p ∈ polyhedronPoints hdim hspan f m) :
    inNewtonPolyhedron u v z f m p := by
  obtain ⟨s, hs, hcs, rfl⟩ := hp
  obtain ⟨h1, h2⟩ := projPoint_nonneg hs
  exact ⟨h1, h2, fun α β hα hβ hf ↦
    (mem_weightedIdeal_iff_polyhedronPoints hdim hspan hα hβ m f).mp hf _ ⟨s, hs, hcs, rfl⟩⟩

theorem weightedIdeal_one_one_eq_pow (u v z : S) (m : ℕ) :
    weightedIdeal u v z 1 1 (m : ℚ) = Ideal.span ({u, v, z} : Set S) ^ m := by
  refine le_antisymm ?_ ?_
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, j, l, hw, rfl⟩
    have hdeg : m ≤ i + j + l := by
      have : (m : ℚ) ≤ ((i + j + l : ℕ) : ℚ) := by push_cast; linarith
      exact Nat.cast_le.mp this
    have hmem : u ^ i * v ^ j * z ^ l ∈ Ideal.span ({u, v, z} : Set S) ^ (i + j + l) := by
      rw [pow_add, pow_add]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul
        (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) i)
        (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) j))
        (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) l)
    exact Ideal.pow_le_pow_right hdeg hmem
  · induction m with
    | zero =>
      simp only [pow_zero, Nat.cast_zero]
      rw [Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      exact Ideal.subset_span ⟨0, 0, 0, by norm_num, by simp⟩
    | succ n ih =>
      rw [pow_succ]; refine (Ideal.mul_mono ih le_rfl).trans ?_
      rw [Ideal.mul_le]; intro x hx y hy
      refine Submodule.span_induction (p := fun y _ ↦ x * y ∈ weightedIdeal u v z 1 1 ↑(n + 1))
        ?_ (by simp) (fun a b _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
        (fun r a _ ha ↦ by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ ha) hy
      rintro w (hw | hw | hw)
      · rw [hw]
        have hu1 : u ∈ weightedIdeal u v z 1 1 1 := by
          simpa using monomial_mem_weightedIdeal u v z (α := 1) (β := 1) (r := 1)
            (i := 1) (j := 0) (l := 0) (by norm_num)
        simpa [Nat.cast_add] using
          weightedIdeal_mul_le u v z 1 1 (n : ℚ) 1 (Ideal.mul_mem_mul hx hu1)
      · rw [hw]
        have hv1 : v ∈ weightedIdeal u v z 1 1 1 := by
          simpa using monomial_mem_weightedIdeal u v z (α := 1) (β := 1) (r := 1)
            (i := 0) (j := 1) (l := 0) (by norm_num)
        simpa [Nat.cast_add] using
          weightedIdeal_mul_le u v z 1 1 (n : ℚ) 1 (Ideal.mul_mem_mul hx hv1)
      · rw [hw]
        have hz1 : z ∈ weightedIdeal u v z 1 1 1 := by
          simpa using monomial_mem_weightedIdeal u v z (α := 1) (β := 1) (r := 1)
            (i := 0) (j := 0) (l := 1) (by norm_num)
        simpa [Nat.cast_add] using
          weightedIdeal_mul_le u v z 1 1 (n : ℚ) 1 (Ideal.mul_mem_mul hx hz1)

theorem one_le_add_of_inNewtonPolyhedron [IsLocalRing S] {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {f : S} {m : ℕ} (hf : f ∈ maximalIdeal S ^ m) {p : ℚ × ℚ}
    (hp : inNewtonPolyhedron u v z f m p) : 1 ≤ p.1 + p.2 := by
  have h1 := hp.2.2 1 1 zero_lt_one zero_lt_one
    (by rwa [weightedIdeal_one_one_eq_pow, hspan])
  linarith

/-- **Permissibility Criterion for the coordinate curve `V(u, z)`**:
`f ∈ ⟨u, z⟩^m` if and only if every point `(a, b)` of `polyhedronPoints hdim hspan f m`
satisfies `1 ≤ a`. Uses Krull's Intersection Theorem on `S ⧸ ⟨u, z⟩^m`. -/
theorem permissible_curve_iff_polyhedronPoints [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (f : S) (m : ℕ) :
    f ∈ Ideal.span ({u, z} : Set S) ^ m ↔
      ∀ p ∈ polyhedronPoints hdim hspan f m, 1 ≤ p.1 := by
  constructor
  · intro hf p hp
    have hle (ε : ℚ) (hε : 0 < ε) (k : ℕ) :
        Ideal.span ({u, z} : Set S) ^ k ≤ weightedIdeal u v z 1 ε k := by
      induction k with
      | zero =>
        simp only [pow_zero, Nat.cast_zero]
        rw [Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
        exact Ideal.subset_span ⟨0, 0, 0, by norm_num, by simp⟩
      | succ n ih =>
        rw [pow_succ]; refine (Ideal.mul_mono ih le_rfl).trans ?_
        rw [Ideal.mul_le]; intro x hx y hy
        refine Submodule.span_induction
          (p := fun y _ ↦ x * y ∈ weightedIdeal u v z 1 ε ↑(n + 1)) ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
          (fun r a _ ha ↦ by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ ha) hy
        rintro w (hw | hw)
        · rw [hw]
          have hu1 : u ∈ weightedIdeal u v z 1 ε 1 := by
            simpa using monomial_mem_weightedIdeal u v z (α := 1) (β := ε) (r := 1)
              (i := 1) (j := 0) (l := 0) (by norm_num)
          simpa [Nat.cast_add] using
            weightedIdeal_mul_le u v z 1 ε (n : ℚ) 1 (Ideal.mul_mem_mul hx hu1)
        · rw [hw]
          have hz1 : z ∈ weightedIdeal u v z 1 ε 1 := by
            simpa using monomial_mem_weightedIdeal u v z (α := 1) (β := ε) (r := 1)
              (i := 0) (j := 0) (l := 1) (by norm_num)
          simpa [Nat.cast_add] using
            weightedIdeal_mul_le u v z 1 ε (n : ℚ) 1 (Ideal.mul_mem_mul hx hz1)
    by_contra hlt; push Not at hlt
    have hp2 : 0 ≤ p.2 := (polyhedronPoints_subset_newtonPolyhedron hdim hspan f m hp).2.1
    by_cases h20 : p.2 = 0
    · have h1 := (mem_weightedIdeal_iff_polyhedronPoints hdim hspan zero_lt_one zero_lt_one m f).mp
        (hle 1 zero_lt_one m hf) p hp
      linarith
    · have h2pos : 0 < p.2 := lt_of_le_of_ne hp2 (Ne.symm h20)
      let ε : ℚ := (1 - p.1) / (2 * p.2)
      have hε : 0 < ε := div_pos (by linarith) (by linarith)
      have h1 := (mem_weightedIdeal_iff_polyhedronPoints hdim hspan zero_lt_one hε m f).mp
        (hle ε hε m hf) p hp
      have hmul : p.2 * ε = (1 - p.1) / 2 := by dsimp only [ε]; field_simp
      linarith
  · intro hall
    let I : Ideal S := Ideal.span ({u, z} : Set S) ^ m
    have hmem_add (N : ℕ) : f ∈ I ⊔ maximalIdeal S ^ N := by
      have hsub := sub_eval_taylorPoly_eq_remainder hdim hspan f N
      have hpoly : eval (paramTuple u v z) (taylorPoly hdim hspan f N) ∈ I := by
        rw [(taylorPoly hdim hspan f N).as_sum, map_sum]
        refine Ideal.sum_mem I fun s hs ↦ ?_
        have hcs : taylorCoeff hdim hspan f s ≠ 0 := by
          intro h0; apply mem_support_iff.mp hs
          rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
        have hdeg : m ≤ s 0 + s 2 := by
          by_cases hs2 : s 2 < m
          · have h1 := hall _ ⟨s, hs2, hcs, rfl⟩
            have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs2)
            have hq : (m : ℚ) - (s 2 : ℚ) ≤ (s 0 : ℚ) := (one_le_div hden).mp h1
            have hq2 : (m : ℚ) ≤ ((s 0 + s 2 : ℕ) : ℚ) := by push_cast; linarith
            exact Nat.cast_le.mp hq2
          · omega
        rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
        simp only [paramTuple_zero, paramTuple_one, paramTuple_two]
        have huz : u ^ s 0 * z ^ s 2 ∈ Ideal.span ({u, z} : Set S) ^ (s 0 + s 2) := by
          rw [pow_add]
          exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _)
            (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _)
        have huzm : u ^ s 0 * z ^ s 2 ∈ I := Ideal.pow_le_pow_right hdeg huz
        rw [show (taylorPoly hdim hspan f N).coeff s * (u ^ s 0 * v ^ s 1 * z ^ s 2) =
            ((taylorPoly hdim hspan f N).coeff s * v ^ s 1) * (u ^ s 0 * z ^ s 2) by ring]
        exact Ideal.mul_mem_left I _ huzm
      have hrem : (taylorRemainder hdim hspan f N).1 ∈ maximalIdeal S ^ N :=
        (taylorRemainder hdim hspan f N).2
      rw [show f = eval (paramTuple u v z) (taylorPoly hdim hspan f N) +
          (taylorRemainder hdim hspan f N).1 by linear_combination hsub]
      exact Submodule.add_mem_sup hpoly hrem
    have hq0 : Ideal.Quotient.mk I f = 0 := by
      have hbot : (⨅ n : ℕ, maximalIdeal S ^ n • (⊤ : Submodule S (S ⧸ I))) = ⊥ :=
        Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (maximalIdeal S)
          (IsLocalRing.maximalIdeal.isMaximal S).ne_top
      have hmem_inf : Ideal.Quotient.mk I f ∈
          ⨅ n : ℕ, maximalIdeal S ^ n • (⊤ : Submodule S (S ⧸ I)) := by
        rw [Submodule.mem_iInf]; intro N
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hmem_add N)
        have hmk : Ideal.Quotient.mk I f = b • (1 : S ⧸ I) := by
          rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add,
            Algebra.smul_def, mul_one]; rfl
        rw [hmk]; exact Submodule.smul_mem_smul hb Submodule.mem_top
      rw [hbot] at hmem_inf; exact hmem_inf
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq0

/-- **Hironaka's `δ`-invariant `δ(f; u, v; z) ∈ WithTop ℚ`**:
`inf { a + b : (a, b) ∈ Δ(f; u, v; z) }`, defined cleanly via `Nat.find` on the discrete subset
`m! · (a + b) ∈ ℕ` (returning `⊤` when `polyhedronPoints` is empty). -/
noncomputable def deltaInv [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) (f : S) (m : ℕ) : WithTop ℚ :=
  let _ := Classical.propDecidable
  if h : ∃ n : ℕ, ∃ s : Fin 3 →₀ ℕ, s 2 < m ∧ taylorCoeff hdim hspan f s ≠ 0 ∧
      (s 0 + s 1) * (m.factorial / (m - s 2)) = n
  then (((Nat.find h : ℚ) / (m.factorial : ℚ) : ℚ) : WithTop ℚ)
  else ⊤

private lemma projPoint_sum_eq_nat_div {m : ℕ} {s : Fin 3 →₀ ℕ} (hs : s 2 < m) :
    (projPoint m s).1 + (projPoint m s).2 =
      (((s 0 + s 1) * (m.factorial / (m - s 2)) : ℕ) : ℚ) / (m.factorial : ℚ) := by
  have hdvd : m - s 2 ∣ m.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
  have hsub : ((m - s 2 : ℕ) : ℚ) = (m : ℚ) - (s 2 : ℚ) := Nat.cast_sub hs.le
  have hfac : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hmul : ((m - s 2 : ℕ) : ℚ) * ((m.factorial / (m - s 2) : ℕ) : ℚ) = (m.factorial : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  dsimp only [projPoint]
  rw [← add_div, div_eq_div_iff hden.ne' hfac]
  push_cast
  have hmul' : ((m : ℚ) - (s 2 : ℚ)) * ((m.factorial / (m - s 2) : ℕ) : ℚ) = (m.factorial : ℚ) :=
    hsub ▸ hmul
  linear_combination ((s 0 : ℚ) + (s 1 : ℚ)) * hmul'.symm

theorem deltaInv_eq_top_iff [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) (f : S) (m : ℕ) :
    deltaInv hdim hspan f m = ⊤ ↔ polyhedronPoints hdim hspan f m = ∅ := by
  classical
  dsimp only [deltaInv]
  split_ifs with h
  · constructor
    · intro htop; exact absurd htop WithTop.coe_ne_top
    · intro hemp
      obtain ⟨_, s, hs, hcs, _⟩ := h
      have hmem : projPoint m s ∈ polyhedronPoints hdim hspan f m := ⟨s, hs, hcs, rfl⟩
      rw [hemp] at hmem; exact False.elim hmem
  · constructor
    · intro _; ext p; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨s, hs, hcs, rfl⟩
      exact h ⟨(s 0 + s 1) * (m.factorial / (m - s 2)), s, hs, hcs, rfl⟩
    · intro _; rfl

theorem deltaInv_le_projPoint_sum [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) (f : S) (m : ℕ)
    {p : ℚ × ℚ} (hp : p ∈ polyhedronPoints hdim hspan f m) :
    deltaInv hdim hspan f m ≤ ((p.1 + p.2 : ℚ) : WithTop ℚ) := by
  classical
  obtain ⟨s, hs, hcs, rfl⟩ := hp
  have hex : ∃ n : ℕ, ∃ t : Fin 3 →₀ ℕ, t 2 < m ∧ taylorCoeff hdim hspan f t ≠ 0 ∧
      (t 0 + t 1) * (m.factorial / (m - t 2)) = n :=
    ⟨(s 0 + s 1) * (m.factorial / (m - s 2)), s, hs, hcs, rfl⟩
  dsimp only [deltaInv]; simp only [hex, ↓reduceDIte, WithTop.coe_le_coe]
  rw [projPoint_sum_eq_nat_div hs]
  have hle : Nat.find hex ≤ (s 0 + s 1) * (m.factorial / (m - s 2)) :=
    Nat.find_min' hex ⟨s, hs, hcs, rfl⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg _)

/-- Attainment of `deltaInv`: whenever `deltaInv = d < ⊤`, there exists a support point
`(a, b) ∈ polyhedronPoints` with `a + b = d` and `d = k / m!` for some `k : ℕ`. -/
theorem exists_min_sum_point [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) (f : S) (m : ℕ)
    {d : ℚ} (hd : deltaInv hdim hspan f m = (d : WithTop ℚ)) :
    ∃ p ∈ polyhedronPoints hdim hspan f m, p.1 + p.2 = d := by
  classical
  dsimp only [deltaInv] at hd
  split_ifs at hd with hex
  · have hdeq : (Nat.find hex : ℚ) / (m.factorial : ℚ) = d := WithTop.coe_injective hd
    obtain ⟨s, hs, hcs, hns⟩ := Nat.find_spec hex
    exact ⟨projPoint m s, ⟨s, hs, hcs, rfl⟩, by rw [projPoint_sum_eq_nat_div hs, hns, hdeq]⟩
  · exact absurd hd WithTop.top_ne_coe

/-- **Hironaka's `m!`-Integrality / Discreteness of `δ`**: every finite value of `deltaInv`
lies in `(1 / m!) · ℕ`. -/
theorem deltaInv_mul_factorial_nat [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) (f : S) (m : ℕ)
    {d : ℚ} (hd : deltaInv hdim hspan f m = (d : WithTop ℚ)) :
    ∃ k : ℕ, d = (k : ℚ) / (m.factorial : ℚ) := by
  classical
  dsimp only [deltaInv] at hd
  split_ifs at hd with hex
  · exact ⟨Nat.find hex, (WithTop.coe_injective hd).symm⟩
  · exact absurd hd WithTop.top_ne_coe

theorem le_deltaInv_iff_mem_weightedIdeal [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) (f : S) (m : ℕ)
    {d : ℚ} (hd : 0 < d) :
    (d : WithTop ℚ) ≤ deltaInv hdim hspan f m ↔
      f ∈ weightedIdeal u v z d⁻¹ d⁻¹ m := by
  have hinv : 0 < d⁻¹ := inv_pos.mpr hd
  rw [mem_weightedIdeal_iff_polyhedronPoints hdim hspan hinv hinv m f]
  have heq (p : ℚ × ℚ) : 1 ≤ p.1 * d⁻¹ + p.2 * d⁻¹ ↔ d ≤ p.1 + p.2 := by
    rw [← add_mul, ← div_eq_mul_inv, one_le_div hd]
  simp_rw [heq]
  constructor
  · intro hle p hp
    exact WithTop.coe_le_coe.mp (hle.trans (deltaInv_le_projPoint_sum hdim hspan f m hp))
  · intro hall
    cases hδ : deltaInv hdim hspan f m with
    | top => exact le_top
    | coe q =>
      obtain ⟨p, hp, rfl⟩ := exists_min_sum_point hdim hspan f m hδ
      exact WithTop.coe_le_coe.mpr (hall p hp)

theorem lt_deltaInv_iff_mem_weightedIdealGT [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) (f : S) (m : ℕ)
    {d : ℚ} (hd : 0 < d) (hz : taylorCoeff hdim hspan f (Finsupp.single 2 m) = 0) :
    (d : WithTop ℚ) < deltaInv hdim hspan f m ↔
      f ∈ weightedIdealGT u v z d⁻¹ d⁻¹ m := by
  have hinv : 0 < d⁻¹ := inv_pos.mpr hd
  rw [mem_weightedIdealGT_iff_polyhedronPoints hdim hspan hinv hinv m f]
  have heq (p : ℚ × ℚ) : 1 < p.1 * d⁻¹ + p.2 * d⁻¹ ↔ d < p.1 + p.2 := by
    rw [← add_mul, ← div_eq_mul_inv, one_lt_div hd]
  simp_rw [heq]
  constructor
  · intro hlt
    refine ⟨hz, fun p hp ↦ WithTop.coe_lt_coe.mp
      (hlt.trans_le (deltaInv_le_projPoint_sum hdim hspan f m hp))⟩
  · rintro ⟨_, hall⟩
    cases hδ : deltaInv hdim hspan f m with
    | top => exact WithTop.coe_lt_top d
    | coe q =>
      obtain ⟨p, hp, rfl⟩ := exists_min_sum_point hdim hspan f m hδ
      exact WithTop.coe_lt_coe.mpr (hall p hp)

theorem one_le_deltaInv [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) {f : S} {m : ℕ}
    (hf : f ∈ maximalIdeal S ^ m) : (1 : WithTop ℚ) ≤ deltaInv hdim hspan f m := by
  change ((1 : ℚ) : WithTop ℚ) ≤ deltaInv hdim hspan f m
  rw [le_deltaInv_iff_mem_weightedIdeal hdim hspan f m zero_lt_one, inv_one,
    weightedIdeal_one_one_eq_pow, hspan]
  exact hf

/-- Invariance of `deltaInv` under `𝔪`-adic completion `S → S^∧`. -/
theorem deltaInv_adicCompletion [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    (hdimC : ringKrullDim (AdicCompletion (maximalIdeal S) S) = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (hspanC : Ideal.span {algebraMap S (AdicCompletion (maximalIdeal S) S) u,
      algebraMap S (AdicCompletion (maximalIdeal S) S) v,
      algebraMap S (AdicCompletion (maximalIdeal S) S) z} =
      maximalIdeal (AdicCompletion (maximalIdeal S) S))
    (f : S) (m : ℕ) :
    deltaInv hdimC hspanC (algebraMap S (AdicCompletion (maximalIdeal S) S) f) m =
      deltaInv hdim hspan f m := by
  have hle_iff (d : ℚ) (hd : 0 < d) :
      (d : WithTop ℚ) ≤ deltaInv hdimC hspanC (algebraMap S _ f) m ↔
        (d : WithTop ℚ) ≤ deltaInv hdim hspan f m := by
    rw [le_deltaInv_iff_mem_weightedIdeal hdimC hspanC _ m hd,
      le_deltaInv_iff_mem_weightedIdeal hdim hspan f m hd,
      algebraMap_mem_weightedIdeal_iff hspan (inv_pos.mpr hd) (inv_pos.mpr hd) (m : ℚ) f]
  cases h1 : deltaInv hdimC hspanC (algebraMap S _ f) m with
  | top =>
    cases h2 : deltaInv hdim hspan f m with
    | top => rfl
    | coe q =>
      have hq0 : 0 ≤ q := by
        obtain ⟨p, hp, rfl⟩ := exists_min_sum_point hdim hspan f m h2
        obtain ⟨h1p, h2p⟩ := polyhedronPoints_subset_newtonPolyhedron hdim hspan f m hp
        linarith
      have hlt := (hle_iff (q + 1) (by linarith)).mp (by rw [h1]; exact le_top)
      rw [h2, WithTop.coe_le_coe] at hlt; linarith
  | coe q₁ =>
    have hq1_0 : 0 ≤ q₁ := by
      obtain ⟨p, hp, rfl⟩ := exists_min_sum_point hdimC hspanC _ m h1
      obtain ⟨h1p, h2p⟩ := polyhedronPoints_subset_newtonPolyhedron hdimC hspanC _ m hp
      linarith
    cases h2 : deltaInv hdim hspan f m with
    | top =>
      have hlt := (hle_iff (q₁ + 1) (by linarith)).mpr (by rw [h2]; exact le_top)
      rw [h1, WithTop.coe_le_coe] at hlt; linarith
    | coe q₂ =>
      have hq2_0 : 0 ≤ q₂ := by
        obtain ⟨p, hp, rfl⟩ := exists_min_sum_point hdim hspan f m h2
        obtain ⟨h1p, h2p⟩ := polyhedronPoints_subset_newtonPolyhedron hdim hspan f m hp
        linarith
      congr 1; apply le_antisymm
      · by_contra hgt; push Not at hgt
        have hle := (hle_iff q₁ (lt_of_le_of_lt hq2_0 hgt)).mp (by rw [h1])
        rw [h2, WithTop.coe_le_coe] at hle; linarith
      · by_contra hgt; push Not at hgt
        have hle := (hle_iff q₂ (lt_of_le_of_lt hq1_0 hgt)).mpr (by rw [h2])
        rw [h1, WithTop.coe_le_coe] at hle; linarith

end NewtonPolyhedron

/-! ### 3. Coordinate Changes and Dissolving Solvable Vertices -/

section SolvableVertex

variable {S : Type u} [CommRing S]

/-- Shifting the third regular parameter by a monomial in `(u, v)` of degree `≥ 1` preserves
regular parameters. -/
theorem span_param_change_z {u v z r : S} {a b : ℕ} (hab : 1 ≤ a + b) :
    Ideal.span ({u, v, z + r * u ^ a * v ^ b} : Set S) = Ideal.span ({u, v, z} : Set S) := by
  have huv_mem (z₀ : S) : r * u ^ a * v ^ b ∈ Ideal.span ({u, v, z₀} : Set S) := by
    by_cases ha : 1 ≤ a
    · have heq : r * u ^ a * v ^ b = (r * u ^ (a - 1) * v ^ b) * u := by
        have ha' : a = (a - 1) + 1 := (Nat.sub_add_cancel ha).symm
        conv_lhs => rw [ha', pow_succ]
        ring
      rw [heq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · have hb : 1 ≤ b := by omega
      have heq : r * u ^ a * v ^ b = (r * u ^ a * v ^ (b - 1)) * v := by
        have hb' : b = (b - 1) + 1 := (Nat.sub_add_cancel hb).symm
        conv_lhs => rw [hb', pow_succ]
        ring
      rw [heq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro w (hw | hw | hw)
    · rw [hw]; exact Ideal.subset_span (by simp)
    · rw [hw]; exact Ideal.subset_span (by simp)
    · rw [hw]; exact add_mem (Ideal.subset_span (by simp)) (huv_mem z)
  · rintro w (hw | hw | hw)
    · rw [hw]; exact Ideal.subset_span (by simp)
    · rw [hw]; exact Ideal.subset_span (by simp)
    · rw [hw]
      have hz' : z + r * u ^ a * v ^ b ∈ ({u, v, z + r * u ^ a * v ^ b} : Set S) := by simp
      have hmem := sub_mem (Ideal.subset_span hz') (huv_mem (z + r * u ^ a * v ^ b))
      simpa [add_sub_cancel_right] using hmem

private lemma weightedIdeal_param_change_z_le {u v z r : S} {α β q : ℚ} {a b : ℕ}
    (hw : (a : ℚ) * α + (b : ℚ) * β = 1) :
    weightedIdeal u v (z + r * u ^ a * v ^ b) α β q ≤ weightedIdeal u v z α β q := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, j, l, hwl, rfl⟩
  rw [add_pow, Finset.mul_sum]
  refine Ideal.sum_mem _ fun t ht ↦ ?_
  have hterm : u ^ i * v ^ j * (z ^ t * (r * u ^ a * v ^ b) ^ (l - t) * (l.choose t : S)) =
      (r ^ (l - t) * (l.choose t : S)) *
        (u ^ (i + a * (l - t)) * v ^ (j + b * (l - t)) * z ^ t) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
  rw [hterm]
  refine Ideal.mul_mem_left _ _ (monomial_mem_weightedIdeal u v z ?_)
  have htl : t ≤ l := Finset.mem_range_succ_iff.mp ht
  have hsub : ((l - t : ℕ) : ℚ) = (l : ℚ) - (t : ℚ) := Nat.cast_sub htl
  push_cast; rw [hsub]
  have h1 : ((i : ℚ) + (a : ℚ) * ((l : ℚ) - (t : ℚ))) * α +
      ((j : ℚ) + (b : ℚ) * ((l : ℚ) - (t : ℚ))) * β + (t : ℚ) =
      ((i : ℚ) * α + (j : ℚ) * β + (l : ℚ)) +
        ((l : ℚ) - (t : ℚ)) * ((a : ℚ) * α + (b : ℚ) * β - 1) := by ring
  rw [h1, hw, sub_self, mul_zero, add_zero]; exact hwl

private lemma weightedIdealGT_param_change_z_le {u v z r : S} {α β q : ℚ} {a b : ℕ}
    (hw : (a : ℚ) * α + (b : ℚ) * β = 1) :
    weightedIdealGT u v (z + r * u ^ a * v ^ b) α β q ≤ weightedIdealGT u v z α β q := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, j, l, hwl, rfl⟩
  rw [add_pow, Finset.mul_sum]
  refine Ideal.sum_mem _ fun t ht ↦ ?_
  have hterm : u ^ i * v ^ j * (z ^ t * (r * u ^ a * v ^ b) ^ (l - t) * (l.choose t : S)) =
      (r ^ (l - t) * (l.choose t : S)) *
        (u ^ (i + a * (l - t)) * v ^ (j + b * (l - t)) * z ^ t) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
  rw [hterm]
  refine Ideal.mul_mem_left _ _ (monomial_mem_weightedIdealGT u v z ?_)
  have htl : t ≤ l := Finset.mem_range_succ_iff.mp ht
  have hsub : ((l - t : ℕ) : ℚ) = (l : ℚ) - (t : ℚ) := Nat.cast_sub htl
  push_cast; rw [hsub]
  have h1 : ((i : ℚ) + (a : ℚ) * ((l : ℚ) - (t : ℚ))) * α +
      ((j : ℚ) + (b : ℚ) * ((l : ℚ) - (t : ℚ))) * β + (t : ℚ) =
      ((i : ℚ) * α + (j : ℚ) * β + (l : ℚ)) +
        ((l : ℚ) - (t : ℚ)) * ((a : ℚ) * α + (b : ℚ) * β - 1) := by ring
  rw [h1, hw, sub_self, mul_zero, add_zero]; exact hwl

theorem weightedIdeal_param_change_z {u v z r : S} {α β q : ℚ} {a b : ℕ}
    (hw : (a : ℚ) * α + (b : ℚ) * β = 1) :
    weightedIdeal u v (z + r * u ^ a * v ^ b) α β q = weightedIdeal u v z α β q := by
  refine le_antisymm (weightedIdeal_param_change_z_le hw) ?_
  have hrev := weightedIdeal_param_change_z_le (u := u) (v := v)
    (z := z + r * u ^ a * v ^ b) (r := -r) (q := q) hw
  simpa [neg_mul, add_neg_cancel_right] using hrev

theorem weightedIdealGT_param_change_z {u v z r : S} {α β q : ℚ} {a b : ℕ}
    (hw : (a : ℚ) * α + (b : ℚ) * β = 1) :
    weightedIdealGT u v (z + r * u ^ a * v ^ b) α β q = weightedIdealGT u v z α β q := by
  refine le_antisymm (weightedIdealGT_param_change_z_le hw) ?_
  have hrev := weightedIdealGT_param_change_z_le (u := u) (v := v)
    (z := z + r * u ^ a * v ^ b) (r := -r) (q := q) hw
  simpa [neg_mul, add_neg_cancel_right] using hrev

private lemma aeval_param_change_isWeightedHomogeneous {R : Type*} [CommRing R]
    {α β q : ℚ} {a b : ℕ} (hw : (a : ℚ) * α + (b : ℚ) * β = 1) (c : R)
    {F : MvPolynomial (Fin 3) R} (hF : IsWeightedHomogeneous3 α β q F) :
    IsWeightedHomogeneous3 α β q
      (aeval ![X 0, X 1, X 2 - C c * X 0 ^ a * X 1 ^ b] F) := by
  classical
  have hlin : IsWeightedHomogeneous3 α β 1
      (X 2 - C c * X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 3) R) := fun s hs ↦ by
    rw [mem_support_iff, coeff_sub] at hs
    by_cases hs1 : (X 2 : MvPolynomial (Fin 3) R).coeff s ≠ 0
    · have : s = Finsupp.single 2 1 := by
        rw [coeff_X] at hs1; split_ifs at hs1 with h
        · exact h.symm
        · exact absurd rfl hs1
      rw [this]; simp [monomialWeight_def]
    · push Not at hs1
      have hs2 : (C c * (X 0 : MvPolynomial (Fin 3) R) ^ a * X 1 ^ b).coeff s ≠ 0 := by
        intro h0; exact hs (by rw [hs1, h0, sub_self])
      have hmon : C c * (X 0 : MvPolynomial (Fin 3) R) ^ a * X 1 ^ b =
          monomial (Finsupp.single 0 a + Finsupp.single 1 b) c := by
        symm
        rw [monomial_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        simp [mul_assoc]
      rw [hmon, coeff_monomial] at hs2
      split_ifs at hs2 with h
      · rw [← h, monomialWeight_add]; simp [monomialWeight_def, hw]
      · exact absurd rfl hs2
  have hmul_hom {r₁ r₂ : ℚ} {p p' : MvPolynomial (Fin 3) R}
      (hp : IsWeightedHomogeneous3 α β r₁ p) (hp' : IsWeightedHomogeneous3 α β r₂ p') :
      IsWeightedHomogeneous3 α β (r₁ + r₂) (p * p') := fun s hs ↦ by
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := Finset.mem_add.mp (support_mul p p' hs)
    rw [monomialWeight_add, hp t₁ ht₁, hp' t₂ ht₂]
  have hpow_hom {r₁ : ℚ} {p : MvPolynomial (Fin 3) R} (hp : IsWeightedHomogeneous3 α β r₁ p)
      (n : ℕ) : IsWeightedHomogeneous3 α β (n * r₁) (p ^ n) := by
    induction n with
    | zero =>
      intro s hs
      have : s = 0 := by
        rw [pow_zero, mem_support_iff, coeff_one] at hs
        split_ifs at hs with h
        · exact h.symm
        · exact absurd rfl hs
      simp [this, monomialWeight_def]
    | succ n ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact hmul_hom ih hp
  intro s hs
  rw [F.as_sum, map_sum] at hs
  obtain ⟨t, ht, hst⟩ := Finset.mem_biUnion.mp (support_sum hs)
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three] at hst
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, algebraMap_eq] at hst
  have hC : IsWeightedHomogeneous3 α β 0 (C (F.coeff t) : MvPolynomial (Fin 3) R) := fun u hu ↦ by
    have : u = 0 := by
      rw [mem_support_iff, coeff_C] at hu
      split_ifs at hu with h
      · exact h.symm
      · exact absurd rfl hu
    simp [this, monomialWeight_def]
  have hX0 : IsWeightedHomogeneous3 α β α (X 0 : MvPolynomial (Fin 3) R) := fun u hu ↦ by
    have : u = Finsupp.single 0 1 := by
      rw [mem_support_iff, coeff_X] at hu
      split_ifs at hu with h
      · exact h.symm
      · exact absurd rfl hu
    simp [this, monomialWeight_def]
  have hX1 : IsWeightedHomogeneous3 α β β (X 1 : MvPolynomial (Fin 3) R) := fun u hu ↦ by
    have : u = Finsupp.single 1 1 := by
      rw [mem_support_iff, coeff_X] at hu
      split_ifs at hu with h
      · exact h.symm
      · exact absurd rfl hu
    simp [this, monomialWeight_def]
  have hprod := hmul_hom hC (hmul_hom (hmul_hom (hpow_hom hX0 (t 0)) (hpow_hom hX1 (t 1)))
    (hpow_hom hlin (t 2)))
  have hwt : 0 + ((t 0 : ℚ) * α + (t 1 : ℚ) * β + (t 2 : ℚ) * 1) = q := by
    have := hF t ht; rw [monomialWeight_def] at this; linarith
  rw [hwt] at hprod; exact hprod s hst

theorem taylorCoeff_monomial_ne_zero [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (s : Fin 3 →₀ ℕ) :
    taylorCoeff hdim hspan (u ^ s 0 * v ^ s 1 * z ^ s 2) s ≠ 0 := by
  have hmon : eval (paramTuple u v z) (monomial s (1 : S)) = u ^ s 0 * v ^ s 1 * z ^ s 2 := by
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]; simp
  have hmw : u ^ s 0 * v ^ s 1 * z ^ s 2 ∈ weightedIdeal u v z 1 1 (monomialWeight 1 1 s) :=
    monomial_mem_weightedIdeal u v z le_rfl
  have hwin := weightedInitialForm_eq_of_sub_mem hdim hspan zero_lt_one zero_lt_one
    (monomialWeight 1 1 s) hmw (F := monomial s (1 : S))
    (fun t ht ↦ by
      rw [mem_support_iff, coeff_monomial] at ht
      split_ifs at ht with h
      · exact h ▸ rfl
      · exact absurd rfl ht)
    (by rw [hmon, sub_self]; exact zero_mem _)
  have hc := congrArg (fun p ↦ p.coeff s) hwin
  rw [coeff_weightedInitialForm, coeff_map, coeff_monomial] at hc
  simp only [↓reduceIte, map_one] at hc
  rw [hc]; exact one_ne_zero

private lemma eval_param_change_sub_mem [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) (q : ℚ) {f : S} (hf : f ∈ weightedIdeal u v z α β q) :
    ∃ F : MvPolynomial (Fin 3) S, IsWeightedHomogeneous3 α β q F ∧
      MvPolynomial.map (residue S) F = weightedInitialForm hdim hspan hα hβ q hf ∧
      f - eval (paramTuple u v z) F ∈ weightedIdealGT u v z α β q := by
  classical
  let G := weightedInitialForm hdim hspan hα hβ q hf
  let F : MvPolynomial (Fin 3) S :=
    ∑ s ∈ G.support, monomial s (residueSection S (G.coeff s))
  have hF_coeff (s : Fin 3 →₀ ℕ) : F.coeff s = residueSection S (G.coeff s) := by
    dsimp only [F]; rw [coeff_sum]
    by_cases hs : s ∈ G.support
    · rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [coeff_monomial, hts])
        (fun h ↦ absurd hs h), coeff_monomial]; simp
    · rw [Finset.sum_eq_zero fun t ht ↦ by
        simp [coeff_monomial, show t ≠ s from fun h ↦ hs (h ▸ ht)],
        notMem_support_iff.mp hs, residueSection_zero]
  have hF_hom : IsWeightedHomogeneous3 α β q F := fun s hs ↦ by
    rw [mem_support_iff, hF_coeff] at hs
    exact weightedInitialForm_isWeightedHomogeneous hdim hspan hα hβ q hf s
      (mem_support_iff.mpr fun h0 ↦ hs (by rw [h0, residueSection_zero]))
  have hF_map : MvPolynomial.map (residue S) F = G := by
    ext s; rw [coeff_map, hF_coeff, residue_residueSection]
  have hsub : f - eval (paramTuple u v z) F ∈ weightedIdealGT u v z α β q := by
    obtain ⟨N, hN⟩ := span_pow_le_weightedIdealGT u v z hα hβ q
    rw [hspan] at hN
    have hrem := sub_eval_taylorPoly_eq_remainder hdim hspan f N
    have hN_deg (s : Fin 3 →₀ ℕ) (hs : s 0 + s 1 + s 2 ≥ N) : q < monomialWeight α β s := by
      have hmem : u ^ s 0 * v ^ s 1 * z ^ s 2 ∈ weightedIdealGT u v z α β q := by
        apply hN
        have hpow : u ^ s 0 * v ^ s 1 * z ^ s 2 ∈ maximalIdeal S ^ (s 0 + s 1 + s 2) := by
          rw [← hspan, pow_add, pow_add]
          exact Ideal.mul_mem_mul (Ideal.mul_mem_mul
            (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _)
            (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _))
            (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _)
        exact Ideal.pow_le_pow_right hs hpow
      exact (mem_weightedIdealGT_iff_taylorCoeff hdim hspan hα hβ q _).mp hmem s
        (taylorCoeff_monomial_ne_zero hdim hspan s)
    have hdiff : eval (paramTuple u v z) (taylorPoly hdim hspan f N - F) ∈
        weightedIdealGT u v z α β q := by
      rw [(taylorPoly hdim hspan f N - F).as_sum, map_sum]
      refine Ideal.sum_mem _ fun s hs ↦ ?_
      have hc_ne : (taylorPoly hdim hspan f N).coeff s ≠ F.coeff s :=
        sub_ne_zero.mp (by simpa [coeff_sub] using mem_support_iff.mp hs)
      have hcs : taylorCoeff hdim hspan f s ≠ 0 := fun h0 ↦ hc_ne <| by
        rw [coeff_taylorPoly, hF_coeff, coeff_weightedInitialForm]
        split_ifs <;> simp [h0]
      have hw_ge : q ≤ monomialWeight α β s :=
        (mem_weightedIdeal_iff_taylorCoeff hdim hspan hα hβ q f).mp hf s hcs
      have hw_gt : q < monomialWeight α β s := by
        refine lt_of_le_of_ne hw_ge fun heq ↦ hc_ne ?_
        have hsN : s 0 + s 1 + s 2 < N := by
          by_contra hge; exact (ne_of_lt (hN_deg s (not_lt.mp hge))) heq
        rw [coeff_taylorPoly, hF_coeff, coeff_weightedInitialForm]
        simp only [hsN, heq.symm, ↓reduceIte]
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
      simp only [paramTuple_zero, paramTuple_one, paramTuple_two]
      exact Ideal.mul_mem_left _ _ (monomial_mem_weightedIdealGT u v z hw_gt)
    have hEq : f - eval (paramTuple u v z) F =
        eval (paramTuple u v z) (taylorPoly hdim hspan f N - F) +
          (taylorRemainder hdim hspan f N).1 := by
      rw [map_sub]; linear_combination hrem
    rw [hEq]; exact add_mem hdiff (hN (taylorRemainder hdim hspan f N).2)
  exact ⟨F, hF_hom, hF_map, hsub⟩

/-- **Weighted Initial Form Transformation Law under `z' = z + r · u^a v^b`**:
When `a * α + b * β = 1` and `1 ≤ a + b`, the weighted initial form of `f` in the new parameters
`(u, v, z')` is obtained by substituting `X₂ ↦ X₂ - (residue S r) · X₀^a X₁^b`. -/
theorem weightedInitialForm_param_change_z [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z r : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) {a b : ℕ} (hab : 1 ≤ a + b)
    (hw : (a : ℚ) * α + (b : ℚ) * β = 1) (q : ℚ) {f : S} (hf : f ∈ weightedIdeal u v z α β q) :
    have hspan' : Ideal.span {u, v, z + r * u ^ a * v ^ b} = maximalIdeal S :=
      (span_param_change_z hab).trans hspan
    have hf' : f ∈ weightedIdeal u v (z + r * u ^ a * v ^ b) α β q :=
      (weightedIdeal_param_change_z (u := u) (v := v) (z := z) (r := r) (q := q) hw).symm ▸ hf
    weightedInitialForm hdim hspan' hα hβ q hf' =
      aeval ![X 0, X 1, X 2 - C (residue S r) * X 0 ^ a * X 1 ^ b]
        (weightedInitialForm hdim hspan hα hβ q hf) := by
  intro hspan' hf'
  obtain ⟨F, hF_hom, hF_map, hsub⟩ := eval_param_change_sub_mem hdim hspan hα hβ q hf
  let F' : MvPolynomial (Fin 3) S := aeval ![X 0, X 1, X 2 - C r * X 0 ^ a * X 1 ^ b] F
  have hF'_hom : IsWeightedHomogeneous3 α β q F' :=
    aeval_param_change_isWeightedHomogeneous hw r hF_hom
  have heval_eq : eval (paramTuple u v (z + r * u ^ a * v ^ b)) F' = eval (paramTuple u v z) F := by
    dsimp only [F']; rw [F.as_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [aeval_monomial, eval_monomial, algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_three, Fin.prod_univ_three]
    simp [paramTuple_zero, paramTuple_one, paramTuple_two]
  have hsub' : f - eval (paramTuple u v (z + r * u ^ a * v ^ b)) F' ∈
      weightedIdealGT u v (z + r * u ^ a * v ^ b) α β q := by
    rw [heval_eq, weightedIdealGT_param_change_z hw]; exact hsub
  rw [weightedInitialForm_eq_of_sub_mem hdim hspan' hα hβ q hf' hF'_hom hsub', ← hF_map]
  dsimp only [F']; rw [F.as_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [aeval_monomial, map_monomial, aeval_monomial, algebraMap_eq, algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_three, Fin.prod_univ_three]
  simp [map_mul, map_pow, map_sub]

/-- **Dissolving a Solvable Vertex**: if `weightedInitialForm f m = C c * (X₂ + λ X₀^a X₁^b)^m`
on the face `α X + β Y = 1` with `a * α + b * β = 1` and `1 ≤ a + b`, then shifting
`z' = z + (residueSection λ) · u^a v^b` transforms the weighted initial form to `C c * X₂^m`,
clearing ALL projected support points off the face `α X + β Y = 1`. -/
theorem dissolve_solvable_vertex [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) {a b m : ℕ} (hab : 1 ≤ a + b)
    (hw : (a : ℚ) * α + (b : ℚ) * β = 1) {f : S} (hf : f ∈ weightedIdeal u v z α β m)
    {c lam : ResidueField S}
    (hinit : weightedInitialForm hdim hspan hα hβ m hf =
      C c * (X 2 + C lam * X 0 ^ a * X 1 ^ b) ^ m) :
    let z' := z + residueSection S lam * u ^ a * v ^ b
    have hspan' : Ideal.span {u, v, z'} = maximalIdeal S := (span_param_change_z hab).trans hspan
    have hf' : f ∈ weightedIdeal u v z' α β m :=
      (weightedIdeal_param_change_z (u := u) (v := v) (z := z) (r := residueSection S lam)
        (q := (m : ℚ)) hw).symm ▸ hf
    weightedInitialForm hdim hspan' hα hβ m hf' = C c * X 2 ^ m ∧
      ∀ p ∈ polyhedronPoints hdim hspan' f m, 1 < p.1 * α + p.2 * β := by
  intro z' hspan' hf'
  have hwin : weightedInitialForm hdim hspan' hα hβ m hf' = C c * X 2 ^ m := by
    rw [weightedInitialForm_param_change_z hdim hspan hα hβ hab hw (m : ℚ) hf,
      hinit, residue_residueSection]
    simp only [map_mul, map_pow, map_add, aeval_C, algebraMap_eq, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  refine ⟨hwin, fun p hp ↦ ?_⟩
  obtain ⟨s, hs, hcs, rfl⟩ := hp
  have hge : 1 ≤ (projPoint m s).1 * α + (projPoint m s).2 * β :=
    (mem_weightedIdeal_iff_polyhedronPoints hdim hspan' hα hβ m f).mp hf' _ ⟨s, hs, hcs, rfl⟩
  refine lt_of_le_of_ne hge fun heq ↦ hcs ?_
  have hws : monomialWeight α β s = (m : ℚ) := by
    have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
    rw [monomialWeight_def]; dsimp only [projPoint] at heq ⊢
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div] at heq
    have h1 := (eq_div_iff hden.ne').mp heq
    linarith
  have hc := congrArg (fun q ↦ q.coeff s) hwin
  rw [coeff_weightedInitialForm] at hc
  simp only [hws, ↓reduceIte] at hc
  have hX2 : (C c * (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m).coeff s = 0 := by
    have hmon : C c * (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m =
        monomial (Finsupp.single 2 m) c := by
      simp [monomial_eq]
    rw [hmon, coeff_monomial]
    split_ifs with h
    · exfalso; have := congrArg (fun t : Fin 3 →₀ ℕ ↦ t 2) h; simp at this; omega
    · rfl
  exact hc.trans hX2

/-- **Strict Increase of `δ` on a Solvable Diagonal Vertex**: if `weightedInitialForm` at
`α = β = (a + b)⁻¹` is `C c * (X₂ + λ X₀^a X₁^b)^m`, then `deltaInv` strictly increases past
`a + b` after `z' = z + (residueSection λ) · u^a v^b`. -/
theorem deltaInv_lt_of_dissolve_solvable [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {a b m : ℕ} (hab : 1 ≤ a + b) {f : S}
    (hf : f ∈ weightedIdeal u v z ((a + b : ℚ)⁻¹) ((a + b : ℚ)⁻¹) m)
    {c lam : ResidueField S}
    (hinit : weightedInitialForm hdim hspan
      (inv_pos.mpr (by exact_mod_cast (by omega : 0 < a + b) : (0 : ℚ) < (a : ℚ) + (b : ℚ)))
      (inv_pos.mpr (by exact_mod_cast (by omega : 0 < a + b) : (0 : ℚ) < (a : ℚ) + (b : ℚ)))
      m hf =
      C c * (X 2 + C lam * X 0 ^ a * X 1 ^ b) ^ m) :
    let z' := z + residueSection S lam * u ^ a * v ^ b
    have hspan' : Ideal.span {u, v, z'} = maximalIdeal S := (span_param_change_z hab).trans hspan
    (((a + b : ℚ) : WithTop ℚ) < deltaInv hdim hspan' f m) := by
  intro z' hspan'
  have hd : (0 : ℚ) < (a : ℚ) + (b : ℚ) := by exact_mod_cast (by omega : 0 < a + b)
  have hinv : 0 < ((a : ℚ) + (b : ℚ))⁻¹ := inv_pos.mpr hd
  have hw : (a : ℚ) * ((a : ℚ) + (b : ℚ))⁻¹ + (b : ℚ) * ((a : ℚ) + (b : ℚ))⁻¹ = 1 := by
    rw [← add_mul, mul_inv_cancel₀ hd.ne']
  have hgt := (dissolve_solvable_vertex hdim hspan hinv hinv hab hw hf hinit).2
  cases hδ : deltaInv hdim hspan' f m with
  | top => exact WithTop.coe_lt_top _
  | coe q =>
    obtain ⟨p, hp, rfl⟩ := exists_min_sum_point hdim hspan' f m hδ
    rw [WithTop.coe_lt_coe]
    have h1 := hgt p hp
    rw [← add_mul, ← div_eq_mul_inv, one_lt_div hd] at h1
    exact h1

end SolvableVertex

end

end AlgebraicGeometry
