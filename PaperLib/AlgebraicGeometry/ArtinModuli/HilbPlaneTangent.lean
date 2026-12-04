module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Quotient
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs

import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.LinearCombination

/-!
# Tangent Space Bound at Plane Monomial Ideals

For an antitone height profile `d : ℕ → ℕ` supported below `r` with size `m = ∑ a < r, d a`, the
monomial ideal `staircaseIdeal K d hd` in `K[X₀, X₁]` has `m`-dimensional quotient and satisfies
`Module.finrank K (I →ₗ[K[X₀, X₁]] (K[X₀, X₁] ⧸ I)) ≤ 2 * m`, proved via outer-corner relations
`relationMap` and a telescoping `cycleObstructionMap` whose kernel lies in `range coordRelationMap`.

## Main declarations
- `planeDeg`, `planeMonom`, `monomialBox`, `staircaseIdeal`, `staircaseEvalMap`,
  `staircaseQuotEquiv`, `finrank_staircaseQuot`, `cornerSet`, `cornerCount`, `cornerX`, `cornerY`,
  `cornerGen`, `relationMap`, `homToKerRelation`, `coordRelationMap`, `cycleObstructionMap`,
  `shiftVal`, `preimageCoeff`, `finrank_hom_staircaseIdeal_le`, `nontrivial_staircaseQuot_unit`.
-/

@[expose] public section

namespace TauCeti.AlgebraicGeometry

universe u

/-! ### 1. Staircase Monomial Ideals and Tangent Space Bound `≤ 2 * m` -/

section StaircaseTangent

variable {K : Type u} [Field K]

/-- The exponent vector `(a, b) : Fin 2 →₀ ℕ` representing the monomial `X₀^a X₁^b`. -/
noncomputable def planeDeg (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

/-- The first coordinate of `planeDeg a b` is `a`. -/
@[simp] theorem planeDeg_apply_zero (a b : ℕ) : planeDeg a b 0 = a := by
  simp [planeDeg]

/-- The second coordinate of `planeDeg a b` is `b`. -/
@[simp] theorem planeDeg_apply_one (a b : ℕ) : planeDeg a b 1 = b := by
  simp [planeDeg]

/-- Every exponent vector `e : Fin 2 →₀ ℕ` equals `planeDeg (e 0) (e 1)`. -/
@[simp] theorem planeDeg_eq_self (e : Fin 2 →₀ ℕ) : planeDeg (e 0) (e 1) = e := by
  ext i
  fin_cases i <;> simp [planeDeg]

/-- `planeDeg` adds coordinatewise in `Fin 2 →₀ ℕ`. -/
theorem planeDeg_add (a₁ b₁ a₂ b₂ : ℕ) :
    planeDeg (a₁ + a₂) (b₁ + b₂) = planeDeg a₁ b₁ + planeDeg a₂ b₂ := by
  ext i
  fin_cases i <;> simp [planeDeg]

/-- `planeDeg` is injective in both coordinates. -/
theorem planeDeg_injective {a₁ b₁ a₂ b₂ : ℕ} (h : planeDeg a₁ b₁ = planeDeg a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
  have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
  simp only [planeDeg_apply_zero] at h0
  simp only [planeDeg_apply_one] at h1
  exact ⟨h0, h1⟩

variable (K) in
/-- The monomial `X₀^a * X₁^b` in `MvPolynomial (Fin 2) K`. -/
noncomputable def planeMonom (a b : ℕ) : MvPolynomial (Fin 2) K :=
  MvPolynomial.monomial (planeDeg a b) (1 : K)

variable (K) in
/-- Definitional expansion of `planeMonom K a b` as a single monomial with coefficient `1`. -/
theorem planeMonom_def (a b : ℕ) :
    planeMonom K a b = MvPolynomial.monomial (planeDeg a b) (1 : K) :=
  rfl

variable (K) in
/-- `planeMonom K a b` equals the product `X₀^a * X₁^b`. -/
theorem planeMonom_eq_X_pow (a b : ℕ) :
    planeMonom K a b = MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b := by
  rw [planeMonom, planeDeg, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul]

variable (K) in
/-- Multiplying two plane monomials adds their exponents coordinatewise. -/
theorem planeMonom_mul (a₁ b₁ a₂ b₂ : ℕ) :
    planeMonom K a₁ b₁ * planeMonom K a₂ b₂ = planeMonom K (a₁ + a₂) (b₁ + b₂) := by
  rw [planeMonom, planeMonom, planeMonom, MvPolynomial.monomial_mul_monomial, one_mul, planeDeg_add]

variable (K) in
/-- Coefficient of `planeMonom K a b` at `planeDeg a' b'` is `1` if `a = a' ∧ b = b'`, else `0`. -/
theorem coeff_planeMonom (a b a' b' : ℕ) :
    (planeMonom K a b).coeff (planeDeg a' b') =
      if a = a' ∧ b = b' then (1 : K) else 0 := by
  rw [planeMonom, MvPolynomial.coeff_monomial]
  by_cases h : planeDeg a b = planeDeg a' b'
  · have ⟨ha, hb⟩ := planeDeg_injective h
    simp [ha, hb]
  · have hne : ¬ (a = a' ∧ b = b') := fun ⟨ha, hb⟩ ↦ h (by rw [ha, hb])
    simp [h, hne]

/-- The Young diagram box set `{(a, b) | a < r ∧ b < d a}` for an antitone height profile `d`. -/
def monomialBox (d : ℕ → ℕ) (r : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range r) ×ˢ (Finset.range (d 0))).filter (fun xy ↦ xy.2 < d xy.1)

/-- For antitone `d` vanishing from `r` onward, `xy ∈ monomialBox d r` iff `xy.2 < d xy.1`. -/
theorem mem_monomialBox_iff {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) {xy : ℕ × ℕ} :
    xy ∈ monomialBox d r ↔ xy.2 < d xy.1 := by
  simp only [monomialBox, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hlt
  refine ⟨?_, lt_of_lt_of_le hlt (hd (Nat.zero_le xy.1))⟩
  by_contra hge
  push Not at hge
  rw [hr xy.1 hge] at hlt
  exact Nat.not_lt_zero _ hlt

/-- For antitone `d` vanishing from `r` onward, `(monomialBox d r).card = ∑ a < r, d a`. -/
theorem card_monomialBox {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ} (hr : ∀ a, r ≤ a → d a = 0) :
    (monomialBox d r).card = ∑ a ∈ Finset.range r, d a := by
  have hEq : monomialBox d r =
      (Finset.range r).biUnion (fun a ↦ (Finset.range (d a)).image (fun b ↦ (a, b))) := by
    ext ⟨a, b⟩
    simp only [mem_monomialBox_iff hd hr, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h
      have har : a < r := by
        by_contra hge
        push Not at hge
        rw [hr a hge] at h
        exact Nat.not_lt_zero _ h
      exact ⟨a, har, b, h, rfl, rfl⟩
    · rintro ⟨a', _, b', hb', rfl, rfl⟩
      exact hb'
  rw [hEq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_range]
  · intro a₁ _ a₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro xy h₁ h₂
    simp only [Finset.mem_image] at h₁ h₂
    rcases h₁ with ⟨_, _, rfl⟩
    rcases h₂ with ⟨_, _, hEq'⟩
    exact hne (Prod.mk.inj hEq').1.symm

variable (K) in
/-- The monomial ideal in `K[X₀, X₁]` consisting of polynomials whose coefficients vanish on
every box `(a, b)` with `b < d a`. -/
def staircaseIdeal (d : ℕ → ℕ) (hd : Antitone d) :
    Ideal (MvPolynomial (Fin 2) K) where
  carrier := {f | ∀ a b : ℕ, b < d a → f.coeff (planeDeg a b) = 0}
  zero_mem' _ _ _ := by simp
  add_mem' {f g} hf hg a b h := by
    simp [hf a b h, hg a b h]
  smul_mem' g {f} hf a b h := by
    change (g * f).coeff (planeDeg a b) = 0
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [Finset.mem_antidiagonal] at hpq
    have h0 : pq.2 0 ≤ a := by
      have := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) hpq
      simp only [Finsupp.add_apply, planeDeg_apply_zero] at this
      omega
    have h1 : pq.2 1 ≤ b := by
      have := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 1) hpq
      simp only [Finsupp.add_apply, planeDeg_apply_one] at this
      omega
    have hlt : pq.2 1 < d (pq.2 0) := lt_of_le_of_lt h1 (lt_of_lt_of_le h (hd h0))
    have hf2 : f.coeff pq.2 = 0 := by
      rw [← planeDeg_eq_self pq.2]
      exact hf (pq.2 0) (pq.2 1) hlt
    rw [hf2, mul_zero]

/-- A polynomial lies in `staircaseIdeal K d hd` iff its coefficients vanish on all `b < d a`. -/
@[grind =] theorem mem_staircaseIdeal_iff {d : ℕ → ℕ} (hd : Antitone d)
    (f : MvPolynomial (Fin 2) K) :
    f ∈ staircaseIdeal K d hd ↔ ∀ a b : ℕ, b < d a → f.coeff (planeDeg a b) = 0 :=
  Iff.rfl

/-- `planeMonom K a b` lies in `staircaseIdeal K d hd` iff `d a ≤ b`. -/
@[simp, grind =] theorem planeMonom_mem_staircaseIdeal_iff {d : ℕ → ℕ} (hd : Antitone d)
    (a b : ℕ) :
    planeMonom K a b ∈ staircaseIdeal K d hd ↔ d a ≤ b := by
  rw [mem_staircaseIdeal_iff]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have h0 := h a b hlt
    rw [coeff_planeMonom] at h0
    simp at h0
  · intro hle a' b' hlt
    rw [coeff_planeMonom]
    split_ifs with heq
    · rcases heq with ⟨rfl, rfl⟩
      omega
    · rfl

/-- Coefficient evaluation on the box set `monomialBox d r`, inducing a `K`-linear equivalence
`K[X₀, X₁] ⧸ staircaseIdeal K d hd ≃ₗ[K] (monomialBox d r → K)`. -/
noncomputable def staircaseEvalMap (d : ℕ → ℕ) (r : ℕ) :
    MvPolynomial (Fin 2) K →ₗ[K] (monomialBox d r → K) where
  toFun f xy := f.coeff (planeDeg xy.1.1 xy.1.2)
  map_add' f g := by ext xy; simp
  map_smul' c f := by ext xy; simp

/-- The kernel of `staircaseEvalMap d r` is `staircaseIdeal K d hd` restricted to `K`. -/
theorem ker_staircaseEvalMap {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ} (hr : ∀ a, r ≤ a → d a = 0) :
    LinearMap.ker (staircaseEvalMap (K := K) d r) =
      (staircaseIdeal K d hd).restrictScalars K := by
  ext f
  simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_staircaseIdeal_iff]
  constructor
  · intro h a b hlt
    have hmem : (a, b) ∈ monomialBox d r := (mem_monomialBox_iff hd hr).2 hlt
    exact congrFun h ⟨(a, b), hmem⟩
  · intro h
    ext ⟨⟨a, b⟩, hmem⟩
    exact h a b ((mem_monomialBox_iff hd hr).1 hmem)

/-- The box-evaluation map `staircaseEvalMap d r` is surjective. -/
theorem surjective_staircaseEvalMap {d : ℕ → ℕ} {r : ℕ} :
    Function.Surjective (staircaseEvalMap (K := K) d r) := by
  intro v
  refine ⟨∑ xy : monomialBox d r, v xy • planeMonom K xy.1.1 xy.1.2, ?_⟩
  ext ⟨⟨a, b⟩, hmem⟩
  simp only [staircaseEvalMap, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_smul, smul_eq_mul, coeff_planeMonom]
  rw [Finset.sum_eq_single ⟨(a, b), hmem⟩]
  · simp
  · intro xy _ hne
    have hnot : ¬ (xy.1.1 = a ∧ xy.1.2 = b) := by
      rintro ⟨h1, h2⟩
      apply hne
      ext <;> assumption
    simp [hnot]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- Canonical `K`-linear isomorphism
`K[X₀, X₁] ⧸ staircaseIdeal K d hd ≃ₗ[K] (monomialBox d r → K)`. -/
noncomputable def staircaseQuotEquiv {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) :
    (MvPolynomial (Fin 2) K ⧸ staircaseIdeal K d hd) ≃ₗ[K] (monomialBox d r → K) :=
  (Submodule.quotEquivOfEq _ _ (ker_staircaseEvalMap hd hr).symm).trans
    (LinearMap.quotKerEquivOfSurjective (staircaseEvalMap (K := K) d r) surjective_staircaseEvalMap)

/-- `staircaseQuotEquiv` sends the class of `f` to its `planeDeg` coefficients on the box. -/
@[simp] theorem staircaseQuotEquiv_mk {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) (f : MvPolynomial (Fin 2) K) (xy : monomialBox d r) :
    staircaseQuotEquiv hd hr (Ideal.Quotient.mk (staircaseIdeal K d hd) f) xy =
      f.coeff (planeDeg xy.1.1 xy.1.2) := rfl

/-- The `K`-dimension of `K[X₀, X₁] ⧸ staircaseIdeal K d hd` equals `(monomialBox d r).card`. -/
theorem finrank_staircaseQuot {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) :
    Module.finrank K (MvPolynomial (Fin 2) K ⧸ staircaseIdeal K d hd) =
      (monomialBox d r).card := by
  rw [(staircaseQuotEquiv (K := K) hd hr).finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- Action of `planeMonom K p q` in `staircaseQuotEquiv` coordinates shifts indices by `(p, q)`. -/
theorem staircaseQuotEquiv_smul_planeMonom {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) (p q : ℕ)
    (u : MvPolynomial (Fin 2) K ⧸ staircaseIdeal K d hd) (xy : monomialBox d r) :
    staircaseQuotEquiv hd hr (planeMonom K p q • u) xy =
      if p ≤ xy.1.1 ∧ q ≤ xy.1.2 then
        staircaseQuotEquiv hd hr u
          ⟨(xy.1.1 - p, xy.1.2 - q), (mem_monomialBox_iff hd hr).2 <|
            lt_of_le_of_lt (Nat.sub_le _ _)
              (lt_of_lt_of_le ((mem_monomialBox_iff hd hr).1 xy.2) (hd (Nat.sub_le _ _)))⟩
      else 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  have hsmul : planeMonom K p q • Ideal.Quotient.mk (staircaseIdeal K d hd) f =
      Ideal.Quotient.mk (staircaseIdeal K d hd) (planeMonom K p q * f) := rfl
  rw [hsmul, staircaseQuotEquiv_mk, planeMonom, MvPolynomial.coeff_monomial_mul']
  by_cases hpq : p ≤ xy.1.1 ∧ q ≤ xy.1.2
  · have hle : planeDeg p q ≤ planeDeg xy.1.1 xy.1.2 := by
      intro i
      fin_cases i <;> simp [hpq.1, hpq.2]
    have hsub : planeDeg xy.1.1 xy.1.2 - planeDeg p q = planeDeg (xy.1.1 - p) (xy.1.2 - q) := by
      ext i
      fin_cases i <;> simp
    rw [ite_eq_left hle, ite_eq_left hpq, one_mul, hsub]
    rfl
  · have hnle : ¬ planeDeg p q ≤ planeDeg xy.1.1 xy.1.2 := by
      intro hle
      exact hpq ⟨by simpa using hle 0, by simpa using hle 1⟩
    rw [ite_eq_right hnle, ite_eq_right hpq]

/-! #### Outer corners, generator-relation equivalence, and explicit preimage -/

section OuterCorners

/-- The finite set of `x`-coordinates of outer corners of the staircase `d`: `0`, together with
`a + 1` for every `a < r` where `d (a + 1) < d a`. -/
def cornerSet (d : ℕ → ℕ) (r : ℕ) : Finset ℕ :=
  insert 0 (((Finset.range r).filter (fun a ↦ d (a + 1) < d a)).image (· + 1))

private lemma mem_cornerSet_zero (d : ℕ → ℕ) (r : ℕ) : 0 ∈ cornerSet d r :=
  Finset.mem_insert_self 0 _

private lemma mem_cornerSet_le {d : ℕ → ℕ} {r x : ℕ} (hx : x ∈ cornerSet d r) : x ≤ r := by
  simp only [cornerSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range] at hx
  rcases hx with rfl | ⟨a, ⟨har, _⟩, rfl⟩
  · exact Nat.zero_le r
  · omega

private lemma exists_mem_cornerSet_pos {d : ℕ → ℕ} {r : ℕ} (hr : ∀ a, r ≤ a → d a = 0)
    (hr_pos : ∀ a < r, 0 < d a) (hr0 : 0 < r) :
    r ∈ cornerSet d r := by
  simp only [cornerSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range]
  right
  refine ⟨r - 1, ⟨by omega, ?_⟩, by omega⟩
  rw [Nat.sub_add_cancel hr0, hr r le_rfl]
  exact hr_pos (r - 1) (by omega)

/-- `cornerCount d r` is `s` where `s + 1 = (cornerSet d r).card`. -/
def cornerCount (d : ℕ → ℕ) (r : ℕ) : ℕ := (cornerSet d r).card - 1

/-- `cornerCount d r + 1` equals the cardinality of the nonempty finite set `cornerSet d r`. -/
theorem cornerCount_add_one (d : ℕ → ℕ) (r : ℕ) :
    cornerCount d r + 1 = (cornerSet d r).card := by
  have h0 : 0 ∈ cornerSet d r := mem_cornerSet_zero d r
  have hcard : 0 < (cornerSet d r).card := Finset.card_pos.2 ⟨0, h0⟩
  dsimp only [cornerCount]
  omega

/-- Strictly increasing enumeration `a : Fin (s + 1) → ℕ` of the outer-corner `x`-coordinates. -/
noncomputable def cornerX (d : ℕ → ℕ) (r : ℕ) : Fin (cornerCount d r + 1) ↪o ℕ :=
  (cornerSet d r).orderEmbOfFin (cornerCount_add_one d r).symm

/-- Heights `b i = d (a i)` at the outer corners. -/
noncomputable def cornerY (d : ℕ → ℕ) (r : ℕ) (i : Fin (cornerCount d r + 1)) : ℕ :=
  d (cornerX d r i)

private lemma cornerX_mem (d : ℕ → ℕ) (r : ℕ) (i : Fin (cornerCount d r + 1)) :
    cornerX d r i ∈ cornerSet d r :=
  Finset.orderEmbOfFin_mem (cornerSet d r) (cornerCount_add_one d r).symm i

private lemma cornerX_zero (d : ℕ → ℕ) (r : ℕ) : cornerX d r 0 = 0 := by
  have hmem : 0 ∈ Set.range (cornerX d r) := by
    rw [cornerX, Finset.range_orderEmbOfFin]
    exact mem_cornerSet_zero d r
  rcases hmem with ⟨i, hi⟩
  have hle : cornerX d r 0 ≤ cornerX d r i := (cornerX d r).monotone (Fin.zero_le i)
  omega

private lemma cornerX_last {d : ℕ → ℕ} {r : ℕ} (hr : ∀ a, r ≤ a → d a = 0)
    (hr_pos : ∀ a < r, 0 < d a) (hr0 : 0 < r) :
    cornerX d r (Fin.last _) = r := by
  have hmem : r ∈ Set.range (cornerX d r) := by
    rw [cornerX, Finset.range_orderEmbOfFin]
    exact exists_mem_cornerSet_pos hr hr_pos hr0
  rcases hmem with ⟨i, hi⟩
  have hle1 : r ≤ cornerX d r (Fin.last _) :=
    calc r = cornerX d r i := hi.symm
      _ ≤ cornerX d r (Fin.last _) := (cornerX d r).monotone (Fin.le_last i)
  have hle2 : cornerX d r (Fin.last _) ≤ r :=
    mem_cornerSet_le (cornerX_mem d r _)
  omega

private lemma cornerY_last {d : ℕ → ℕ} {r : ℕ} (hr : ∀ a, r ≤ a → d a = 0)
    (hr_pos : ∀ a < r, 0 < d a) (hr0 : 0 < r) :
    cornerY d r (Fin.last _) = 0 := by
  rw [cornerY, cornerX_last hr hr_pos hr0, hr r le_rfl]

private lemma d_eq_cornerY_of_between {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (i : Fin (cornerCount d r)) {x : ℕ}
    (hx1 : cornerX d r i.castSucc ≤ x) (hx2 : x < cornerX d r i.succ) :
    d x = cornerY d r i.castSucc := by
  have hle : d x ≤ d (cornerX d r i.castSucc) := hd hx1
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have hex : ∃ y, cornerX d r i.castSucc ≤ y ∧ y < x ∧ d (y + 1) < d y := by
    suffices ∀ n, cornerX d r i.castSucc + n ≤ x →
        d (cornerX d r i.castSucc + n) < d (cornerX d r i.castSucc) →
        ∃ y, cornerX d r i.castSucc ≤ y ∧
          y < cornerX d r i.castSucc + n ∧ d (y + 1) < d y by
      obtain ⟨y, hy1, hy2, hyd⟩ := this (x - cornerX d r i.castSucc)
        (by omega) (by rwa [Nat.add_sub_cancel' hx1])
      exact ⟨y, hy1, by omega, hyd⟩
    intro n
    induction n with
    | zero => intro _ h; simp at h
    | succ n ih =>
      intro hle' hlt'
      by_cases hstep : d (cornerX d r i.castSucc + n + 1) < d (cornerX d r i.castSucc + n)
      · exact ⟨cornerX d r i.castSucc + n, by omega, by omega, hstep⟩
      · have hge : d (cornerX d r i.castSucc + n) ≤ d (cornerX d r i.castSucc + n + 1) :=
          Nat.le_of_not_lt hstep
        obtain ⟨y, hy1, hy2, hyd⟩ := ih (by omega) (lt_of_le_of_lt hge hlt')
        exact ⟨y, hy1, by omega, hyd⟩
  obtain ⟨y, hy1, hy2, hyd⟩ := hex
  have hyr : y < r := lt_of_lt_of_le (lt_trans hy2 hx2)
    (mem_cornerSet_le (cornerX_mem d r _))
  have hy_mem : y + 1 ∈ Set.range (cornerX d r) := by
    rw [cornerX, Finset.range_orderEmbOfFin]
    simp only [Finset.mem_coe, cornerSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range]
    exact Or.inr ⟨y, ⟨hyr, hyd⟩, rfl⟩
  rcases hy_mem with ⟨j, hj⟩
  have hij1 : i.castSucc < j := (cornerX d r).lt_iff_lt.1 (by omega)
  have hij2 : j < i.succ := (cornerX d r).lt_iff_lt.1 (by omega)
  exact absurd (Fin.lt_def.1 hij1) (by
    have := Fin.lt_def.1 hij2
    simp only [Fin.val_castSucc, Fin.val_succ] at *
    omega)

private lemma cornerY_strictAnti {d : ℕ → ℕ} (hd : Antitone d) (r : ℕ) :
    StrictAnti (cornerY d r) := by
  refine Fin.strictAnti_iff_succ_lt.2 fun i ↦ ?_
  have hmem := cornerX_mem d r i.succ
  have hpos : 0 < cornerX d r i.succ := by
    have h0 := cornerX_zero d r
    have hlt := (cornerX d r).strictMono (Fin.succ_pos i)
    omega
  simp only [cornerSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range] at hmem
  rcases hmem with hzero | ⟨y, ⟨_, hyd⟩, hyEq⟩
  · omega
  · have hy1 : cornerX d r i.castSucc ≤ y := by
      have hlt := (cornerX d r).strictMono i.castSucc_lt_succ
      omega
    have hy2 : y < cornerX d r i.succ := by omega
    have hdy := d_eq_cornerY_of_between hd i hy1 hy2
    rw [cornerY, ← hyEq]
    exact lt_of_lt_of_eq hyd hdy

variable (K) in
/-- The `s + 1` outer-corner generators `g_i = X₀^{a_i} X₁^{b_i}` of `staircaseIdeal K d hd`. -/
noncomputable def cornerGen (d : ℕ → ℕ) (r : ℕ)
    (i : Fin (cornerCount d r + 1)) : MvPolynomial (Fin 2) K :=
  planeMonom K (cornerX d r i) (cornerY d r i)

/-- Every outer-corner generator `cornerGen K d r i` belongs to `staircaseIdeal K d hd`. -/
theorem cornerGen_mem {d : ℕ → ℕ} (hd : Antitone d) (r : ℕ)
    (i : Fin (cornerCount d r + 1)) :
    cornerGen K d r i ∈ staircaseIdeal K d hd :=
  (planeMonom_mem_staircaseIdeal_iff hd _ _).2 le_rfl

private lemma exists_corner_le {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) (hr_pos : ∀ a < r, 0 < d a) (hr0 : 0 < r)
    {x y : ℕ} (hxy : d x ≤ y) :
    ∃ i : Fin (cornerCount d r + 1), cornerX d r i ≤ x ∧ cornerY d r i ≤ y := by
  by_cases hxr : r ≤ x
  · exact ⟨Fin.last _, by rw [cornerX_last hr hr_pos hr0]; exact hxr,
      by rw [cornerY_last hr hr_pos hr0]; exact Nat.zero_le y⟩
  · push Not at hxr
    have hne : (Finset.univ.filter (fun i : Fin (cornerCount d r + 1) ↦
        cornerX d r i ≤ x)).Nonempty :=
      ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [cornerX_zero]; exact Nat.zero_le x⟩⟩
    let i := (Finset.univ.filter (fun i : Fin (cornerCount d r + 1) ↦
      cornerX d r i ≤ x)).max' hne
    have hi_le : cornerX d r i ≤ x := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
    have hi_ne_last : i ≠ Fin.last _ := by
      intro hlast
      rw [hlast, cornerX_last hr hr_pos hr0] at hi_le
      omega
    let i' : Fin (cornerCount d r) := ⟨i.val, by
      have := i.isLt
      have : i.val ≠ cornerCount d r := fun h ↦ hi_ne_last (Fin.ext h)
      omega⟩
    have hi_eq : i'.castSucc = i := Fin.ext rfl
    have hlt_succ : x < cornerX d r i'.succ := by
      by_contra hge
      push Not at hge
      have hmem : i'.succ ∈ Finset.univ.filter (fun j : Fin (cornerCount d r + 1) ↦
          cornerX d r j ≤ x) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩
      have hle_max := Finset.le_max' _ i'.succ hmem
      have : i'.succ.val ≤ i.val := Fin.le_iff_val_le_val.1 hle_max
      simp [i'] at this
    have hdx : d x = cornerY d r i := by
      rw [← hi_eq]
      exact d_eq_cornerY_of_between hd i' (hi_eq ▸ hi_le) hlt_succ
    exact ⟨i, hi_le, hdx ▸ hxy⟩

/-- The relation operator `Ψ : Q^{s+1} →ₗ[K] Q^s` sending `h` to
`i ↦ X₀^{a_{i+1} - a_i} h_i - X₁^{b_i - b_{i+1}} h_{i+1}`. -/
noncomputable def relationMap {d : ℕ → ℕ} (hd : Antitone d) (r : ℕ) :
    (Fin (cornerCount d r + 1) → (MvPolynomial (Fin 2) K ⧸ staircaseIdeal K d hd)) →ₗ[K]
      (Fin (cornerCount d r) → (MvPolynomial (Fin 2) K ⧸ staircaseIdeal K d hd)) where
  toFun h i :=
    planeMonom K (cornerX d r i.succ - cornerX d r i.castSucc) 0 • h i.castSucc -
    planeMonom K 0 (cornerY d r i.castSucc - cornerY d r i.succ) • h i.succ
  map_add' h₁ h₂ := by
    ext i
    simp [smul_add, sub_add_sub_comm]
  map_smul' c h := by
    ext i
    simp [smul_sub, smul_comm c]

/-- Evaluating a `K[X₀, X₁]`-linear map `I → Q` on the `s + 1` outer-corner generators yields an
injective `K`-linear map into `ker (relationMap ...)`. -/
noncomputable def homToKerRelation {d : ℕ → ℕ} (hd : Antitone d) (r : ℕ) :
    (staircaseIdeal K d hd →ₗ[MvPolynomial (Fin 2) K]
      (MvPolynomial (Fin 2) K ⧸ staircaseIdeal K d hd)) →ₗ[K]
    LinearMap.ker (relationMap (K := K) hd r) where
  toFun φ := ⟨fun i ↦ φ ⟨cornerGen K d r i, cornerGen_mem hd r i⟩, by
    rw [LinearMap.mem_ker]
    ext i
    simp only [relationMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, sub_eq_zero]
    rw [← map_smul, ← map_smul]
    congr 1
    apply Subtype.ext
    change planeMonom K (cornerX d r i.succ - cornerX d r i.castSucc) 0 *
        cornerGen K d r i.castSucc =
      planeMonom K 0 (cornerY d r i.castSucc - cornerY d r i.succ) *
        cornerGen K d r i.succ
    have hx := le_of_lt ((cornerX d r).strictMono i.castSucc_lt_succ)
    have hy := le_of_lt (cornerY_strictAnti hd r i.castSucc_lt_succ)
    rw [cornerGen, cornerGen, planeMonom_mul, planeMonom_mul,
      Nat.sub_add_cancel hx, zero_add, zero_add, Nat.sub_add_cancel hy]⟩
  map_add' φ₁ φ₂ := by ext i; rfl
  map_smul' c φ := by ext i; rfl

/-- For positive support bound `r` with `d > 0` on `< r`, `homToKerRelation` is injective. -/
theorem homToKerRelation_injective {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) (hr_pos : ∀ a < r, 0 < d a) (hr0 : 0 < r) :
    Function.Injective (homToKerRelation (K := K) hd r) := by
  intro φ₁ φ₂ hEq
  have hgen : ∀ i, φ₁ ⟨cornerGen K d r i, cornerGen_mem hd r i⟩ =
      φ₂ ⟨cornerGen K d r i, cornerGen_mem hd r i⟩ := fun i ↦
    congrFun (congrArg Subtype.val hEq) i
  have hmon : ∀ a b (h : planeMonom K a b ∈ staircaseIdeal K d hd),
      φ₁ ⟨planeMonom K a b, h⟩ = φ₂ ⟨planeMonom K a b, h⟩ := by
    intro a b h
    obtain ⟨i, ha, hb⟩ := exists_corner_le hd hr hr_pos hr0
      ((planeMonom_mem_staircaseIdeal_iff hd a b).1 h)
    have hfac : planeMonom K a b =
        planeMonom K (a - cornerX d r i) (b - cornerY d r i) * cornerGen K d r i := by
      rw [cornerGen, planeMonom_mul, Nat.sub_add_cancel ha, Nat.sub_add_cancel hb]
    have hsub : (⟨planeMonom K a b, h⟩ : staircaseIdeal K d hd) =
        planeMonom K (a - cornerX d r i) (b - cornerY d r i) •
          ⟨cornerGen K d r i, cornerGen_mem hd r i⟩ :=
      Subtype.ext hfac
    rw [hsub, map_smul, map_smul, hgen i]
  ext ⟨f, hf⟩
  have hf_sum : f = ∑ e ∈ f.support,
      MvPolynomial.C (f.coeff e) * planeMonom K (e 0) (e 1) := by
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [planeMonom, planeDeg_eq_self, MvPolynomial.C_mul_monomial, mul_one]
  have hmem_e : ∀ e ∈ f.support, planeMonom K (e 0) (e 1) ∈ staircaseIdeal K d hd := by
    intro e he
    rw [planeMonom_mem_staircaseIdeal_iff]
    by_contra hlt
    push Not at hlt
    have h0 := hf (e 0) (e 1) hlt
    rw [planeDeg_eq_self] at h0
    exact (MvPolynomial.mem_support_iff.1 he) h0
  have hsub_f : (⟨f, hf⟩ : staircaseIdeal K d hd) =
      ∑ e ∈ f.support.attach,
        (MvPolynomial.C (f.coeff e.1) : MvPolynomial (Fin 2) K) •
          (⟨planeMonom K (e.1 0) (e.1 1), hmem_e e.1 e.2⟩ : staircaseIdeal K d hd) := by
    apply Subtype.ext
    dsimp only
    rw [Submodule.coe_sum]
    conv_lhs => rw [hf_sum]
    simpa [Finset.sum_attach] using
      (Finset.sum_attach f.support
        (fun e ↦ MvPolynomial.C (f.coeff e) * planeMonom K (e 0) (e 1))).symm
  rw [hsub_f, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [map_smul, map_smul, hmon (e.1 0) (e.1 1) (hmem_e e.1 e.2)]

/-- Transport of `relationMap` to coordinate functions `monomialBox d r → K`. -/
noncomputable def coordRelationMap {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) :
    (Fin (cornerCount d r + 1) → (monomialBox d r → K)) →ₗ[K]
      (Fin (cornerCount d r) → (monomialBox d r → K)) :=
  (LinearEquiv.piCongrRight fun _ ↦ staircaseQuotEquiv (K := K) hd hr).toLinearMap ∘ₗ
    relationMap hd r ∘ₗ
    (LinearEquiv.piCongrRight fun _ ↦ (staircaseQuotEquiv (K := K) hd hr).symm).toLinearMap

private lemma coordRelationMap_apply {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0)
    (h : Fin (cornerCount d r + 1) → (monomialBox d r → K))
    (i : Fin (cornerCount d r)) (xy : monomialBox d r) :
    coordRelationMap hd hr h i xy =
      (if cornerX d r i.succ - cornerX d r i.castSucc ≤ xy.1.1 then
        h i.castSucc ⟨(xy.1.1 - (cornerX d r i.succ - cornerX d r i.castSucc),
          xy.1.2), (mem_monomialBox_iff hd hr).2 <|
            lt_of_lt_of_le ((mem_monomialBox_iff (xy := xy.1) hd hr).1 xy.2) (hd (Nat.sub_le _ _))⟩
      else 0) -
      (if cornerY d r i.castSucc - cornerY d r i.succ ≤ xy.1.2 then
        h i.succ ⟨(xy.1.1,
          xy.1.2 - (cornerY d r i.castSucc - cornerY d r i.succ)),
          (mem_monomialBox_iff hd hr).2 <|
            lt_of_le_of_lt (Nat.sub_le _ _) ((mem_monomialBox_iff (xy := xy.1) hd hr).1 xy.2)⟩
      else 0) := by
  simp only [coordRelationMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.piCongrRight_apply, relationMap, LinearMap.coe_mk, AddHom.coe_mk, map_sub,
    Pi.sub_apply]
  rw [staircaseQuotEquiv_smul_planeMonom, staircaseQuotEquiv_smul_planeMonom]
  simp only [Nat.zero_le, and_true, true_and, Nat.sub_zero, LinearEquiv.apply_symm_apply]

/-- The reflected point `(a_{i+1} - x - 1, b_i - y - 1)` below an inner corner lies in the box. -/
theorem inner_corner_mem_monomialBox {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) (i : Fin (cornerCount d r)) {x y : ℕ}
    (hx : x < cornerX d r i.succ) (hy : y < cornerY d r i.castSucc) :
    (cornerX d r i.succ - x - 1, cornerY d r i.castSucc - y - 1) ∈ monomialBox d r := by
  rw [mem_monomialBox_iff hd hr]
  have ha_lt : cornerX d r i.castSucc < cornerX d r i.succ :=
    (cornerX d r).strictMono i.castSucc_lt_succ
  have hd_inner : d (cornerX d r i.succ - 1) = cornerY d r i.castSucc :=
    d_eq_cornerY_of_between hd i (by omega) (by omega)
  have hle_d : cornerY d r i.castSucc ≤ d (cornerX d r i.succ - x - 1) := by
    rw [← hd_inner]
    exact hd (by omega)
  dsimp only
  omega

/-- The cycle-sum obstruction map `Φ : (Fin s → (B → K)) →ₗ[K] (B → K)` whose kernel is contained
in `range coordRelationMap`. -/
noncomputable def cycleObstructionMap {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) :
    (Fin (cornerCount d r) → (monomialBox d r → K)) →ₗ[K] (monomialBox d r → K) where
  toFun w xy := ∑ i : Fin (cornerCount d r),
    if h : xy.1.1 < cornerX d r i.succ ∧ xy.1.2 < cornerY d r i.castSucc then
      w i ⟨(cornerX d r i.succ - xy.1.1 - 1, cornerY d r i.castSucc - xy.1.2 - 1),
        inner_corner_mem_monomialBox hd hr i h.1 h.2⟩
    else 0
  map_add' w₁ w₂ := by
    ext xy
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  map_smul' c w := by
    ext xy
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp

/-- Value of `w i` at shifted degree `(u, v) ∈ ℤ × ℤ`, or `0` if outside `monomialBox d r`. -/
noncomputable def shiftVal (d : ℕ → ℕ) (r : ℕ)
    (w : Fin (cornerCount d r) → (monomialBox d r → K)) (u v : ℤ)
    (i : Fin (cornerCount d r)) : K :=
  if h : 0 ≤ (cornerX d r i.succ : ℤ) + u ∧
      0 ≤ (cornerY d r i.castSucc : ℤ) + v ∧
      (((cornerX d r i.succ : ℤ) + u).toNat,
        ((cornerY d r i.castSucc : ℤ) + v).toNat) ∈ monomialBox d r then
    w i ⟨_, h.2.2⟩
  else 0

/-- Explicit 2-case closed-form preimage coefficient at shift `(u, v)` and corner index `k`. -/
noncomputable def preimageCoeff (d : ℕ → ℕ) (r : ℕ)
    (w : Fin (cornerCount d r) → (monomialBox d r → K)) (u v : ℤ)
    (k : Fin (cornerCount d r + 1)) : K :=
  if 0 ≤ u then
    ∑ j ∈ Finset.univ.filter (fun j : Fin (cornerCount d r) ↦ k.val ≤ j.val),
      shiftVal d r w u v j
  else
    - ∑ j ∈ Finset.univ.filter (fun j : Fin (cornerCount d r) ↦ j.val < k.val),
      shiftVal d r w u v j

private lemma shiftVal_eq_zero_of_lt_zero_x {d : ℕ → ℕ} {r : ℕ}
    (w : Fin (cornerCount d r) → (monomialBox d r → K)) {u v : ℤ} {j : Fin (cornerCount d r)}
    (h : (cornerX d r j.succ : ℤ) + u < 0) :
    shiftVal d r w u v j = 0 := by
  rw [shiftVal, dite_eq_right fun hc ↦ by omega]

private lemma shiftVal_eq_zero_of_lt_zero_y {d : ℕ → ℕ} {r : ℕ}
    (w : Fin (cornerCount d r) → (monomialBox d r → K)) {u v : ℤ} {j : Fin (cornerCount d r)}
    (h : (cornerY d r j.castSucc : ℤ) + v < 0) :
    shiftVal d r w u v j = 0 := by
  rw [shiftVal, dite_eq_right fun hc ↦ by omega]

private lemma sum_shiftVal_eq_zero_of_ker {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0)
    {w : Fin (cornerCount d r) → (monomialBox d r → K)}
    (hw : w ∈ LinearMap.ker (cycleObstructionMap hd hr))
    {u v : ℤ} (hu : u < 0) (hv : v < 0)
    {i₀ : Fin (cornerCount d r)}
    (hi₀x : 0 ≤ (cornerX d r i₀.succ : ℤ) + u)
    (hi₀y : 0 ≤ (cornerY d r i₀.castSucc : ℤ) + v) :
    ∑ j : Fin (cornerCount d r), shiftVal d r w u v j = 0 := by
  let x : ℕ := (-u - 1).toNat
  let y : ℕ := (-v - 1).toNat
  have hux : u = -((x : ℤ) + 1) := by omega
  have hvy : v = -((y : ℤ) + 1) := by omega
  have hx_lt : x < cornerX d r i₀.succ := by omega
  have hy_lt : y < cornerY d r i₀.castSucc := by omega
  have hxy_mem : (x, y) ∈ monomialBox d r := by
    rw [mem_monomialBox_iff hd hr]
    by_cases hle : cornerX d r i₀.castSucc ≤ x
    · rwa [d_eq_cornerY_of_between hd i₀ hle hx_lt]
    · push Not at hle
      exact lt_of_lt_of_le hy_lt (hd (le_of_lt hle))
  have hker := congrFun (LinearMap.mem_ker.1 hw) ⟨(x, y), hxy_mem⟩
  simp only [cycleObstructionMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hker
  rw [← hker]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : x < cornerX d r j.succ ∧ y < cornerY d r j.castSucc
  · rw [dite_eq_left hj, shiftVal]
    have h1 : 0 ≤ (cornerX d r j.succ : ℤ) + u := by omega
    have h2 : 0 ≤ (cornerY d r j.castSucc : ℤ) + v := by omega
    have hEq1 : ((cornerX d r j.succ : ℤ) + u).toNat = cornerX d r j.succ - x - 1 := by omega
    have hEq2 : ((cornerY d r j.castSucc : ℤ) + v).toNat = cornerY d r j.castSucc - y - 1 := by
      omega
    have h3 : (((cornerX d r j.succ : ℤ) + u).toNat,
        ((cornerY d r j.castSucc : ℤ) + v).toNat) ∈ monomialBox d r := by
      rw [hEq1, hEq2]
      exact inner_corner_mem_monomialBox hd hr j hj.1 hj.2
    rw [dite_eq_left ⟨h1, h2, h3⟩]
    congr 1
    exact Subtype.ext (Prod.ext hEq1 hEq2)
  · rw [dite_eq_right hj, shiftVal, dite_eq_right fun hc ↦ hj ⟨by omega, by omega⟩]

/-- The kernel of `cycleObstructionMap` is contained in the range of `coordRelationMap`. -/
theorem ker_cycleObstructionMap_le_range {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) :
    LinearMap.ker (cycleObstructionMap (K := K) hd hr) ≤
      LinearMap.range (coordRelationMap hd hr) := by
  intro w hw
  let h : Fin (cornerCount d r + 1) → (monomialBox d r → K) := fun k xy ↦
    preimageCoeff d r w
      ((xy.1.1 : ℤ) - (cornerX d r k : ℤ))
      ((xy.1.2 : ℤ) - (cornerY d r k : ℤ)) k
  refine ⟨h, ?_⟩
  ext i xy
  rw [coordRelationMap_apply hd hr]
  let u : ℤ := (xy.1.1 : ℤ) - (cornerX d r i.succ : ℤ)
  let v : ℤ := (xy.1.2 : ℤ) - (cornerY d r i.castSucc : ℤ)
  have hx_lt : cornerX d r i.castSucc < cornerX d r i.succ :=
    (cornerX d r).strictMono i.castSucc_lt_succ
  have hy_lt : cornerY d r i.succ < cornerY d r i.castSucc :=
    cornerY_strictAnti hd r i.castSucc_lt_succ
  have hshift_i : shiftVal d r w u v i = w i xy := by
    rw [shiftVal]
    have h1 : 0 ≤ (cornerX d r i.succ : ℤ) + u := by omega
    have h2 : 0 ≤ (cornerY d r i.castSucc : ℤ) + v := by omega
    have hEq1 : ((cornerX d r i.succ : ℤ) + u).toNat = xy.1.1 := by omega
    have hEq2 : ((cornerY d r i.castSucc : ℤ) + v).toNat = xy.1.2 := by omega
    have h3 : (((cornerX d r i.succ : ℤ) + u).toNat,
        ((cornerY d r i.castSucc : ℤ) + v).toNat) ∈ monomialBox d r := by
      rw [hEq1, hEq2]; exact xy.2
    rw [dite_eq_left ⟨h1, h2, h3⟩]
    congr 1
    exact Subtype.ext (Prod.ext hEq1 hEq2)
  have hL : (if cornerX d r i.succ - cornerX d r i.castSucc ≤ xy.1.1 then
        h i.castSucc ⟨(xy.1.1 - (cornerX d r i.succ - cornerX d r i.castSucc),
          xy.1.2), (mem_monomialBox_iff hd hr).2 <|
            lt_of_lt_of_le ((mem_monomialBox_iff (xy := xy.1) hd hr).1 xy.2)
              (hd (Nat.sub_le _ _))⟩
      else 0) =
      if 0 ≤ (cornerX d r i.castSucc : ℤ) + u then
        preimageCoeff d r w u v i.castSucc
      else 0 := by
    by_cases hp : cornerX d r i.succ - cornerX d r i.castSucc ≤ xy.1.1
    · have hp' : 0 ≤ (cornerX d r i.castSucc : ℤ) + u := by omega
      rw [ite_eq_left hp, ite_eq_left hp']
      dsimp only [h]
      congr 1
      omega
    · have hp' : ¬ 0 ≤ (cornerX d r i.castSucc : ℤ) + u := by omega
      rw [ite_eq_right hp, ite_eq_right hp']
  have hR : (if cornerY d r i.castSucc - cornerY d r i.succ ≤ xy.1.2 then
        h i.succ ⟨(xy.1.1,
          xy.1.2 - (cornerY d r i.castSucc - cornerY d r i.succ)),
          (mem_monomialBox_iff hd hr).2 <|
            lt_of_le_of_lt (Nat.sub_le _ _) ((mem_monomialBox_iff (xy := xy.1) hd hr).1 xy.2)⟩
      else 0) =
      if 0 ≤ (cornerY d r i.succ : ℤ) + v then
        preimageCoeff d r w u v i.succ
      else 0 := by
    by_cases hq : cornerY d r i.castSucc - cornerY d r i.succ ≤ xy.1.2
    · have hq' : 0 ≤ (cornerY d r i.succ : ℤ) + v := by omega
      rw [ite_eq_left hq, ite_eq_left hq']
      dsimp only [h]
      congr 1
      omega
    · have hq' : ¬ 0 ≤ (cornerY d r i.succ : ℤ) + v := by omega
      rw [ite_eq_right hq, ite_eq_right hq']
  rw [hL, hR, ← hshift_i]
  by_cases hu : 0 ≤ u
  · have hposL : 0 ≤ (cornerX d r i.castSucc : ℤ) + u := by omega
    rw [ite_eq_left hposL]
    simp only [preimageCoeff, ite_eq_left hu, Fin.val_castSucc, Fin.val_succ]
    by_cases hposR : 0 ≤ (cornerY d r i.succ : ℤ) + v
    · rw [ite_eq_left hposR]
      have hsplit : Finset.univ.filter (fun j : Fin (cornerCount d r) ↦ i.val ≤ j.val) =
          insert i (Finset.univ.filter (fun j : Fin (cornerCount d r) ↦ i.val + 1 ≤ j.val)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      rw [hsplit, Finset.sum_insert]
      · ring
      · simp
    · rw [ite_eq_right hposR, sub_zero]
      rw [Finset.sum_eq_single i]
      · intro j hj hne
        have hlt : i.val < j.val := by
          have := (Finset.mem_filter.1 hj).2
          have : j.val ≠ i.val := fun h ↦ hne (Fin.ext h)
          omega
        have hle_y : cornerY d r j.castSucc ≤ cornerY d r i.succ := by
          by_cases heq : j.castSucc = i.succ
          · rw [heq]
          · exact le_of_lt (cornerY_strictAnti hd r (by
              rw [Fin.lt_def]
              simp only [Fin.val_castSucc, Fin.val_succ]
              have : j.val ≠ i.val + 1 := fun h ↦ heq (Fin.ext h)
              omega))
        exact shiftVal_eq_zero_of_lt_zero_y w (by omega)
      · intro hnot
        exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩) hnot
  · simp only [preimageCoeff, ite_eq_right hu, Fin.val_castSucc, Fin.val_succ]
    have hsplit_lt : Finset.univ.filter (fun j : Fin (cornerCount d r) ↦ j.val < i.val + 1) =
        insert i (Finset.univ.filter (fun j : Fin (cornerCount d r) ↦ j.val < i.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hzero_left : (cornerX d r i.castSucc : ℤ) + u < 0 →
        ∑ j ∈ Finset.univ.filter (fun j : Fin (cornerCount d r) ↦ j.val < i.val),
          shiftVal d r w u v j = 0 := by
      intro hneg
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hlt : j.val < i.val := (Finset.mem_filter.1 hj).2
      have hle_x : cornerX d r j.succ ≤ cornerX d r i.castSucc :=
        (cornerX d r).monotone (by
          rw [Fin.le_def]; simp only [Fin.val_succ, Fin.val_castSucc]; omega)
      exact shiftVal_eq_zero_of_lt_zero_x w (by omega)
    have hzero_right : (cornerY d r i.succ : ℤ) + v < 0 →
        ∑ j ∈ Finset.univ.filter (fun j : Fin (cornerCount d r) ↦ i.val < j.val),
          shiftVal d r w u v j = 0 := by
      intro hneg
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hlt : i.val < j.val := (Finset.mem_filter.1 hj).2
      have hle_y : cornerY d r j.castSucc ≤ cornerY d r i.succ := by
        by_cases heq : j.castSucc = i.succ
        · rw [heq]
        · exact le_of_lt (cornerY_strictAnti hd r (by
            rw [Fin.lt_def]
            simp only [Fin.val_castSucc, Fin.val_succ]
            have : j.val ≠ i.val + 1 := fun h ↦ heq (Fin.ext h)
            omega))
      exact shiftVal_eq_zero_of_lt_zero_y w (by omega)
    have htotal : (cornerY d r i.succ : ℤ) + v < 0 →
        ∑ j ∈ Finset.univ.filter (fun j : Fin (cornerCount d r) ↦ j.val < i.val),
            shiftVal d r w u v j +
          shiftVal d r w u v i +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (cornerCount d r) ↦ i.val < j.val),
            shiftVal d r w u v j = 0 := by
      intro hneg
      have hv : v < 0 := by omega
      have hsum := sum_shiftVal_eq_zero_of_ker hd hr hw (u := u) (v := v) (i₀ := i)
        (by omega) hv (by omega) (by omega)
      have hpart : (Finset.univ : Finset (Fin (cornerCount d r))) =
          Finset.univ.filter (fun j : Fin (cornerCount d r) ↦ j.val < i.val) ∪
          ({i} ∪ Finset.univ.filter (fun j : Fin (cornerCount d r) ↦ i.val < j.val)) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
          Finset.mem_singleton, Fin.ext_iff, true_iff]
        omega
      rw [hpart, Finset.sum_union, Finset.sum_union, Finset.sum_singleton] at hsum
      · linear_combination hsum
      · simp only [Finset.disjoint_singleton_left, Finset.mem_filter, Finset.mem_univ,
          true_and, lt_self_iff_false, not_false_eq_true]
      · rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton, Fin.ext_iff] at hj1 hj2
        omega
    by_cases hposL : 0 ≤ (cornerX d r i.castSucc : ℤ) + u <;>
      by_cases hposR : 0 ≤ (cornerY d r i.succ : ℤ) + v
    · rw [ite_eq_left hposL, ite_eq_left hposR, hsplit_lt, Finset.sum_insert (by simp)]
      ring
    · rw [ite_eq_left hposL, ite_eq_right hposR, sub_zero]
      have htot := htotal (by omega)
      have hzr := hzero_right (by omega)
      linear_combination -htot + hzr
    · rw [ite_eq_right hposL, ite_eq_left hposR, zero_sub, neg_neg, hsplit_lt,
        Finset.sum_insert (by simp), hzero_left (by omega), add_zero]
    · rw [ite_eq_right hposL, ite_eq_right hposR, sub_self]
      have htot := htotal (by omega)
      have hzl := hzero_left (by omega)
      have hzr := hzero_right (by omega)
      linear_combination -htot + hzl + hzr

/-- **Main combinatorial tangent space bound**: for every staircase monomial ideal `I_λ` of
colength `m` in `K[X₀, X₁]` over any field `K`,
`Module.finrank K (I_λ →ₗ[K[X₀, X₁]] (K[X₀, X₁] ⧸ I_λ)) ≤ 2 * m`. -/
theorem finrank_hom_staircaseIdeal_le {d : ℕ → ℕ} (hd : Antitone d) {r : ℕ}
    (hr : ∀ a, r ≤ a → d a = 0) :
    Module.finrank K (staircaseIdeal K d hd →ₗ[MvPolynomial (Fin 2) K]
      (MvPolynomial (Fin 2) K ⧸ staircaseIdeal K d hd)) ≤
      2 * (monomialBox d r).card := by
  let r₀ : ℕ := ((Finset.range r).filter (fun a ↦ 0 < d a)).card
  have hfilt : (Finset.range r).filter (fun a ↦ 0 < d a) = Finset.range r₀ := by
    have hsub : ∀ a b, b ∈ (Finset.range r).filter (fun a ↦ 0 < d a) → a ≤ b →
        a ∈ (Finset.range r).filter (fun a ↦ 0 < d a) := by
      intro a b hb hab
      simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢
      exact ⟨lt_of_le_of_lt hab hb.1, lt_of_lt_of_le hb.2 (hd hab)⟩
    ext a
    simp only [Finset.mem_range]
    constructor
    · intro ha
      have hlt : Finset.range (a + 1) ⊆ (Finset.range r).filter (fun x ↦ 0 < d x) := by
        intro x hx
        exact hsub x a ha (Nat.lt_succ_iff.1 (Finset.mem_range.1 hx))
      have hcard := Finset.card_le_card hlt
      rw [Finset.card_range] at hcard
      exact Nat.lt_of_succ_le hcard
    · intro ha
      by_contra hnot
      have hle : (Finset.range r).filter (fun x ↦ 0 < d x) ⊆ Finset.range a := by
        intro x hx
        rw [Finset.mem_range]
        by_contra hge
        push Not at hge
        exact hnot (hsub a x hx hge)
      have hcard := Finset.card_le_card hle
      rw [Finset.card_range] at hcard
      exact not_lt_of_ge hcard ha
  have hr₀ : ∀ a, r₀ ≤ a → d a = 0 := by
    intro a ha
    by_cases har : r ≤ a
    · exact hr a har
    · push Not at har
      by_contra hne
      have hmem : a ∈ (Finset.range r).filter (fun x ↦ 0 < d x) :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 har, Nat.pos_of_ne_zero hne⟩
      rw [hfilt, Finset.mem_range] at hmem
      omega
  have hr₀_pos : ∀ a < r₀, 0 < d a := by
    intro a ha
    have hmem : a ∈ (Finset.range r).filter (fun x ↦ 0 < d x) := by
      rw [hfilt]; exact Finset.mem_range.2 ha
    exact (Finset.mem_filter.1 hmem).2
  have hbox_eq : monomialBox d r = monomialBox d r₀ := by
    ext xy
    rw [mem_monomialBox_iff hd hr, mem_monomialBox_iff hd hr₀]
  rw [hbox_eq]
  by_cases hr₀0 : r₀ = 0
  · have hbot : staircaseIdeal K d hd = ⊤ := by
      rw [eq_top_iff]
      intro f _ a b hlt
      rw [hr₀ a (by omega)] at hlt
      exact absurd hlt (Nat.not_lt_zero _)
    have hsub : Subsingleton (MvPolynomial (Fin 2) K ⧸ staircaseIdeal K d hd) := by
      rw [hbot]; infer_instance
    have : Subsingleton (staircaseIdeal K d hd →ₗ[MvPolynomial (Fin 2) K]
        (MvPolynomial (Fin 2) K ⧸ staircaseIdeal K d hd)) :=
      ⟨fun f g ↦ by ext x; exact hsub.elim _ _⟩
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _
  · have hr₀_gt : 0 < r₀ := Nat.pos_of_ne_zero hr₀0
    let s := cornerCount d r₀
    let m := (monomialBox d r₀).card
    let eDom := LinearEquiv.piCongrRight fun _ : Fin (s + 1) ↦
      staircaseQuotEquiv (K := K) hd hr₀
    let eCod := LinearEquiv.piCongrRight fun _ : Fin s ↦
      staircaseQuotEquiv (K := K) hd hr₀
    let eKer : LinearMap.ker (relationMap (K := K) hd r₀) ≃ₗ[K]
        LinearMap.ker (coordRelationMap (K := K) hd hr₀) :=
      LinearEquiv.ofBijective
        ((eDom.toLinearMap.domRestrict _).codRestrict _ fun x ↦ by
          simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, LinearEquiv.coe_toLinearMap]
          change eCod (relationMap hd r₀ (eDom.symm (eDom x.1))) = 0
          rw [eDom.symm_apply_apply, LinearMap.mem_ker.1 x.2, map_zero])
        ⟨fun x y hxy ↦ Subtype.ext (eDom.injective (congrArg Subtype.val hxy)),
         fun ⟨y, hy⟩ ↦ ⟨⟨eDom.symm y, by
            rw [LinearMap.mem_ker]
            exact eCod.injective (by
              rw [map_zero]
              exact LinearMap.mem_ker.1 hy)⟩,
          Subtype.ext (eDom.apply_symm_apply y)⟩⟩
    have hle1 : Module.finrank K (staircaseIdeal K d hd →ₗ[MvPolynomial (Fin 2) K]
        (MvPolynomial (Fin 2) K ⧸ staircaseIdeal K d hd)) ≤
        Module.finrank K (LinearMap.ker (coordRelationMap (K := K) hd hr₀)) :=
      LinearMap.finrank_le_finrank_of_injective
        (f := eKer.toLinearMap ∘ₗ homToKerRelation (K := K) hd r₀)
        (eKer.injective.comp (homToKerRelation_injective hd hr₀ hr₀_pos hr₀_gt))
    have hrn1 := LinearMap.finrank_range_add_finrank_ker (coordRelationMap (K := K) hd hr₀)
    have hrn2 := LinearMap.finrank_range_add_finrank_ker (cycleObstructionMap (K := K) hd hr₀)
    have hdom1 : Module.finrank K (Fin (s + 1) → (monomialBox d r₀ → K)) = (s + 1) * m := by
      rw [Module.finrank_pi_fintype]
      simp [Fintype.card_coe, m]
    have hdom2 : Module.finrank K (Fin s → (monomialBox d r₀ → K)) = s * m := by
      rw [Module.finrank_pi_fintype]
      simp [Fintype.card_coe, m]
    have hcod2 : Module.finrank K (LinearMap.range (cycleObstructionMap (K := K) hd hr₀)) ≤ m := by
      calc Module.finrank K (LinearMap.range (cycleObstructionMap (K := K) hd hr₀))
          ≤ Module.finrank K (monomialBox d r₀ → K) := Submodule.finrank_le _
        _ = m := by simp [Fintype.card_coe, m]
    have hle_range : Module.finrank K (LinearMap.ker (cycleObstructionMap (K := K) hd hr₀)) ≤
        Module.finrank K (LinearMap.range (coordRelationMap (K := K) hd hr₀)) :=
      Submodule.finrank_mono (ker_cycleObstructionMap_le_range hd hr₀)
    rw [hdom1] at hrn1
    rw [hdom2] at hrn2
    have hstep : Module.finrank K (LinearMap.ker (coordRelationMap (K := K) hd hr₀)) ≤ 2 * m := by
      have hmul : (s + 1) * m = s * m + m := by ring
      omega
    exact le_trans hle1 hstep

end OuterCorners

end StaircaseTangent

/-- Non-vacuity witness: for `d₀ 0 = 1`, `d₀ (a + 1) = 0`, `X₀` lies in `staircaseIdeal K d₀ hd₀`,
`1` does not, and the quotient over any field `K` is nontrivial of dimension `1`. -/
theorem nontrivial_staircaseQuot_unit (K : Type u) [Field K] :
    ∃ (d₀ : ℕ → ℕ) (hd₀ : Antitone d₀),
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ∈ staircaseIdeal K d₀ hd₀ ∧
      (1 : MvPolynomial (Fin 2) K) ∉ staircaseIdeal K d₀ hd₀ ∧
      Nontrivial (MvPolynomial (Fin 2) K ⧸ staircaseIdeal K d₀ hd₀) ∧
      Module.finrank K (MvPolynomial (Fin 2) K ⧸ staircaseIdeal K d₀ hd₀) = 1 := by
  let d₀ : ℕ → ℕ := fun a ↦ if a = 0 then 1 else 0
  have hd₀ : Antitone d₀ := fun a b hab ↦ by dsimp only [d₀]; split_ifs <;> omega
  have hr : ∀ a, 1 ≤ a → d₀ a = 0 := fun a ha ↦ ite_eq_right (by omega)
  have h1 : (1 : MvPolynomial (Fin 2) K) ∉ staircaseIdeal K d₀ hd₀ := by
    simpa [planeMonom_eq_X_pow, d₀] using
      mt (planeMonom_mem_staircaseIdeal_iff (K := K) hd₀ 0 0).1 (by simp [d₀])
  refine ⟨d₀, hd₀, ?_, h1, ⟨⟨0, 1, fun h ↦ h1 (Ideal.Quotient.eq_zero_iff_mem.1 h.symm)⟩⟩, ?_⟩
  · simpa [planeMonom_eq_X_pow, d₀] using
      (planeMonom_mem_staircaseIdeal_iff (K := K) hd₀ 1 0).2 (by simp [d₀])
  · rw [finrank_staircaseQuot hd₀ hr, card_monomialBox hd₀ hr]; simp [d₀]

end TauCeti.AlgebraicGeometry
