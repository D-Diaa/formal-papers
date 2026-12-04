module

public import PaperLib.GroupTheory.Profinite.TorsionWord
public import Mathlib.Algebra.Category.Grp.FiniteGrp
public import Mathlib.Algebra.Group.Shrink
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Algebra.Group.ULift
import Mathlib.GroupTheory.Index

/-!
# Twisted Splitting Ratios of Finite Groups and Class Suprema

This module develops quantitative twisted splitting ratios for automorphisms of finite groups
and establishes the sharp base-case bounds for class suprema over all finite groups and over
finite solvable groups, proved under standard Lean axioms:

1. **Finite splitting ratios (`Group.splittingRatio`)**:
   the proportion $|X_{n,\varphi}(G)| / |G|$ of $\varphi$-twisted $n$-th power solutions in a
   finite group $G$ (`Group.twistedSolutionSet`), positivity, unit bounds, exact triviality
   characterizations at `n = 0` and `n = 1`, isomorphism invariance, quotient monotonicity,
   multiplicativity on binary products (`MulEquiv.prodCongr`), and inversion invariance
   (`Group.splittingRatio_inv_eq`).
2. **Class suprema (`Group.classSplittingRatioSup`)**:
   the predicates `Group.allFiniteGroups` and `Group.solvableFiniteGroups` on `FiniteGrp.{u}`,
   the supremum `Group.classSplittingRatioSup C n` over nontrivial pairs $(G, \varphi)$ with
   $G \in \mathcal{C}$ and $\varphi^n = 1$, monotonicity, `ULift`/`Shrink` universe transfer,
   and isomorphism invariance.
3. **Exact base-case values (`c₀ = 0`, `c₁ = 1 / 2`, Manning's theorem `c₂ = 3 / 4`)**:
   exact evaluations `c₀ = 0` (`Group.classSplittingRatioSup_zero`), `c₁ = 1 / 2` witnessed by
   `Multiplicative (ZMod 2)`, and Manning's 1906 bound
   `Group.splittingRatio_two_le_three_fourths_of_ne_one` yielding `c₂ = 3 / 4` for both all finite
   groups and finite solvable groups via the dihedral witness `DihedralGroup 4`, alongside
   concrete witnesses on `Multiplicative (ZMod 3)`.

## Main declarations

* `Group.splittingRatio`, `Group.splittingRatio_def`, `Group.splittingRatio_pos`,
  `Group.splittingRatio_nonneg`, `Group.splittingRatio_le_one`, `Group.splittingRatio_eq_one_iff`,
  `Group.splittingRatio_lt_one_iff`, `Group.splittingRatio_zero`, `Group.splittingRatio_one`,
  `Group.splittingRatio_id`, `Group.splittingRatio_congr`, `Group.splittingRatio_mulAutCongr`,
  `Group.splittingRatio_le_of_surjective`.
* `Group.twistedSolutionSet_mulEquiv_prod`, `Group.splittingRatio_prodCongr`,
  `Group.mem_twistedSolutionSet_inv_iff`, `Group.ncard_twistedSolutionSet_inv_eq`,
  `Group.splittingRatio_inv_eq`.
* `Group.allFiniteGroups`, `Group.allFiniteGroups_def`, `Group.allFiniteGroups_apply`,
  `Group.solvableFiniteGroups`, `Group.solvableFiniteGroups_def`,
  `Group.solvableFiniteGroups_apply`, `Group.classSplittingRatioSup`,
  `Group.classSplittingRatioSup_def`, `Group.classSplittingRatioSup_nonneg`,
  `Group.classSplittingRatioSup_le_one`, `Group.splittingRatio_le_classSplittingRatioSup`,
  `Group.splittingRatio_le_classSplittingRatioSup_of_mulEquiv`,
  `Group.splittingRatio_le_classSplittingRatioSup_ulift`,
  `Group.splittingRatio_le_classSplittingRatioSup_shrink`, `Group.classSplittingRatioSup_mono`,
  `Group.classSplittingRatioSup_solvable_le_all`, `Group.classSplittingRatioSup_eq_of_mulEquiv`,
  `Group.classSplittingRatioSup_eq_of_isIso`.
* `Group.classSplittingRatioSup_zero`, `Group.splittingRatio_one_le_half`,
  `Group.splittingRatio_multiplicative_zmod_two_one`, `Group.classSplittingRatioSup_all_one`,
  `Group.classSplittingRatioSup_solvable_one`.
* `Group.splittingRatio_two_le_three_fourths_of_ne_one`,
  `Group.splittingRatio_dihedralFour_id_two`, `Group.classSplittingRatioSup_all_two`,
  `Group.classSplittingRatioSup_solvable_two`,
  `Group.splittingRatio_multiplicative_zmod_three_one`,
  `Group.splittingRatio_multiplicative_zmod_three_inv`,
  `Group.one_div_three_le_classSplittingRatioSup_all_two`,
  `Group.one_div_three_le_classSplittingRatioSup_solvable_two`.
-/

public section

universe u v

namespace Group

/-! ### 1. Finite Splitting Ratios and Algebraic Invariance -/

section SplittingRatio

/-- The **$\varphi$-twisted $n$-th splitting ratio** $|X_{n,\varphi}(G)| / |G|$ of a group $G$
(returning $0$ when $G$ is infinite) with respect to an automorphism $\varphi \in \mathrm{Aut}(G)$.
-/
noncomputable def splittingRatio (G : Type*) [Group G] (φ : MulAut G) (n : ℕ) : ℝ :=
  ((twistedSolutionSet G φ.toMonoidHom n).ncard : ℝ) / (Nat.card G : ℝ)

/-- Definitional expansion of `Group.splittingRatio`. -/
theorem splittingRatio_def (G : Type*) [Group G] (φ : MulAut G) (n : ℕ) :
    splittingRatio G φ n =
      ((twistedSolutionSet G φ.toMonoidHom n).ncard : ℝ) / (Nat.card G : ℝ) := by rfl

/-- In any finite group $G$, the splitting ratio is strictly positive since
$1 \in X_{n,\varphi}(G)$. -/
theorem splittingRatio_pos {G : Type*} [Group G] [Finite G] (φ : MulAut G) (n : ℕ) :
    0 < splittingRatio G φ n := by
  rw [splittingRatio_def]
  have hnum : 0 < (twistedSolutionSet G φ.toMonoidHom n).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨1, one_mem_twistedSolutionSet n⟩
  exact div_pos (Nat.cast_pos.mpr hnum) (Nat.cast_pos.mpr Nat.card_pos)

/-- Every splitting ratio is nonnegative. -/
theorem splittingRatio_nonneg {G : Type*} [Group G] (φ : MulAut G) (n : ℕ) :
    0 ≤ splittingRatio G φ n := by
  rw [splittingRatio_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Every splitting ratio is at most `1` in any finite group. -/
theorem splittingRatio_le_one {G : Type*} [Group G] [Finite G] (φ : MulAut G) (n : ℕ) :
    splittingRatio G φ n ≤ 1 := by
  rw [splittingRatio_def]
  have hden : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  refine (div_le_one hden).mpr ?_
  exact_mod_cast (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite Set.univ)).trans_eq
    (Set.ncard_univ G)

/-- For a finite group `G`, `splittingRatio G φ n = 1` if and only if every element of `G` belongs
to `Group.twistedSolutionSet G φ.toMonoidHom n`. -/
theorem splittingRatio_eq_one_iff {G : Type*} [Group G] [Finite G] (φ : MulAut G) (n : ℕ) :
    splittingRatio G φ n = 1 ↔ twistedSolutionSet G φ.toMonoidHom n = Set.univ := by
  rw [splittingRatio_def]
  have hden : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [div_eq_one_iff_eq hden.ne']
  constructor
  · intro hcard
    have hnat : (twistedSolutionSet G φ.toMonoidHom n).ncard = Nat.card G := by
      exact_mod_cast hcard
    exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      (by rw [Set.ncard_univ G, hnat]) (Set.toFinite Set.univ)
  · intro huniv
    rw [huniv, Set.ncard_univ G]

/-- For a finite group `G`, `splittingRatio G φ n < 1` if and only if
`Group.twistedSolutionSet G φ.toMonoidHom n` is a proper subset of `G`. -/
theorem splittingRatio_lt_one_iff {G : Type*} [Group G] [Finite G] (φ : MulAut G) (n : ℕ) :
    splittingRatio G φ n < 1 ↔ twistedSolutionSet G φ.toMonoidHom n ≠ Set.univ :=
  (splittingRatio_le_one φ n).lt_iff_ne.trans (not_congr (splittingRatio_eq_one_iff φ n))

/-- At exponent `0`, every finite group has splitting ratio `1`. -/
@[simp]
theorem splittingRatio_zero (G : Type*) [Group G] [Finite G] (φ : MulAut G) :
    splittingRatio G φ 0 = 1 :=
  (splittingRatio_eq_one_iff φ 0).mpr twistedSolutionSet_zero

/-- At exponent `1`, `splittingRatio G φ 1` equals `(Nat.card G : ℝ)⁻¹`. -/
@[simp]
theorem splittingRatio_one (G : Type*) [Group G] (φ : MulAut G) :
    splittingRatio G φ 1 = (Nat.card G : ℝ)⁻¹ := by
  rw [splittingRatio_def, twistedSolutionSet_one, Set.ncard_singleton, Nat.cast_one, one_div]

/-- For the identity automorphism `1 : MulAut G`, the splitting ratio reduces to
`Monoid.exponentType G n / Nat.card G`. -/
theorem splittingRatio_id (G : Type*) [Group G] (n : ℕ) :
    splittingRatio G 1 n = (Monoid.exponentType G n : ℝ) / (Nat.card G : ℝ) := by
  have hid : (1 : MulAut G).toMonoidHom = MonoidHom.id G := rfl
  rw [splittingRatio_def, hid, twistedSolutionSet_id, Monoid.exponentType_def,
    Nat.card_coe_set_eq]

/-- Equivariant group isomorphisms preserve `Group.splittingRatio`. -/
theorem splittingRatio_congr {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {φ : MulAut G} {ψ : MulAut H} (h : ∀ x, e (φ x) = ψ (e x)) (n : ℕ) :
    splittingRatio G φ n = splittingRatio H ψ n := by
  rw [splittingRatio_def, splittingRatio_def,
    ncard_twistedSolutionSet_congr e (φ := φ.toMonoidHom) (ψ := ψ.toMonoidHom) h n,
    Nat.card_congr e.toEquiv]

/-- Transporting an automorphism along `MulAut.congr e` preserves `Group.splittingRatio`. -/
theorem splittingRatio_mulAutCongr {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (φ : MulAut G) (n : ℕ) :
    splittingRatio G φ n = splittingRatio H (MulAut.congr e φ) n :=
  splittingRatio_congr e (fun x ↦ by simp [MulAut.congr_apply]) n

/-- Surjective equivariant homomorphisms from a finite group cannot decrease
`Group.splittingRatio`. -/
theorem splittingRatio_le_of_surjective {G H : Type*} [Group G] [Finite G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) {φ : MulAut G} {ψ : MulAut H}
    (h : ∀ y, f (φ y) = ψ (f y)) (n : ℕ) :
    splittingRatio G φ n ≤ splittingRatio H ψ n :=
  ncard_twistedSolutionSet_le_quotient f hf h n

/-- `Group.twistedSolutionSet` on a binary product under `MulEquiv.prodCongr φ ψ` is the product
of the coordinate twisted solution sets. -/
theorem twistedSolutionSet_mulEquiv_prod {G H : Type*} [Group G] [Group H]
    (φ : MulAut G) (ψ : MulAut H) (n : ℕ) :
    twistedSolutionSet (G × H) (MulEquiv.prodCongr φ ψ : MulAut (G × H)).toMonoidHom n =
      twistedSolutionSet G φ.toMonoidHom n ×ˢ twistedSolutionSet H ψ.toMonoidHom n := by
  have hhom : (MulEquiv.prodCongr φ ψ : MulAut (G × H)).toMonoidHom =
      φ.toMonoidHom.prodMap ψ.toMonoidHom := by
    ext x <;> rfl
  rw [hhom, twistedSolutionSet_prod]

/-- Splitting ratio is multiplicative on binary direct products under `MulEquiv.prodCongr`. -/
theorem splittingRatio_prodCongr {G H : Type*} [Group G] [Group H]
    (φ : MulAut G) (ψ : MulAut H) (n : ℕ) :
    splittingRatio (G × H) (MulEquiv.prodCongr φ ψ) n =
      splittingRatio G φ n * splittingRatio H ψ n := by
  rw [splittingRatio_def, twistedSolutionSet_mulEquiv_prod, Set.ncard_prod, Nat.card_prod,
    Nat.cast_mul, Nat.cast_mul, splittingRatio_def, splittingRatio_def, mul_div_mul_comm]

private lemma pow_iterate_inv_aut {G : Type*} [Group G] (φ : MulAut G) :
    ∀ (n : ℕ) (x : G), (φ ^ n) ((φ⁻¹.toMonoidHom^[n]) x) = x
  | 0, _ => rfl
  | k + 1, x => by
    rw [pow_succ', MulAut.mul_apply, Function.iterate_succ_apply, pow_iterate_inv_aut φ k,
      MulEquiv.coe_toMonoidHom, MulAut.apply_inv_self]

private lemma twistedPowProd_inv_aut {G : Type*} [Group G] (φ : MulAut G) :
    ∀ (n : ℕ) (x : G),
      twistedPowProd φ.toMonoidHom n (φ x⁻¹) = (φ ^ n) (twistedPowProd φ⁻¹.toMonoidHom n x)⁻¹
  | 0, _ => by simp
  | n + 1, x => by
    have hstep : (φ ^ (n + 1)) ((φ⁻¹.toMonoidHom^[n]) x)⁻¹ = φ x⁻¹ := by
      rw [map_inv, pow_succ', MulAut.mul_apply, pow_iterate_inv_aut, map_inv]
    rw [twistedPowProd_succ', twistedPowProd_inv_aut φ n x, twistedPowProd_succ, mul_inv_rev,
      map_mul, hstep, MulEquiv.coe_toMonoidHom, ← MulAut.mul_apply, ← pow_succ']

/-- `x` solves the `φ⁻¹`-twisted `n`-th power equation iff `φ x⁻¹` solves the `φ`-twisted `n`-th
power equation. -/
theorem mem_twistedSolutionSet_inv_iff {G : Type*} [Group G] (φ : MulAut G) (n : ℕ) (x : G) :
    x ∈ twistedSolutionSet G φ⁻¹.toMonoidHom n ↔
      φ x⁻¹ ∈ twistedSolutionSet G φ.toMonoidHom n := by
  rw [mem_twistedSolutionSet_iff, mem_twistedSolutionSet_iff, twistedPowProd_inv_aut]
  constructor
  · intro hx
    rw [hx, inv_one, map_one]
  · intro hx
    have h1 : (twistedPowProd φ⁻¹.toMonoidHom n x)⁻¹ = 1 :=
      (φ ^ n).injective (hx.trans (map_one (φ ^ n)).symm)
    exact inv_eq_one.mp h1

/-- Inverting an automorphism preserves the cardinality `Set.ncard` of
`Group.twistedSolutionSet`. -/
theorem ncard_twistedSolutionSet_inv_eq {G : Type*} [Group G] (φ : MulAut G) (n : ℕ) :
    (twistedSolutionSet G φ⁻¹.toMonoidHom n).ncard =
      (twistedSolutionSet G φ.toMonoidHom n).ncard := by
  refine Set.ncard_congr'
    { toFun := fun ⟨x, hx⟩ ↦ ⟨φ x⁻¹, (mem_twistedSolutionSet_inv_iff φ n x).mp hx⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨(φ⁻¹ y)⁻¹, (mem_twistedSolutionSet_inv_iff φ n (φ⁻¹ y)⁻¹).mpr <| by
        simpa [inv_inv, MulAut.apply_inv_self] using hy⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by simp) }

/-- Inverting an automorphism leaves `Group.splittingRatio` unchanged:
`splittingRatio G φ⁻¹ n = splittingRatio G φ n`. -/
theorem splittingRatio_inv_eq {G : Type*} [Group G] (φ : MulAut G) (n : ℕ) :
    splittingRatio G φ⁻¹ n = splittingRatio G φ n := by
  rw [splittingRatio_def, splittingRatio_def, ncard_twistedSolutionSet_inv_eq]

end SplittingRatio

/-! ### 2. Finite Group Classes and Class Splitting Ratio Suprema -/

section ClassSup

/-- The class of all finite groups in universe `u`. -/
def allFiniteGroups : FiniteGrp.{u} → Prop := fun _ ↦ True

/-- Definitional expansion of `Group.allFiniteGroups`. -/
theorem allFiniteGroups_def : allFiniteGroups.{u} = fun _ : FiniteGrp.{u} ↦ True := by rfl

/-- Every finite group belongs to `Group.allFiniteGroups`. -/
@[simp, grind =]
theorem allFiniteGroups_apply (G : FiniteGrp.{u}) : allFiniteGroups G ↔ True := by rfl

/-- The class of finite solvable groups in universe `u`. -/
def solvableFiniteGroups : FiniteGrp.{u} → Prop := fun G ↦ Group.IsSolvable G

/-- Definitional expansion of `Group.solvableFiniteGroups`. -/
theorem solvableFiniteGroups_def :
    solvableFiniteGroups.{u} = fun G : FiniteGrp.{u} ↦ Group.IsSolvable G := by rfl

/-- Membership in `Group.solvableFiniteGroups` is `Group.IsSolvable`. -/
@[simp, grind =]
theorem solvableFiniteGroups_apply (G : FiniteGrp.{u}) :
    solvableFiniteGroups G ↔ Group.IsSolvable G := by rfl

/-- The class splitting ratio supremum $c_n(\mathcal{C})$: the supremum of
`splittingRatio G φ n` over all finite groups $G \in \mathcal{C}$ and automorphisms $\varphi$ with
$\varphi^n = 1$ and $\mathrm{splittingRatio}(G, \varphi, n) \ne 1$ (returning $0$ when empty). -/
noncomputable def classSplittingRatioSup (C : FiniteGrp.{u} → Prop) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ G : FiniteGrp.{u}, C G ∧ ∃ φ : MulAut G,
    φ ^ n = 1 ∧ splittingRatio G φ n ≠ 1 ∧ r = splittingRatio G φ n}

/-- Definitional expansion of `Group.classSplittingRatioSup`. -/
theorem classSplittingRatioSup_def (C : FiniteGrp.{u} → Prop) (n : ℕ) :
    classSplittingRatioSup C n =
      sSup {r : ℝ | ∃ G : FiniteGrp.{u}, C G ∧ ∃ φ : MulAut G,
        φ ^ n = 1 ∧ splittingRatio G φ n ≠ 1 ∧ r = splittingRatio G φ n} := by rfl

/-- `Group.classSplittingRatioSup` is always nonnegative. -/
theorem classSplittingRatioSup_nonneg (C : FiniteGrp.{u} → Prop) (n : ℕ) :
    0 ≤ classSplittingRatioSup C n := by
  rw [classSplittingRatioSup_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨G, -, φ, -, -, rfl⟩
  exact splittingRatio_nonneg φ n

/-- `Group.classSplittingRatioSup` is always at most `1`. -/
theorem classSplittingRatioSup_le_one (C : FiniteGrp.{u} → Prop) (n : ℕ) :
    classSplittingRatioSup C n ≤ 1 := by
  rw [classSplittingRatioSup_def]
  refine Real.sSup_le ?_ zero_le_one
  rintro r ⟨G, -, φ, -, -, rfl⟩
  exact splittingRatio_le_one φ n

private lemma bddAbove_classSplittingRatioSet (C : FiniteGrp.{u} → Prop) (n : ℕ) :
    BddAbove {r : ℝ | ∃ G : FiniteGrp.{u}, C G ∧ ∃ φ : MulAut G,
      φ ^ n = 1 ∧ splittingRatio G φ n ≠ 1 ∧ r = splittingRatio G φ n} :=
  ⟨1, by rintro r ⟨G, -, φ, -, -, rfl⟩; exact splittingRatio_le_one φ n⟩

/-- Any nontrivial pair `(G, φ)` with `C G`, `φ ^ n = 1`, and `splittingRatio G φ n ≠ 1` lies
below `Group.classSplittingRatioSup C n`. -/
theorem splittingRatio_le_classSplittingRatioSup {C : FiniteGrp.{u} → Prop} {G : FiniteGrp.{u}}
    (hG : C G) {φ : MulAut G} {n : ℕ} (hφ : φ ^ n = 1) (hne : splittingRatio G φ n ≠ 1) :
    splittingRatio G φ n ≤ classSplittingRatioSup C n :=
  le_csSup (bddAbove_classSplittingRatioSet C n) ⟨G, hG, φ, hφ, hne, rfl⟩

/-- Transport a splitting ratio upper bound from any group `G` isomorphic to `H ∈ C`. -/
theorem splittingRatio_le_classSplittingRatioSup_of_mulEquiv {C : FiniteGrp.{u} → Prop}
    {G : Type*} [Group G] {H : FiniteGrp.{u}} (e : G ≃* H) (hH : C H)
    {φ : MulAut G} {n : ℕ} (hφ : φ ^ n = 1) (hne : splittingRatio G φ n ≠ 1) :
    splittingRatio G φ n ≤ classSplittingRatioSup C n := by
  let ψ : MulAut H := MulAut.congr e φ
  have hψ : ψ ^ n = 1 := by rw [← map_pow, hφ, map_one]
  have heq : splittingRatio G φ n = splittingRatio H ψ n := splittingRatio_mulAutCongr e φ n
  rw [heq]
  exact splittingRatio_le_classSplittingRatioSup hH hψ (heq ▸ hne)

/-- Transfer a splitting ratio bound for `G : Type 0` into `classSplittingRatioSup C n` via
`ULift.{u} G`. -/
theorem splittingRatio_le_classSplittingRatioSup_ulift {C : FiniteGrp.{u} → Prop}
    {G : Type} [Group G] [Finite G] (hG : C (FiniteGrp.of (ULift.{u} G)))
    {φ : MulAut G} {n : ℕ} (hφ : φ ^ n = 1) (hne : splittingRatio G φ n ≠ 1) :
    splittingRatio G φ n ≤ classSplittingRatioSup C n :=
  splittingRatio_le_classSplittingRatioSup_of_mulEquiv
    (MulEquiv.ulift (α := G)).symm hG hφ hne

/-- Transfer a splitting ratio bound from a finite group `G` in any universe into
`classSplittingRatioSup C n` via `Shrink.{u} G`. -/
theorem splittingRatio_le_classSplittingRatioSup_shrink {C : FiniteGrp.{u} → Prop}
    {G : Type*} [Group G] [Finite G]
    (hG : C (@FiniteGrp.of (Shrink.{u} G) _ (Finite.of_equiv G (equivShrink.{u} G))))
    {φ : MulAut G} {n : ℕ} (hφ : φ ^ n = 1) (hne : splittingRatio G φ n ≠ 1) :
    splittingRatio G φ n ≤ classSplittingRatioSup C n := by
  let _ : Finite (Shrink.{u} G) := Finite.of_equiv G (equivShrink.{u} G)
  exact splittingRatio_le_classSplittingRatioSup_of_mulEquiv
    (Shrink.mulEquiv.{u} (α := G)).symm hG hφ hne

/-- Monotonicity of `Group.classSplittingRatioSup` with respect to class inclusion. -/
theorem classSplittingRatioSup_mono {C D : FiniteGrp.{u} → Prop}
    (hCD : ∀ G : FiniteGrp.{u}, C G → D G) (n : ℕ) :
    classSplittingRatioSup C n ≤ classSplittingRatioSup D n := by
  rw [classSplittingRatioSup_def]
  refine Real.sSup_le ?_ (classSplittingRatioSup_nonneg D n)
  rintro r ⟨G, hG, φ, hφ, hne, rfl⟩
  exact splittingRatio_le_classSplittingRatioSup (hCD G hG) hφ hne

/-- The solvable class supremum is at most the all-finite-groups supremum. -/
theorem classSplittingRatioSup_solvable_le_all (n : ℕ) :
    classSplittingRatioSup solvableFiniteGroups.{u} n ≤
      classSplittingRatioSup allFiniteGroups.{u} n :=
  classSplittingRatioSup_mono (fun _ _ ↦ trivial) n

/-- Universe and isomorphism invariance of `Group.classSplittingRatioSup`: if two classes
`C : FiniteGrp.{u} → Prop` and `D : FiniteGrp.{v} → Prop` have the same isomorphism types, their
splitting ratio suprema agree. -/
theorem classSplittingRatioSup_eq_of_mulEquiv {C : FiniteGrp.{u} → Prop}
    {D : FiniteGrp.{v} → Prop}
    (hCD : ∀ G : FiniteGrp.{u}, C G → ∃ H : FiniteGrp.{v}, Nonempty (G ≃* H) ∧ D H)
    (hDC : ∀ H : FiniteGrp.{v}, D H → ∃ G : FiniteGrp.{u}, Nonempty (H ≃* G) ∧ C G)
    (n : ℕ) :
    classSplittingRatioSup C n = classSplittingRatioSup D n := by
  refine le_antisymm ?_ ?_
  · rw [classSplittingRatioSup_def]
    refine Real.sSup_le ?_ (classSplittingRatioSup_nonneg D n)
    rintro r ⟨G, hG, φ, hφ, hne, rfl⟩
    obtain ⟨H, ⟨e⟩, hH⟩ := hCD G hG
    exact splittingRatio_le_classSplittingRatioSup_of_mulEquiv e hH hφ hne
  · rw [classSplittingRatioSup_def]
    refine Real.sSup_le ?_ (classSplittingRatioSup_nonneg C n)
    rintro r ⟨H, hH, ψ, hψ, hne, rfl⟩
    obtain ⟨G, ⟨e⟩, hG⟩ := hDC H hH
    exact splittingRatio_le_classSplittingRatioSup_of_mulEquiv e hG hψ hne

/-- Invariance of `Group.classSplittingRatioSup` for isomorphism-equivalent classes within
`FiniteGrp.{u}`. -/
theorem classSplittingRatioSup_eq_of_isIso {C D : FiniteGrp.{u} → Prop}
    (hCD : ∀ G : FiniteGrp.{u}, C G → ∃ H : FiniteGrp.{u}, Nonempty (G ≅ H) ∧ D H)
    (hDC : ∀ H : FiniteGrp.{u}, D H → ∃ G : FiniteGrp.{u}, Nonempty (H ≅ G) ∧ C G)
    (n : ℕ) :
    classSplittingRatioSup C n = classSplittingRatioSup D n := by
  refine classSplittingRatioSup_eq_of_mulEquiv ?_ ?_ n
  · intro G hG
    obtain ⟨H, ⟨e⟩, hH⟩ := hCD G hG
    let me : G ≃* H := MonoidHom.toMulEquiv e.hom.hom.hom e.inv.hom.hom
      (congrArg (fun f : G ⟶ G ↦ f.hom.hom) e.hom_inv_id)
      (congrArg (fun f : H ⟶ H ↦ f.hom.hom) e.inv_hom_id)
    exact ⟨H, ⟨me⟩, hH⟩
  · intro H hH
    obtain ⟨G, ⟨e⟩, hG⟩ := hDC H hH
    let me : H ≃* G := MonoidHom.toMulEquiv e.hom.hom.hom e.inv.hom.hom
      (congrArg (fun f : H ⟶ H ↦ f.hom.hom) e.hom_inv_id)
      (congrArg (fun f : G ⟶ G ↦ f.hom.hom) e.inv_hom_id)
    exact ⟨G, ⟨me⟩, hG⟩

end ClassSup

/-! ### 3. Exact Base-Case Values (`c₀ = 0` and `c₁ = 1 / 2`) -/

section ZeroAndOne

/-- At exponent `0`, `Group.classSplittingRatioSup C 0 = 0` for every class `C`. -/
@[simp]
theorem classSplittingRatioSup_zero (C : FiniteGrp.{u} → Prop) :
    classSplittingRatioSup C 0 = 0 := by
  have hemp : {r : ℝ | ∃ G : FiniteGrp.{u}, C G ∧ ∃ φ : MulAut G,
      φ ^ 0 = 1 ∧ splittingRatio G φ 0 ≠ 1 ∧ r = splittingRatio G φ 0} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨G, -, φ, -, hne, rfl⟩
    exact hne (splittingRatio_zero G φ)
  rw [classSplittingRatioSup_def, hemp, Real.sSup_empty]

/-- Any nontrivial finite group has `splittingRatio G φ 1 ≤ 1 / 2`. -/
theorem splittingRatio_one_le_half {G : Type*} [Group G] [Finite G] {φ : MulAut G}
    (hne : splittingRatio G φ 1 ≠ 1) :
    splittingRatio G φ 1 ≤ 1 / 2 := by
  rw [splittingRatio_one] at hne ⊢
  have hne1 : Nat.card G ≠ 1 := fun h1 ↦ by simp [h1] at hne
  have hge2 : (2 : ℝ) ≤ (Nat.card G : ℝ) := by
    have hpos : 0 < Nat.card G := Nat.card_pos
    exact_mod_cast (by omega : 2 ≤ Nat.card G)
  rw [one_div]
  exact inv_anti₀ zero_lt_two hge2

/-- Exact witness on `Multiplicative (ZMod 2)` at `n = 1`: `splittingRatio = 1 / 2`. -/
theorem splittingRatio_multiplicative_zmod_two_one :
    splittingRatio (Multiplicative (ZMod 2)) 1 1 = 1 / 2 := by
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [splittingRatio_one, hcard]
  norm_num

/-- Exact value `c₁ = 1 / 2` for the class of all finite groups. -/
theorem classSplittingRatioSup_all_one :
    classSplittingRatioSup allFiniteGroups.{u} 1 = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [classSplittingRatioSup_def]
    refine Real.sSup_le ?_ (by norm_num)
    rintro r ⟨G, -, φ, -, hne, rfl⟩
    exact splittingRatio_one_le_half hne
  · rw [← splittingRatio_multiplicative_zmod_two_one]
    exact splittingRatio_le_classSplittingRatioSup_ulift trivial (one_pow 1) (by
      rw [splittingRatio_multiplicative_zmod_two_one]; norm_num)

/-- Exact value `c₁ = 1 / 2` for the class of finite solvable groups. -/
theorem classSplittingRatioSup_solvable_one :
    classSplittingRatioSup solvableFiniteGroups.{u} 1 = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · exact (classSplittingRatioSup_solvable_le_all 1).trans_eq classSplittingRatioSup_all_one
  · rw [← splittingRatio_multiplicative_zmod_two_one]
    have hsolv : solvableFiniteGroups (FiniteGrp.of (ULift.{u} (Multiplicative (ZMod 2)))) :=
      show Group.IsSolvable (ULift.{u} (Multiplicative (ZMod 2))) from inferInstance
    exact splittingRatio_le_classSplittingRatioSup_ulift hsolv (one_pow 1) (by
      rw [splittingRatio_multiplicative_zmod_two_one]; norm_num)

end ZeroAndOne

/-! ### 4. Manning's Theorem (`c₂ = 3 / 4`) and Witnesses -/

section ManningTwo

private lemma commute_of_sq_eq_one_four {H : Type*} [Group H] {u a x : H}
    (hu : u ^ 2 = 1) (hau : (a * u) ^ 2 = 1) (hxu : (x * u) ^ 2 = 1)
    (haxu : (a * x * u) ^ 2 = 1) :
    Commute a x := by
  have hconj : ∀ g : H, (g * u) ^ 2 = 1 → u * g * u = g⁻¹ := fun g hg ↦ calc
    u * g * u = g⁻¹ * (g * u) ^ 2 := by simp only [sq]; group
    _ = g⁻¹ := by rw [hg, mul_one]
  have hinv_eq : (a * x)⁻¹ = a⁻¹ * x⁻¹ := calc
    (a * x)⁻¹ = u * (a * x) * u := (hconj (a * x) haxu).symm
    _ = u * a * 1 * x * u := by group
    _ = u * a * u ^ 2 * x * u := by rw [hu]
    _ = (u * a * u) * (u * x * u) := by simp only [sq]; group
    _ = a⁻¹ * x⁻¹ := by rw [hconj a hau, hconj x hxu]
  have hinv_comm : x⁻¹ * a⁻¹ = a⁻¹ * x⁻¹ := (mul_inv_rev a x).symm.trans hinv_eq
  calc a * x = (x⁻¹ * a⁻¹)⁻¹ := by simp [mul_inv_rev]
    _ = (a⁻¹ * x⁻¹)⁻¹ := by rw [hinv_comm]
    _ = x * a := by simp [mul_inv_rev]

private lemma commute_of_twisted_two {G : Type*} [Group G] {φ : MulAut G} (hφ : φ ^ 2 = 1)
    {a x : G} (ha : a ∈ twistedSolutionSet G φ.toMonoidHom 2)
    (hx : x ∈ twistedSolutionSet G φ.toMonoidHom 2)
    (hax : a * x ∈ twistedSolutionSet G φ.toMonoidHom 2) :
    Commute a x := by
  let q₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hq₁ : q₁ ^ 2 = 1 := by
    apply Multiplicative.toAdd.injective
    change (2 : ℕ) • (1 : ZMod 2) = 0
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
  let inl' : G →* G ⋊[zmodAutAction φ hφ] Multiplicative (ZMod 2) := SemidirectProduct.inl
  let u : G ⋊[zmodAutAction φ hφ] Multiplicative (ZMod 2) := ⟨1, q₁⟩
  have hsq : ∀ {y : G}, y ∈ twistedSolutionSet G φ.toMonoidHom 2 →
      (⟨y, q₁⟩ : G ⋊[zmodAutAction φ hφ] Multiplicative (ZMod 2)) ^ 2 = 1 := fun hy ↦ by
    rw [SemidirectProduct.pow_eq, zmodAutAction_ofAdd_one, hq₁, mem_twistedSolutionSet_iff.mp hy]
    exact SemidirectProduct.ext rfl rfl
  have hmul : ∀ y : G, inl' y * u = ⟨y, q₁⟩ := fun y ↦ SemidirectProduct.ext
    (by
      simp only [inl', u, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, mul_one])
    (by simp only [inl', u, SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul])
  apply SemidirectProduct.inl_injective (φ := zmodAutAction φ hφ)
  have hcomm : Commute (inl' a) (inl' x) :=
    commute_of_sq_eq_one_four (hsq (one_mem_twistedSolutionSet 2))
      (by rw [hmul]; exact hsq ha) (by rw [hmul]; exact hsq hx)
      (by rw [← inl'.map_mul, hmul]; exact hsq hax)
  simpa only [inl', map_mul] using hcomm.eq

/-- **Manning's Theorem (1906, `n = 2`)**: if `G` is a finite group and `φ : MulAut G` satisfies
`φ ^ 2 = 1` with `splittingRatio G φ 2 ≠ 1`, then `splittingRatio G φ 2 ≤ 3 / 4`. -/
theorem splittingRatio_two_le_three_fourths_of_ne_one {G : Type*} [Group G] [Finite G]
    {φ : MulAut G} (hφ : φ ^ 2 = 1) (hne : splittingRatio G φ 2 ≠ 1) :
    splittingRatio G φ 2 ≤ 3 / 4 := by
  by_contra hlt
  push Not at hlt
  let X : Set G := twistedSolutionSet G φ.toMonoidHom 2
  let N : ℕ := Nat.card G
  have hNpos : 0 < N := Nat.card_pos
  have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hlt_real : (3 / 4 : ℝ) * (N : ℝ) < (X.ncard : ℝ) := by
    rw [splittingRatio_def] at hlt
    exact (lt_div_iff₀ hNreal).mp hlt
  have hcard_lt_real : ((3 * N : ℕ) : ℝ) < ((4 * X.ncard : ℕ) : ℝ) := by
    push_cast
    linarith
  have hcard_lt : 3 * N < 4 * X.ncard := Nat.cast_lt.mp hcard_lt_real
  have hcenter : ∀ a ∈ X, a ∈ Subgroup.center G := by
    intro a ha
    let T : Set G := (fun y : G ↦ a⁻¹ * y) '' X
    have hTcard : T.ncard = X.ncard :=
      Set.ncard_image_of_injective X (mul_right_injective a⁻¹)
    have hXT_sub : X ∩ T ⊆ (Subgroup.centralizer ({a} : Set G) : Set G) := by
      rintro x ⟨hx, ⟨y, hy, hyx⟩⟩
      have hax : a * x ∈ X := by
        have : a * x = y := by rw [← hyx, mul_inv_cancel_left]
        rwa [this]
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact (commute_of_twisted_two hφ ha hx hax).eq
    have hunion_add := Set.ncard_inter_add_ncard_union X T (Set.toFinite X) (Set.toFinite T)
    have hunion_le : (X ∪ T).ncard ≤ N :=
      (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite Set.univ)).trans_eq (Set.ncard_univ G)
    have hXT_lower : N < 2 * (X ∩ T).ncard := by
      rw [hTcard] at hunion_add
      omega
    have hcent_lower : N < 2 * Nat.card (Subgroup.centralizer ({a} : Set G)) := by
      have hle : (X ∩ T).ncard ≤ (Subgroup.centralizer ({a} : Set G) : Set G).ncard :=
        Set.ncard_le_ncard hXT_sub (Set.toFinite _)
      have hcent_card : (Subgroup.centralizer ({a} : Set G) : Set G).ncard =
          Nat.card (Subgroup.centralizer ({a} : Set G)) :=
        (Nat.card_coe_set_eq (Subgroup.centralizer ({a} : Set G) : Set G)).symm
      rw [hcent_card] at hle
      omega
    have hidx_mul := Subgroup.index_mul_card (Subgroup.centralizer ({a} : Set G))
    have hidx_ne0 : (Subgroup.centralizer ({a} : Set G)).index ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hidx_mul
      exact hNpos.ne' hidx_mul.symm
    have hidx_lt2 : (Subgroup.centralizer ({a} : Set G)).index < 2 := by
      by_contra hge
      push Not at hge
      have hmul : 2 * Nat.card (Subgroup.centralizer ({a} : Set G)) ≤ N := by
        calc 2 * Nat.card (Subgroup.centralizer ({a} : Set G))
            ≤ (Subgroup.centralizer ({a} : Set G)).index *
                Nat.card (Subgroup.centralizer ({a} : Set G)) :=
              Nat.mul_le_mul_right _ hge
          _ = N := hidx_mul
      omega
    have hidx1 : (Subgroup.centralizer ({a} : Set G)).index = 1 := by omega
    have htop : Subgroup.centralizer ({a} : Set G) = ⊤ := Subgroup.index_eq_one.mp hidx1
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : g ∈ Subgroup.centralizer ({a} : Set G) := by rw [htop]; trivial
    exact (Subgroup.mem_centralizer_iff.mp hg a (Set.mem_singleton a)).symm
  have hphi_inv : ∀ x ∈ X, φ x = x⁻¹ := fun x hx ↦ by
    have hx' : x * φ.toMonoidHom x = 1 := by
      simpa only [X, mem_twistedSolutionSet_iff, twistedPowProd_two] using hx
    exact eq_inv_of_mul_eq_one_right hx'
  let H : Subgroup G :=
    { carrier := X
      one_mem' := one_mem_twistedSolutionSet 2
      inv_mem' := fun {x} hx ↦ by
        simp only [X, mem_twistedSolutionSet_iff, twistedPowProd_two]
        rw [MulEquiv.coe_toMonoidHom, map_inv, hphi_inv x hx, inv_inv, inv_mul_cancel]
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [X, mem_twistedSolutionSet_iff, twistedPowProd_two]
        rw [MulEquiv.coe_toMonoidHom, map_mul, hphi_inv a ha, hphi_inv b hb]
        have hcomm : b * a⁻¹ = a⁻¹ * b :=
          (Subgroup.mem_center_iff.mp (hcenter b hb) a⁻¹).symm
        calc (a * b) * (a⁻¹ * b⁻¹) = a * (b * a⁻¹) * b⁻¹ := by group
          _ = a * (a⁻¹ * b) * b⁻¹ := by rw [hcomm]
          _ = 1 := by group }
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    have huniv : X = Set.univ := by
      change (H : Set G) = Set.univ
      rw [htop]
      rfl
    exact hne ((splittingRatio_eq_one_iff φ 2).mpr huniv)
  have hH_idx_mul := Subgroup.index_mul_card H
  have hH_idx_ne0 : H.index ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hH_idx_mul
    exact hNpos.ne' hH_idx_mul.symm
  have hH_idx_ne1 : H.index ≠ 1 := fun h1 ↦ hH_ne_top (Subgroup.index_eq_one.mp h1)
  have hH_idx_ge2 : 2 ≤ H.index := by omega
  have hH_card_eq : Nat.card H = X.ncard := Nat.card_coe_set_eq X
  have h2X_le_N : 2 * X.ncard ≤ N := by
    calc 2 * X.ncard = 2 * Nat.card H := by rw [hH_card_eq]
      _ ≤ H.index * Nat.card H := Nat.mul_le_mul_right _ hH_idx_ge2
      _ = N := hH_idx_mul
  omega

private def dihedralSign (m : ℕ) : DihedralGroup m →* Multiplicative (ZMod 2) where
  toFun
    | .r _ => 1
    | .sr _ => Multiplicative.ofAdd (1 : ZMod 2)
  map_one' := rfl
  map_mul' a b := by
    rcases a with i | i <;> rcases b with j | j
    · simp
    · simp
    · simp
    · rw [DihedralGroup.sr_mul_sr]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      change (1 : Multiplicative (ZMod 2)) =
        Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)
      rw [← ofAdd_add, h11, ofAdd_zero]

private lemma isSolvable_dihedralGroup (m : ℕ) : Group.IsSolvable (DihedralGroup m) := by
  let f := dihedralSign m
  have hker_comm : Group.IsSolvable f.ker := by
    refine Group.isSolvable_of_comm ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    apply Subtype.ext
    rcases a with i | i
    · rcases b with j | j
      · change DihedralGroup.r (i + j) = DihedralGroup.r (j + i)
        rw [add_comm]
      · exfalso
        have hb' : Multiplicative.ofAdd (1 : ZMod 2) = 1 := hb
        exact absurd (Multiplicative.ofAdd.injective hb') (by decide)
    · exfalso
      have ha' : Multiplicative.ofAdd (1 : ZMod 2) = 1 := ha
      exact absurd (Multiplicative.ofAdd.injective ha') (by decide)
  have hquot : Group.IsSolvable (DihedralGroup m ⧸ f.ker) :=
    Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective f)
  exact Group.isSolvable_of_subgroup_quotient f.ker

/-- Exact witness on `DihedralGroup 4` (order `8`) at `φ = 1`, `n = 2`:
`splittingRatio (DihedralGroup 4) 1 2 = 3 / 4`. -/
theorem splittingRatio_dihedralFour_id_two :
    splittingRatio (DihedralGroup 4) 1 2 = 3 / 4 := by
  rw [splittingRatio_id, DihedralGroup.exponentType_eq 4 2, DihedralGroup.nat_card]
  have hev : Even 2 := even_two
  simp only [hev, ↓reduceIte]
  norm_num

/-- Exact value `c₂ = 3 / 4` (Manning's theorem) for the class of all finite groups. -/
theorem classSplittingRatioSup_all_two :
    classSplittingRatioSup allFiniteGroups.{u} 2 = 3 / 4 := by
  refine le_antisymm ?_ ?_
  · rw [classSplittingRatioSup_def]
    refine Real.sSup_le ?_ (by norm_num)
    rintro r ⟨G, -, φ, hφ, hne, rfl⟩
    exact splittingRatio_two_le_three_fourths_of_ne_one hφ hne
  · rw [← splittingRatio_dihedralFour_id_two]
    exact splittingRatio_le_classSplittingRatioSup_ulift trivial (one_pow 2) (by
      rw [splittingRatio_dihedralFour_id_two]; norm_num)

/-- Exact value `c₂ = 3 / 4` (Manning's theorem) for the class of finite solvable groups. -/
theorem classSplittingRatioSup_solvable_two :
    classSplittingRatioSup solvableFiniteGroups.{u} 2 = 3 / 4 := by
  refine le_antisymm ?_ ?_
  · exact (classSplittingRatioSup_solvable_le_all 2).trans_eq classSplittingRatioSup_all_two
  · rw [← splittingRatio_dihedralFour_id_two]
    have hsolv : solvableFiniteGroups (FiniteGrp.of (ULift.{u} (DihedralGroup 4))) := by
      have : Group.IsSolvable (DihedralGroup 4) := isSolvable_dihedralGroup 4
      exact Group.isSolvable_of_isSolvable_injective
        (f := (MulEquiv.ulift (α := DihedralGroup 4)).toMonoidHom)
        (MulEquiv.ulift (α := DihedralGroup 4)).injective
    exact splittingRatio_le_classSplittingRatioSup_ulift hsolv (one_pow 2) (by
      rw [splittingRatio_dihedralFour_id_two]; norm_num)

/-- Witness on `Multiplicative (ZMod 3)` at `φ = 1`, `n = 2`: `splittingRatio = 1 / 3`. -/
theorem splittingRatio_multiplicative_zmod_three_one :
    splittingRatio (Multiplicative (ZMod 3)) 1 2 = 1 / 3 := by
  have hcard : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [splittingRatio_id, Monoid.exponentType_multiplicative_zmod 3 2, hcard]
  norm_num

/-- Witness on `Multiplicative (ZMod 3)` with inversion automorphism `MulEquiv.inv`:
`splittingRatio (Multiplicative (ZMod 3)) (MulEquiv.inv (Multiplicative (ZMod 3))) 2 = 1`. -/
theorem splittingRatio_multiplicative_zmod_three_inv :
    splittingRatio (Multiplicative (ZMod 3)) (MulEquiv.inv (Multiplicative (ZMod 3))) 2 = 1 := by
  rw [splittingRatio_eq_one_iff]
  ext x
  simp only [mem_twistedSolutionSet_iff, twistedPowProd_two, MulEquiv.coe_toMonoidHom,
    MulEquiv.inv_apply, mul_inv_cancel, Set.mem_univ]

/-- Lower bound witness `1 / 3 ≤ c₂` for all finite groups from `Multiplicative (ZMod 3)`. -/
theorem one_div_three_le_classSplittingRatioSup_all_two :
    1 / 3 ≤ classSplittingRatioSup allFiniteGroups.{u} 2 := by
  rw [← splittingRatio_multiplicative_zmod_three_one]
  exact splittingRatio_le_classSplittingRatioSup_ulift trivial (one_pow 2) (by
    rw [splittingRatio_multiplicative_zmod_three_one]; norm_num)

/-- Lower bound witness `1 / 3 ≤ c₂` for finite solvable groups from
`Multiplicative (ZMod 3)`. -/
theorem one_div_three_le_classSplittingRatioSup_solvable_two :
    1 / 3 ≤ classSplittingRatioSup solvableFiniteGroups.{u} 2 := by
  rw [← splittingRatio_multiplicative_zmod_three_one]
  have hsolv : solvableFiniteGroups (FiniteGrp.of (ULift.{u} (Multiplicative (ZMod 3)))) :=
    show Group.IsSolvable (ULift.{u} (Multiplicative (ZMod 3))) from inferInstance
  exact splittingRatio_le_classSplittingRatioSup_ulift hsolv (one_pow 2) (by
    rw [splittingRatio_multiplicative_zmod_three_one]; norm_num)

end ManningTwo

end Group
