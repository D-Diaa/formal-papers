module
public import PaperLib.Algebra.KTheory.DedekindSurjectiveStability
public import PaperLib.Algebra.KTheory.SteinbergGroup.MilnorK2
public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKTheory
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Dvr
/-! # Dennis–Stein Symbols, `K₂` Presentations, and Tame Kernel Generation
Dennis–Stein admissible pairs, symbols in `AlgebraicK2 R`, universal group `DennisSteinGroup R`,
Milnor `K₂` comparisons, and Dedekind/number-field tame kernels (`\label{dsp:sec-main}`). -/
@[expose] public section

open PaperLib.Algebra.KTheory
open scoped commutatorElement NumberField
universe u v w
namespace DennisStein
open MilnorKTheory (MilnorKGroup symbol₂ symbol₂_mul_left symbol₂_mul_right symbol₂_zpow_left
  symbol₂_zpow_right symbol₂_symm symbol₂_inv_left symbol₂_one_left symbol₂_self_eq_neg_one
  symbol₂_eq_zero_of_add_eq_one liftDegreeTwo liftDegreeTwo_symbol₂ hom_ext_symbol₂ tameHom
  tameHom_surjective tameHom_ofAdd_symbol₂ tameHom_units_map tameHom_unit_irreducible
  span_symbol₂_eq_top)
section SteinbergWeylAndK2
variable {R : Type u} [CommRing R]
/-- A pair `(a, b)` in a commutative ring `R` is **admissible** if `1 - a * b` is a unit of `R`. -/
def IsAdmissiblePair (a b : R) : Prop := IsUnit (1 - a * b)
/-- Logical characterization of `DennisStein.IsAdmissiblePair`. -/
@[scoped simp] theorem isAdmissiblePair_iff {a b : R} :
    IsAdmissiblePair a b ↔ IsUnit (1 - a * b) := Iff.rfl
/-- Subtype of admissible Dennis–Stein pairs `(a, b) ∈ A × A` with `1 - a * b ∈ Aˣ`. -/
abbrev AdmissiblePair (A : Type u) [CommRing A] : Type u := {p : A × A // IsAdmissiblePair p.1 p.2}
/-- Canonical unit `u ∈ Rˣ` satisfying `(u : R) = 1 - a * b` for an admissible pair `(a, b)`. -/
noncomputable def pairUnit {a b : R} (h : IsAdmissiblePair a b) : Rˣ := h.unit
/-- Coercion of `DennisStein.pairUnit h` to `R` recovers `1 - a * b`. -/
@[scoped simp] theorem coe_pairUnit {a b : R} (h : IsAdmissiblePair a b) :
    (pairUnit h : R) = 1 - a * b := IsUnit.unit_spec h
/-- Every pair `(0, b)` is admissible since `1 - 0 * b = 1`. -/
theorem isAdmissiblePair_zero_left (b : R) : IsAdmissiblePair (0 : R) b := ⟨1, by simp⟩
/-- Every pair `(a, 0)` is admissible since `1 - a * 0 = 1`. -/
theorem isAdmissiblePair_zero_right (a : R) : IsAdmissiblePair a (0 : R) := ⟨1, by simp⟩
/-- Admissibility is symmetric in `a` and `b` over a commutative ring. -/
theorem IsAdmissiblePair.symm {a b : R} (h : IsAdmissiblePair a b) : IsAdmissiblePair b a := by
  rwa [isAdmissiblePair_iff, mul_comm]
/-- Shifted Dennis–Stein sum `b + c - a * b * c` governing `(DS2)`. -/
def dennisSteinAdd (a b c : R) : R := b + c - a * b * c
/-- Multiplicative factorization `1 - a * dennisSteinAdd a b c = (1 - a * b) * (1 - a * c)`. -/
theorem one_sub_mul_dennisSteinAdd (a b c : R) : 1 - a * dennisSteinAdd a b c = (1 - a * b) * (1 -
  a * c) := show 1 - a * (b + c - a * b * c) = (1 - a * b) * (1 - a * c) by ring
/-- Closure of admissible pairs under `dennisSteinAdd`. -/
theorem IsAdmissiblePair.dennisSteinAdd {a b c : R} (hb : IsAdmissiblePair a b) (hc :
  IsAdmissiblePair a c) : IsAdmissiblePair a (DennisStein.dennisSteinAdd a b c) :=
  isAdmissiblePair_iff.mpr ((one_sub_mul_dennisSteinAdd a b c).symm ▸ hb.mul hc)
/-- Unit multiplicativity `pairUnit (hb.dennisSteinAdd hc) = pairUnit hb * pairUnit hc`. -/
theorem pairUnit_dennisSteinAdd {a b c : R} (hb : IsAdmissiblePair a b) (hc : IsAdmissiblePair a c)
  : pairUnit (hb.dennisSteinAdd hc) = pairUnit hb * pairUnit hc := Units.ext (by simp
  [coe_pairUnit, one_sub_mul_dennisSteinAdd])
/-- Associative transfer `(a * b, c)` from `(a, b * c)` for `(DS3)`. -/
theorem IsAdmissiblePair.mul_left {a b c : R} (h : IsAdmissiblePair a (b * c)) : IsAdmissiblePair
  (a * b) c := by rwa [isAdmissiblePair_iff, mul_assoc]
/-- Associative transfer `(a * c, b)` from `(a, b * c)` for `(DS3)`. -/
theorem IsAdmissiblePair.mul_right {a b c : R} (h : IsAdmissiblePair a (b * c)) : IsAdmissiblePair
  (a * c) b := by rwa [isAdmissiblePair_iff, show a * c * b = a * (b * c) by ring]
private lemma one_sub_mul_neg_pairUnit_inv {a b : R} (h : IsAdmissiblePair a b) : 1 - a * (-b *
  ((pairUnit h)⁻¹ : Rˣ)) = (((pairUnit h)⁻¹ : Rˣ) : R) := by
  linear_combination -(coe_pairUnit h ▸ Units.mul_inv (pairUnit h) : (1 - a * b) * _ = 1)
/-- Inverse-shift admissibility: `(a, -b * u⁻¹)` has `1 - a * (-b * u⁻¹) = u⁻¹ ∈ Rˣ`. -/
theorem IsAdmissiblePair.neg_mul_pairUnit_inv {a b : R} (h : IsAdmissiblePair a b) :
  IsAdmissiblePair a (-b * ((pairUnit h)⁻¹ : Rˣ)) := isAdmissiblePair_iff.mpr
  ((one_sub_mul_neg_pairUnit_inv h).symm ▸ Units.isUnit (pairUnit h)⁻¹)
/-- Unit evaluation `pairUnit h.neg_mul_pairUnit_inv = (pairUnit h)⁻¹`. -/
theorem pairUnit_neg_mul_pairUnit_inv {a b : R} (h : IsAdmissiblePair a b) : pairUnit
  h.neg_mul_pairUnit_inv = (pairUnit h)⁻¹ := Units.ext ((coe_pairUnit _).trans
  (one_sub_mul_neg_pairUnit_inv h))
/-- Every ring homomorphism `f : R →+* S` preserves `IsAdmissiblePair`. -/
theorem IsAdmissiblePair.map {S : Type v} [CommRing S] (f : R →+* S) {a b : R} (h :
  IsAdmissiblePair a b) : IsAdmissiblePair (f a) (f b) := isAdmissiblePair_iff.mpr ((show f (1 - a
  * b) = 1 - f a * f b by simp) ▸ RingHom.isUnit_map f h)
/-- Pushforward of `AdmissiblePair R` along a ring homomorphism `f : R →+* S`. -/
def AdmissiblePair.map {S : Type v} [CommRing S] (f : R →+* S) (p : AdmissiblePair R) :
  AdmissiblePair S := ⟨(f p.1.1, f p.1.2), p.2.map f⟩
/-- `pairUnit` commutes with `Units.map f` along `f : R →+* S`. -/
theorem pairUnit_map {S : Type v} [CommRing S] (f : R →+* S) {a b : R} (h : IsAdmissiblePair a b) :
  pairUnit (h.map f) = Units.map (f : R →* S) (pairUnit h) := Units.ext (by simp [coe_pairUnit])
/-- Over a product ring `R × S`, admissibility holds coordinatewise. -/
theorem isAdmissiblePair_prod_iff {S : Type v} [CommRing S] {a b : R × S} : IsAdmissiblePair a b ↔
  IsAdmissiblePair a.1 b.1 ∧ IsAdmissiblePair a.2 b.2 := Prod.isUnit_iff
/-- Canonical equivalence between admissible pairs in `A × B` and pairs of admissible pairs. -/
def AdmissiblePair.prodEquiv (A : Type u) (B : Type v) [CommRing A] [CommRing B] : AdmissiblePair
  (A × B) ≃ AdmissiblePair A × AdmissiblePair B where
  toFun p := (⟨(p.1.1.1, p.1.2.1), (isAdmissiblePair_prod_iff.mp p.2).1⟩, ⟨(p.1.1.2, p.1.2.2),
    (isAdmissiblePair_prod_iff.mp p.2).2⟩)
  invFun q := ⟨((q.1.1.1, q.2.1.1), (q.1.1.2, q.2.1.2)), isAdmissiblePair_prod_iff.mpr ⟨q.1.2,
    q.2.2⟩⟩
  left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl
/-- If `a` lies in `Ring.jacobson R`, then `(a, b)` is admissible for every `b : R`. -/
theorem isAdmissiblePair_of_mem_jacobson_left {a : R} (ha : a ∈ Ring.jacobson R) (b : R) :
  IsAdmissiblePair a b := isAdmissiblePair_iff.mpr ((show a * -b + 1 = 1 - a * b by ring) ▸
  (Ring.mem_jacobson_iff.mp ha) (-b))
/-- In a local ring `R`, if `a ∈ IsLocalRing.maximalIdeal R`, then `(a, b)` is admissible. -/
theorem isAdmissiblePair_of_mem_maximalIdeal_left [IsLocalRing R] {a : R} (ha : a ∈
  IsLocalRing.maximalIdeal R) (b : R) : IsAdmissiblePair a b :=
  isAdmissiblePair_iff.mpr (IsLocalRing.notMem_maximalIdeal.mp fun hsub ↦
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _
      (by simpa using Ideal.add_mem _ hsub (Ideal.mul_mem_right b _ ha)) isUnit_one))
/-- In a local ring `R`, if `b ∈ IsLocalRing.maximalIdeal R`, then `(a, b)` is admissible. -/
theorem isAdmissiblePair_of_mem_maximalIdeal_right [IsLocalRing R] (a : R) {b : R} (hb : b ∈
  IsLocalRing.maximalIdeal R) : IsAdmissiblePair a b := (isAdmissiblePair_of_mem_maximalIdeal_left
  hb a).symm
open TauCeti (StableGeneralLinearGroup transvectionUnit
  coe_transvectionUnit_eq_one_add_single)
open PaperLib.Algebra.KTheory.IndexedSteinbergGroup (gen gen_mul_gen gen_zero gen_inv commute_gen
  commutatorElement_gen)
open PaperLib.Algebra.KTheory.SteinbergGroup (toStableGL toStableGL_gen_of_lt)
private lemma n01 : (0 : ℕ) ≠ 1 := Nat.zero_ne_one
private lemma n10 : (1 : ℕ) ≠ 0 := Nat.zero_ne_one.symm
private lemma n02 : (0 : ℕ) ≠ 2 := by decide
private lemma n12 : (1 : ℕ) ≠ 2 := by decide
private lemma n20 : (2 : ℕ) ≠ 0 := by decide
private abbrev uinv (u : Rˣ) : R := ((u⁻¹ : Rˣ) : R)
private lemma st_assoc (x y z : SteinbergGroup R) : x * y * z = x * (y * z) := mul_assoc x y z
private lemma conj_mul3 {G : Type*} [Group G] (g x y z : G) :
    g * (x * y * z) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) * (g * z * g⁻¹) := by group
private lemma conj_mul4 {G : Type*} [Group G] (g w x y z : G) : g * (w * x * y * z) * g⁻¹ =
    (g * w * g⁻¹) * (g * x * g⁻¹) * (g * y * g⁻¹) * (g * z * g⁻¹) := by group
private lemma conj_inv_mul4 {G : Type*} [Group G] (g w x y z : G) : g⁻¹ * (w * x * y * z) * g =
    (g⁻¹ * w * g) * (g⁻¹ * x * g) * (g⁻¹ * y * g) * (g⁻¹ * z * g) := by group
private lemma conj_mul_left {G : Type*} [Group G] (g h x : G) :
    (g * h) * x * (g * h)⁻¹ = g * (h * x * h⁻¹) * g⁻¹ := by group
private lemma eq_of_inv_conj {G : Type*} [Group G] {g a b : G} (h : g⁻¹ * b * g = a) :
    g * a * g⁻¹ = b := h ▸ by group
private lemma eq_of_conj_inv {G : Type*} [Group G] {g a b : G} (h : g * b * g⁻¹ = a) :
    g⁻¹ * a * g = b := h ▸ by group
private lemma center_comm {G : Type*} [Group G] {z : G} (hz : z ∈ Subgroup.center G) (g : G) :
    g * z = z * g := Subgroup.mem_center_iff.mp hz g
private lemma center_conj {G : Type*} [Group G] {z : G} (hz : z ∈ Subgroup.center G) (g : G) :
    g * z * g⁻¹ = z := by rw [center_comm hz g, mul_inv_cancel_right]
private lemma center_conj_inv {G : Type*} [Group G] {z : G} (hz : z ∈ Subgroup.center G) (g : G) :
    g⁻¹ * z * g = z := by rw [center_comm hz g⁻¹, inv_mul_cancel_right]
/-- Steinberg Weyl element `w_{ij}(u) = x_{ij}(u) * x_{ji}(-u⁻¹) * x_{ij}(u)` in `St(R)`. -/
def steinbergWeyl {i j : ℕ} (hij : i ≠ j) (u : Rˣ) : PaperLib.Algebra.KTheory.SteinbergGroup R :=
  gen hij (u : R) * gen hij.symm (-(u⁻¹ : Rˣ) : R) * gen hij (u : R)
/-- Steinberg diagonal coroot element `h_{ij}(u) = w_{ij}(u) * w_{ij}(-1)` in `St(R)`. -/
def steinbergCoroot {i j : ℕ} (hij : i ≠ j) (u : Rˣ) : PaperLib.Algebra.KTheory.SteinbergGroup R :=
  steinbergWeyl hij u * steinbergWeyl hij (-1)
private abbrev sw {i j : ℕ} (hij : i ≠ j) (u : Rˣ) := steinbergWeyl hij u
private abbrev sc {i j : ℕ} (hij : i ≠ j) (u : Rˣ) := steinbergCoroot hij u
/-- Inversion of a Steinberg Weyl element: `(w_{ij}(u))⁻¹ = w_{ij}(-u)`. -/
theorem steinbergWeyl_inv {i j : ℕ} (hij : i ≠ j) (u : Rˣ) :
    (steinbergWeyl hij u)⁻¹ = steinbergWeyl hij (-u) := inv_eq_of_mul_eq_one_right <| by
  rw [steinbergWeyl, steinbergWeyl, Units.val_neg, show (-((-u)⁻¹ : Rˣ) : R) = uinv u by simp]
  simp only [st_assoc]
  rw [← mul_assoc (gen hij (u : R)) (gen hij (-(u : R))), gen_mul_gen, add_neg_cancel, gen_zero,
    one_mul, ← mul_assoc (gen hij.symm _) (gen hij.symm _), gen_mul_gen, neg_add_cancel, gen_zero,
    one_mul, gen_mul_gen, add_neg_cancel, gen_zero]
/-- Identity coroot `h_{ij}(1) = 1` in `PaperLib.Algebra.KTheory.SteinbergGroup R`. -/
@[scoped simp] theorem steinbergCoroot_one {i j : ℕ} (hij : i ≠ j) :
    steinbergCoroot hij (1 : Rˣ) = 1 := by
  rw [steinbergCoroot, ← steinbergWeyl_inv hij 1, mul_inv_cancel]
/-- Functoriality of `steinbergWeyl` along `f : R →+* S`. -/
@[scoped simp] theorem steinbergWeyl_map {S : Type v} [CommRing S] (f : R →+* S) {i j : ℕ}
    (hij : i ≠ j) (u : Rˣ) : PaperLib.Algebra.KTheory.SteinbergGroup.map f (steinbergWeyl hij u) =
      steinbergWeyl hij (Units.map (f : R →* S) u) := by simp [steinbergWeyl]
/-- Functoriality of `steinbergCoroot` along `f : R →+* S`. -/
@[scoped simp] theorem steinbergCoroot_map {S : Type v} [CommRing S] (f : R →+* S) {i j : ℕ}
    (hij : i ≠ j) (u : Rˣ) : PaperLib.Algebra.KTheory.SteinbergGroup.map f (steinbergCoroot hij u) =
      steinbergCoroot hij (Units.map (f : R →* S) u) := by
  rw [steinbergCoroot, steinbergCoroot, map_mul, steinbergWeyl_map, steinbergWeyl_map,
    show Units.map (f : R →* S) (-1 : Rˣ) = -1 from Units.ext (by simp)]
private lemma conj_gen_step_right {a b c : ℕ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (r s : R) :
    gen hab r * gen hbc s * (gen hab r)⁻¹ = gen hac (r * s) * gen hbc s := by
  rw [← commutatorElement_gen hab hbc hac r s, commutatorElement_def]
  group
private lemma conj_gen_step_left {a b c : ℕ} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (r s : R) :
    gen hab r * gen hca s * (gen hab r)⁻¹ = gen hcb (-(s * r)) * gen hca s := by
  rw [← gen_inv, ← commutatorElement_gen hca hab hcb s r, commutatorElement_def]
  group
private lemma steinbergWeyl_conj_gen_right {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (u : Rˣ) (r : R) : sw hij u * gen hjk r * (sw hij u)⁻¹ = gen hik ((u : R) * r) := by
  rw [sw, steinbergWeyl]
  set x1 := gen hij (u : R)
  set x2 := gen hij.symm (-uinv u)
  have hs2 : x2 * gen hik ((u : R) * r) * x2⁻¹ = gen hjk (-r) * gen hik ((u : R) * r) := by
    simpa [x2, uinv, neg_mul, ← mul_assoc, Units.inv_mul] using
      conj_gen_step_right hij.symm hik hjk (-uinv u) ((u : R) * r)
  refine Eq.trans (b := x1 * (x2 * (x1 * gen hjk r * x1⁻¹) * x2⁻¹) * x1⁻¹) (by group) ?_
  rw [conj_gen_step_right hij hjk hik (u : R) r]
  refine Eq.trans (b := x1 * ((x2 * gen hik ((u : R) * r) * x2⁻¹) *
    (x2 * gen hjk r * x2⁻¹)) * x1⁻¹) (by group) ?_
  rw [hs2, (commute_gen hij.symm hjk hij hjk _ r).eq, mul_inv_cancel_right, mul_assoc (gen hjk
    (-r)), (commute_gen hik hjk hjk.symm hik _ r).eq, ← mul_assoc (gen hjk (-r)), gen_mul_gen,
    neg_add_cancel, gen_zero, one_mul, (commute_gen hij hik hij.symm hik _ _).eq,
    mul_inv_cancel_right]
private lemma steinbergWeyl_conj_gen_left {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (u : Rˣ) (r : R) : sw hij u * gen hik r * (sw hij u)⁻¹ = gen hjk (-(uinv u * r)) := by
  have hp := steinbergWeyl_conj_gen_right hij hjk hik (-u) (-(uinv u * r))
  rw [show ((-u : Rˣ) : R) * (-(uinv u * r)) = r by simp [uinv, ← mul_assoc, Units.mul_inv], sw, ←
    steinbergWeyl_inv hij u, inv_inv] at hp
  exact eq_of_inv_conj hp
private lemma steinbergWeyl_conj_gen_col_left {i j k : ℕ} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (u : Rˣ) (r : R) : sw hij u * gen hki r * (sw hij u)⁻¹ = gen hkj (-((u : R) * r)) := by
  rw [sw, steinbergWeyl]
  set x1 := gen hij (u : R)
  set x2 := gen hij.symm (-uinv u)
  have hs2 : x2 * gen hkj (-(r * (u : R))) * x2⁻¹ = gen hki (-r) * gen hkj (-(r * (u : R))) := by
    have hc := conj_gen_step_left hij.symm hkj hki (-uinv u) (-(r * (u : R)))
    rwa [show -(-(r * (u : R)) * (-uinv u)) = -r by linear_combination -r * Units.mul_inv u] at hc
  refine Eq.trans (b := x1 * (x2 * (x1 * gen hki r * x1⁻¹) * x2⁻¹) * x1⁻¹) (by group) ?_
  rw [conj_gen_step_left hij hki hkj (u : R) r]
  refine Eq.trans (b := x1 * ((x2 * gen hkj (-(r * (u : R))) * x2⁻¹) *
    (x2 * gen hki r * x2⁻¹)) * x1⁻¹) (by group) ?_
  rw [hs2, (commute_gen hij.symm hki hki.symm hij.symm _ r).eq, mul_inv_cancel_right, mul_assoc
    (gen hki (-r)), (commute_gen hkj hki hkj.symm hki _ r).eq, ← mul_assoc (gen hki (-r)),
    gen_mul_gen, neg_add_cancel, gen_zero, one_mul, (commute_gen hij hkj hkj.symm hij _ _).eq,
    mul_inv_cancel_right, mul_comm r (u : R)]
private lemma steinbergWeyl_conj_gen_col_right {i j k : ℕ} (hij : i ≠ j) (hkj : k ≠ j)
    (hki : k ≠ i) (u : Rˣ) (r : R) : sw hij u * gen hkj r * (sw hij u)⁻¹ = gen hki (uinv u * r) :=
  eq_of_inv_conj <| by
    have hp := steinbergWeyl_conj_gen_col_left hij hki hkj (-u) (uinv u * r)
    rwa [show -(((-u : Rˣ) : R) * (uinv u * r)) = r by simp [uinv, ← mul_assoc, Units.mul_inv], sw,
      ← steinbergWeyl_inv hij u, inv_inv] at hp
private lemma steinbergWeyl_conj_gen_opp {i j : ℕ} (hij : i ≠ j) (u : Rˣ) (r : R) :
    sw hij u * gen hij.symm r * (sw hij u)⁻¹ = gen hij (-((u : R) * (u : R) * r)) := by
  have hik : i ≠ max i j + 1 := by omega
  have hjk : j ≠ max i j + 1 := by omega
  have hconj : sw hij u * ⁅gen hjk r, gen hik.symm (1 : R)⁆ * (sw hij u)⁻¹ =
      ⁅sw hij u * gen hjk r * (sw hij u)⁻¹, sw hij u * gen hik.symm (1 : R) * (sw hij u)⁻¹⁆ := by
    simp only [commutatorElement_def]
    group
  rw [show gen hij.symm r = ⁅gen hjk r, gen hik.symm (1 : R)⁆ by
    rw [commutatorElement_gen hjk hik.symm hij.symm r 1, mul_one], hconj,
    steinbergWeyl_conj_gen_right hij hjk hik u r,
    steinbergWeyl_conj_gen_col_left hij hik.symm hjk.symm u 1,
    commutatorElement_gen hik hjk.symm hij]
  exact congrArg (gen hij) (by ring)
private lemma steinbergWeyl_conj_gen_same {i j : ℕ} (hij : i ≠ j) (u : Rˣ) (r : R) :
    sw hij u * gen hij r * (sw hij u)⁻¹ = gen hij.symm (-(uinv u * uinv u * r)) :=
  eq_of_inv_conj <| by
    have hp := steinbergWeyl_conj_gen_opp hij (-u) (-(uinv u * uinv u * r))
    rwa [show -(((-u : Rˣ) : R) * ((-u : Rˣ) : R) * (-(uinv u * uinv u * r))) = r from
      (Units.val_neg u).symm ▸ by linear_combination ((u : R) * uinv u + 1) * r * u.mul_inv,
      sw, ← steinbergWeyl_inv hij u, inv_inv] at hp
/-- Symmetry of Steinberg Weyl elements: `w_{ji}(-u⁻¹) = w_{ij}(u)`. -/
theorem steinbergWeyl_symm_eq {i j : ℕ} (hij : i ≠ j) (u : Rˣ) :
    steinbergWeyl hij.symm (-u⁻¹) = steinbergWeyl hij u := by
  set w := sw hij u
  have hself : w * (gen hij (u : R) * gen hij.symm (-uinv u) * gen hij (u : R)) * w⁻¹ = w :=
    mul_inv_cancel_right w w
  rw [show steinbergWeyl hij u = w from rfl, ← hself, conj_mul3, steinbergWeyl_conj_gen_same hij u
    (u : R), steinbergWeyl_conj_gen_opp hij u (-uinv u), steinbergWeyl, show -(uinv u * uinv u *
    (u : R)) = ((-u⁻¹ : Rˣ) : R) from (Units.val_neg u⁻¹).symm ▸ by
      linear_combination -uinv u * u.mul_inv,
    show -((u : R) * (u : R) * (-uinv u)) = (-((-u⁻¹)⁻¹ : Rˣ) : R) from
      (by simp : (-((-u⁻¹)⁻¹ : Rˣ) : R) = (u : R)).symm ▸ by linear_combination (u : R) * u.mul_inv]
private lemma steinbergWeyl_conj_steinbergWeyl {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠
  k) (u v : Rˣ) : sw hij u * sw hjk v * (sw hij u)⁻¹ = sw hik (u * v) := by
  rw [show sw hjk v = gen hjk (v : R) * gen hjk.symm (-(v⁻¹ : Rˣ) : R) * gen hjk (v : R) from rfl,
    conj_mul3, steinbergWeyl_conj_gen_right hij hjk hik u (v : R), steinbergWeyl_conj_gen_col_right
    hij hjk.symm hik.symm u (-(v⁻¹ : Rˣ) : R), sw, steinbergWeyl, show uinv u * (-(v⁻¹ : Rˣ) : R) =
    (-((u * v)⁻¹ : Rˣ) : R) by simp [uinv, mul_inv_rev, mul_comm], ← Units.val_mul]
private lemma steinbergCoroot_conj_gen_left {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
  (u : Rˣ) (r : R) : sc hij u * gen hik r * (sc hij u)⁻¹ = gen hik ((u : R) * r) := by
  rw [sc, steinbergCoroot, conj_mul_left, show sw hij (-1) * gen hik r * (sw hij (-1))⁻¹ = gen hjk
    r by simpa [uinv] using steinbergWeyl_conj_gen_left hij hik hjk (-1) r,
    steinbergWeyl_conj_gen_right hij hjk hik u r]
private lemma steinbergCoroot_conj_gen_col_left {i j k : ℕ} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠
  j) (u : Rˣ) (r : R) : sc hij u * gen hki r * (sc hij u)⁻¹ = gen hki (uinv u * r) := by
  rw [sc, steinbergCoroot, conj_mul_left, show sw hij (-1) * gen hki r * (sw hij (-1))⁻¹ = gen hkj
    r by simpa using steinbergWeyl_conj_gen_col_left hij hki hkj (-1) r,
    steinbergWeyl_conj_gen_col_right hij hkj hki u r]
private lemma steinbergCoroot_conj_gen_same {i j : ℕ} (hij : i ≠ j) (u : Rˣ) (r : R) : sc hij u *
  gen hij r * (sc hij u)⁻¹ = gen hij ((u : R) * (u : R) * r) := by
  rw [sc, steinbergCoroot, conj_mul_left, show sw hij (-1) * gen hij r * (sw hij (-1))⁻¹ = gen
    hij.symm (-r) by simpa [uinv] using steinbergWeyl_conj_gen_same hij (-1) r,
    steinbergWeyl_conj_gen_opp hij u (-r), mul_neg, neg_neg]
private lemma steinbergCoroot_conj_gen_opp {i j : ℕ} (hij : i ≠ j) (u : Rˣ) (r : R) : sc hij u *
  gen hij.symm r * (sc hij u)⁻¹ = gen hij.symm (uinv u * uinv u * r) := by
  rw [sc, steinbergCoroot, conj_mul_left, show sw hij (-1) * gen hij.symm r * (sw hij (-1))⁻¹ = gen
    hij (-r) by simpa using steinbergWeyl_conj_gen_opp hij (-1) r,
    steinbergWeyl_conj_gen_same hij u (-r), mul_neg, neg_neg]
private lemma steinbergCoroot_commute_gen_of_disjoint {i j k l : ℕ} (hij : i ≠ j) (hkl : k ≠ l)
  (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (u : Rˣ) (r : R) : Commute (sc hij u)
  (gen hkl r) := by
  have hw : ∀ v : Rˣ, Commute (sw hij v) (gen hkl r) := fun v ↦ ((commute_gen hij hkl hjk hil (v :
    R) r).mul_left (commute_gen hij.symm hkl hik hjl (-(v⁻¹ : Rˣ) : R) r)).mul_left (commute_gen
    hij hkl hjk hil (v : R) r)
  exact (hw u).mul_left (hw (-1))
/-- Transitivity of Steinberg coroots: `h_{jk}(u) * h_{ij}(u) = h_{ik}(u)` in `St(R)`. -/
theorem steinbergCoroot_mul_trans {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (u : Rˣ) :
  steinbergCoroot hjk u * steinbergCoroot hij u = steinbergCoroot hik u := by
  have s1 : sw hjk (-1) * sw hij u = sw hik u * sw hjk (-1) := eq_mul_of_mul_inv_eq <| by
    have he := steinbergWeyl_conj_steinbergWeyl hjk.symm hij.symm hik.symm (1 : Rˣ) (-u⁻¹)
    dsimp only [sw] at he ⊢
    rwa [one_mul, show steinbergWeyl hjk.symm (1 : Rˣ) = steinbergWeyl hjk (-1) from
      (show (-1 : Rˣ) = -(1 : Rˣ)⁻¹ from Units.ext (by simp)) ▸
      (steinbergWeyl_symm_eq hjk.symm 1).symm, steinbergWeyl_symm_eq hij u,
      steinbergWeyl_symm_eq hik u] at he
  have s2 : sw hjk u * sw hik u = sw hik u * sw hij (1 : Rˣ) := by
    have hh := steinbergWeyl_conj_steinbergWeyl hik hjk.symm hij (-u) (-u⁻¹)
    dsimp only [sw] at hh ⊢
    rw [show (-u) * (-u⁻¹) = (1 : Rˣ) from Units.ext (by simp), steinbergWeyl_symm_eq hjk u, ←
      steinbergWeyl_inv hik u, inv_inv] at hh
    exact hh ▸ by group
  have s3 : sw hij (1 : Rˣ) * sw hjk (-1) = sw hik (-1) * sw hij (1 : Rˣ) := by
    simpa using eq_mul_of_mul_inv_eq (steinbergWeyl_conj_steinbergWeyl hij hjk hik 1 (-1))
  have s0 : sw hij (1 : Rˣ) * sw hij (-1) = 1 := steinbergCoroot_one hij
  simp only [steinbergCoroot, sw, st_assoc] at s0 s1 s2 s3 ⊢
  rw [← st_assoc (steinbergWeyl hjk (-1)) (steinbergWeyl hij u), s1, st_assoc, ← st_assoc
    (steinbergWeyl hjk u) (steinbergWeyl hik u), s2, st_assoc, ← st_assoc (steinbergWeyl hij 1)
    (steinbergWeyl hjk (-1)), s3, st_assoc, s0, mul_one]
private def twoByTwoBlock {M : ℕ} (i j : Fin M) (a b c d : R) : Matrix (Fin M) (Fin M) R := 1 +
  Matrix.single i i (a - 1) + Matrix.single i j b + Matrix.single j i c + Matrix.single j j (d - 1)
private lemma twoByTwoBlock_congr {M : ℕ} {i j : Fin M} {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R} (ha : a₁ =
  a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) : twoByTwoBlock i j a₁ b₁ c₁ d₁ = twoByTwoBlock
  i j a₂ b₂ c₂ d₂ := by rw [ha, hb, hc, hd]
private lemma twoByTwoBlock_mul {M : ℕ} {i j : Fin M} (hij : i ≠ j) (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
  twoByTwoBlock i j a₁ b₁ c₁ d₁ * twoByTwoBlock i j a₂ b₂ c₂ d₂ = twoByTwoBlock i j (a₁ * a₂ + b₁ *
  c₂) (a₁ * b₂ + b₁ * d₂) (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  simp only [twoByTwoBlock, add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
    add_zero]
  ext p q
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  rcases eq_or_ne i p with rfl | hip
  · rcases eq_or_ne i q with rfl | hqi
    · simp only [hij.symm, ↓reduceIte, and_self, and_false, false_and, add_zero]
      ring
    · rcases eq_or_ne j q with rfl | hqj
      · simp only [hij, hij.symm, ↓reduceIte, and_self, and_false, false_and, add_zero]
        ring
      · simp [hqi, hqj]
  · rcases eq_or_ne j p with rfl | hjp
    · rcases eq_or_ne i q with rfl | hqi
      · simp only [hij, hij.symm, ↓reduceIte, and_self, and_false, false_and, add_zero]
        ring
      · rcases eq_or_ne j q with rfl | hqj
        · simp only [hij, ↓reduceIte, and_self, and_false, false_and, add_zero]
          ring
        · simp [hqi, hqj]
    · simp [hip, hjp]
private lemma coe_transvection_eq_block {M : ℕ} {i j : Fin M} (hij : i ≠ j) (r : R) :
    (transvectionUnit hij r : Matrix (Fin M) (Fin M) R) = twoByTwoBlock i j 1 r 0 1 := by
  simp [twoByTwoBlock, coe_transvectionUnit_eq_one_add_single]
private lemma coe_transvection_opp_eq_block {M : ℕ} {i j : Fin M} (hij : i ≠ j) (r : R) :
    (transvectionUnit hij.symm r : Matrix (Fin M) (Fin M) R) = twoByTwoBlock i j 1 0 r 1 := by
  simp [twoByTwoBlock, coe_transvectionUnit_eq_one_add_single]
private def corootMatrixGL {M : ℕ} {i j : Fin M} (hij : i ≠ j) (u : Rˣ) :
    Matrix.GeneralLinearGroup (Fin M) R where
  val := twoByTwoBlock i j (u : R) 0 0 ((u⁻¹ : Rˣ) : R)
  inv := twoByTwoBlock i j ((u⁻¹ : Rˣ) : R) 0 0 (u : R)
  val_inv := (twoByTwoBlock_mul hij _ _ _ _ _ _ _ _).trans ((twoByTwoBlock_congr (a₂ := 1) (b₂ := 0)
    (c₂ := 0) (d₂ := 1) (by linear_combination u.mul_inv) (by ring) (by ring)
    (by linear_combination u.inv_mul)).trans (by simp [twoByTwoBlock]))
  inv_val := (twoByTwoBlock_mul hij _ _ _ _ _ _ _ _).trans ((twoByTwoBlock_congr (a₂ := 1) (b₂ := 0)
    (c₂ := 0) (d₂ := 1) (by linear_combination u.inv_mul) (by ring) (by ring)
    (by linear_combination u.mul_inv)).trans (by simp [twoByTwoBlock]))
private lemma corootMatrixGL_mul {M : ℕ} {i j : Fin M} (hij : i ≠ j) (u v : Rˣ) :
    corootMatrixGL hij u * corootMatrixGL hij v = corootMatrixGL hij (u * v) := Units.ext <| by
  change twoByTwoBlock _ _ _ _ _ _ * twoByTwoBlock _ _ _ _ _ _ = twoByTwoBlock _ _ _ _ _ _
  rw [twoByTwoBlock_mul hij]
  exact twoByTwoBlock_congr (by simp) (by ring) (by ring) (by simp [mul_inv_rev, mul_comm])
private lemma toStableGL_steinbergCoroot_of_lt {i j M : ℕ} (hiM : i < M) (hjM : j < M)
    (hij : i ≠ j) (u : Rˣ) : toStableGL R (sc hij u) = StableGeneralLinearGroup.of R M
      (corootMatrixGL (Fin.ne_of_val_ne hij : (⟨i, hiM⟩ : Fin M) ≠ ⟨j, hjM⟩) u) := by
  have hij' : (⟨i, hiM⟩ : Fin M) ≠ ⟨j, hjM⟩ := Fin.ne_of_val_ne hij
  have hw_gl : ∀ v : Rˣ, toStableGL R (sw hij v) = StableGeneralLinearGroup.of R M
    (transvectionUnit hij' (v : R) * transvectionUnit hij'.symm (-(v⁻¹ : Rˣ) : R) *
      transvectionUnit hij' (v : R)) := fun v ↦ by
    rw [sw, steinbergWeyl, map_mul, map_mul, toStableGL_gen_of_lt hiM hjM hij,
      toStableGL_gen_of_lt hjM hiM hij.symm, ← map_mul, ← map_mul]
  have hw_mat : ∀ v : Rˣ, ((transvectionUnit hij' (v : R) * transvectionUnit hij'.symm
    (-(v⁻¹ : Rˣ) : R) * transvectionUnit hij' (v : R) : Matrix.GeneralLinearGroup (Fin M) R) :
    Matrix (Fin M) (Fin M) R) = twoByTwoBlock ⟨i, hiM⟩ ⟨j, hjM⟩ 0 (v : R) (-(v⁻¹ : Rˣ) : R) 0 :=
    fun v ↦ (by
      rw [Units.val_mul, Units.val_mul, coe_transvection_eq_block hij',
        coe_transvection_opp_eq_block hij', twoByTwoBlock_mul hij', twoByTwoBlock_mul hij']
      exact twoByTwoBlock_congr (by linear_combination -Units.mul_inv v)
        (by linear_combination -(v : R) * Units.mul_inv v) (by ring)
        (by linear_combination -Units.inv_mul v))
  rw [sc, steinbergCoroot, map_mul, hw_gl u, hw_gl (-1), ← map_mul]
  refine congrArg (StableGeneralLinearGroup.of R M) (Units.ext ?_)
  rw [Units.val_mul, hw_mat u, hw_mat (-1), twoByTwoBlock_mul hij']
  exact twoByTwoBlock_congr (by simp) (by ring) (by ring) (by simp)
/-- Multiplicative defect of Steinberg coroots lies in the kernel of `toStableGL`. -/
theorem steinbergCoroot_mul_inv_mem_ker {i j : ℕ} (hij : i ≠ j) (u v : Rˣ) :
    steinbergCoroot hij (u * v) * (steinbergCoroot hij u)⁻¹ * (steinbergCoroot hij v)⁻¹ ∈
      (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R).ker := by
  have hiM : i < max i j + 1 := Nat.lt_succ_of_le (le_max_left i j)
  have hjM : j < max i j + 1 := Nat.lt_succ_of_le (le_max_right i j)
  have hij' : (⟨i, hiM⟩ : Fin (max i j + 1)) ≠ ⟨j, hjM⟩ := Fin.ne_of_val_ne hij
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_inv, toStableGL_steinbergCoroot_of_lt hiM
    hjM hij (u * v), toStableGL_steinbergCoroot_of_lt hiM hjM hij u,
    toStableGL_steinbergCoroot_of_lt hiM hjM hij v, ← map_inv, ← map_inv, ← map_mul, ← map_mul]
  refine (congrArg (StableGeneralLinearGroup.of R (max i j + 1)) ?_).trans (map_one _)
  rw [← corootMatrixGL_mul hij' u v, (by rw [Commute, SemiconjBy, corootMatrixGL_mul hij',
    corootMatrixGL_mul hij', mul_comm u v] : Commute (corootMatrixGL hij' u) _).eq]
  group
/-- **Steinberg unit symbol** `{u, v}_St ∈ K₂(R)` (`AlgebraicK2 R`) of `u, v ∈ Rˣ`. -/
def steinbergUnitSymbol (u v : Rˣ) : AlgebraicK2 R := ⟨steinbergCoroot Nat.zero_ne_one (u *
  v) * (steinbergCoroot Nat.zero_ne_one u)⁻¹ * (steinbergCoroot Nat.zero_ne_one v)⁻¹,
  steinbergCoroot_mul_inv_mem_ker Nat.zero_ne_one u v⟩
/-- Underlying Steinberg element of `DennisStein.steinbergUnitSymbol u v`. -/
@[scoped simp] theorem coe_steinbergUnitSymbol (u v : Rˣ) : (steinbergUnitSymbol u v :
  SteinbergGroup R) = steinbergCoroot Nat.zero_ne_one (u * v) * (steinbergCoroot
  Nat.zero_ne_one u)⁻¹ * (steinbergCoroot Nat.zero_ne_one v)⁻¹ := by rfl
/-- Functoriality of `steinbergUnitSymbol` under `f : R →+* S`. -/
@[scoped simp] theorem map_steinbergUnitSymbol {S : Type v} [CommRing S] (f : R →+* S) (u v : Rˣ) :
  AlgebraicK2.map f (steinbergUnitSymbol u v) = steinbergUnitSymbol (Units.map (f : R →* S)
  u) (Units.map (f : R →* S) v) := Subtype.ext (by simp [coe_steinbergUnitSymbol, map_mul])
/-- Four-transvection Dennis–Stein word `H_{ij}(a, b)` in `SteinbergGroup R`. -/
def dennisSteinTransvectionWord {i j : ℕ} (hij : i ≠ j) (a b : R) (u : Rˣ) : SteinbergGroup
  R := gen hij.symm (-b * ((u⁻¹ : Rˣ) : R)) * gen hij (-a) * gen hij.symm b * gen hij (a * ((u⁻¹ :
  Rˣ) : R))
/-- Indexed Steinberg lift `H_{ij}(a, b) * h_{ij}(1 - a * b)⁻¹` in `SteinbergGroup R`. -/
noncomputable def dennisSteinSteinbergLiftAt {i j : ℕ} (hij : i ≠ j) (a b : R) (h :
  IsAdmissiblePair a b) : SteinbergGroup R := dennisSteinTransvectionWord hij a b (pairUnit
  h) * (steinbergCoroot hij (pairUnit h))⁻¹
/-- Canonical Steinberg lift of an admissible Dennis–Stein pair `(a, b)` on `(0, 1)`. -/
noncomputable def dennisSteinSteinbergLift (a b : R) (h : IsAdmissiblePair a b) :
  PaperLib.Algebra.KTheory.SteinbergGroup R := dennisSteinSteinbergLiftAt Nat.zero_ne_one a b h
private abbrev tw {i j : ℕ} (hij : i ≠ j) (a b : R) (u : Rˣ) :=
  dennisSteinTransvectionWord hij a b u
private lemma toStableGL_dennisSteinTransvectionWord_of_lt {i j M : ℕ} (hiM : i < M) (hjM : j < M)
    (hij : i ≠ j) (a b : R) (h : IsAdmissiblePair a b) : toStableGL R (tw hij a b (pairUnit h)) =
      StableGeneralLinearGroup.of R M (corootMatrixGL
        (Fin.ne_of_val_ne hij : (⟨i, hiM⟩ : Fin M) ≠ ⟨j, hjM⟩) (pairUnit h)) := by
  have hij' : (⟨i, hiM⟩ : Fin M) ≠ ⟨j, hjM⟩ := Fin.ne_of_val_ne hij
  set u := pairUnit h
  rw [tw, dennisSteinTransvectionWord, map_mul, map_mul, map_mul, toStableGL_gen_of_lt hjM hiM
    hij.symm, toStableGL_gen_of_lt hiM hjM hij, toStableGL_gen_of_lt hjM hiM hij.symm,
    toStableGL_gen_of_lt hiM hjM hij, ← map_mul, ← map_mul, ← map_mul]
  refine congrArg (StableGeneralLinearGroup.of R M) (Units.ext ?_)
  rw [Units.val_mul, Units.val_mul, Units.val_mul, coe_transvection_opp_eq_block hij',
    coe_transvection_eq_block hij', coe_transvection_opp_eq_block hij', coe_transvection_eq_block
    hij', twoByTwoBlock_mul hij', twoByTwoBlock_mul hij', twoByTwoBlock_mul hij']
  exact twoByTwoBlock_congr (by linear_combination -coe_pairUnit h)
    (by linear_combination -a * uinv u * coe_pairUnit h + a * u.mul_inv)
    (by linear_combination b * uinv u * coe_pairUnit h - b * u.mul_inv) (by
      linear_combination (1 + a * b * uinv u) * uinv u * coe_pairUnit h -
        (1 + a * b * uinv u) * u.mul_inv)
/-- Explicit `3 × 3` matrix check in `GL (Fin 3) R`: `dennisSteinSteinbergLiftAt` maps to `1`. -/
theorem toStableGL_dennisSteinSteinbergLiftAt {i j : ℕ} (hij : i ≠ j) (a b : R) (h :
  IsAdmissiblePair a b) : SteinbergGroup.toStableGL R (dennisSteinSteinbergLiftAt hij a b
  h) = 1 := by
  rw [dennisSteinSteinbergLiftAt, map_mul, map_inv, toStableGL_dennisSteinTransvectionWord_of_lt
    (M := max (max i j + 1) 3) (by omega) (by omega) hij a b h, toStableGL_steinbergCoroot_of_lt
    (M := max (max i j + 1) 3) (by omega) (by omega) hij (pairUnit h), mul_inv_cancel]
/-- The canonical Dennis–Stein Steinberg lift maps to `1` in `StableGeneralLinearGroup R`. -/
@[scoped simp] theorem toStableGL_dennisSteinSteinbergLift (a b : R) (h : IsAdmissiblePair a b) :
    PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R (dennisSteinSteinbergLift a b h) = 1 :=
  toStableGL_dennisSteinSteinbergLiftAt n01 a b h
/-- Every canonical Dennis–Stein Steinberg lift lies in `ker(steinbergToElementary R)`. -/
@[scoped simp] theorem steinbergToElementary_dennisSteinSteinbergLift (a b : R)
    (h : IsAdmissiblePair a b) :
    AlgebraicKTheory.steinbergToElementary R (dennisSteinSteinbergLift a b h) = 1 :=
  Subtype.ext (by simp [AlgebraicKTheory.coe_steinbergToElementary_apply])
/-- Every indexed Dennis–Stein Steinberg lift lies in the center of `SteinbergGroup R`. -/
theorem dennisSteinSteinbergLiftAt_mem_center {i j : ℕ} (hij : i ≠ j) (a b : R) (h :
  IsAdmissiblePair a b) : dennisSteinSteinbergLiftAt hij a b h ∈ Subgroup.center
  (SteinbergGroup R) := (SteinbergGroup.ker_toStableGL_eq_center R) ▸
  toStableGL_dennisSteinSteinbergLiftAt hij a b h
/-- The canonical Dennis–Stein Steinberg lift lies in the center of `SteinbergGroup R`. -/
theorem dennisSteinSteinbergLift_mem_center (a b : R) (h : IsAdmissiblePair a b) :
  dennisSteinSteinbergLift a b h ∈ Subgroup.center (PaperLib.Algebra.KTheory.SteinbergGroup R) :=
  dennisSteinSteinbergLiftAt_mem_center n01 a b h
private lemma dennisSteinSteinbergLiftAt_eq_of_conj {i j p q : ℕ} (hij : i ≠ j) (hpq : p ≠ q) (g :
  SteinbergGroup R) (hx_ij : ∀ r : R, g * gen hij r * g⁻¹ = gen hpq r) (hx_ji : ∀ r : R, g
  * gen hij.symm r * g⁻¹ = gen hpq.symm r) (a b : R) (h : IsAdmissiblePair a b) :
  dennisSteinSteinbergLiftAt hij a b h = dennisSteinSteinbergLiftAt hpq a b h := by
  rw [← center_conj (dennisSteinSteinbergLiftAt_mem_center hij a b h) g]
  have hw : ∀ v : Rˣ, g * sw hij v * g⁻¹ = sw hpq v := fun v ↦ by
    rw [sw, steinbergWeyl, conj_mul3, hx_ij, hx_ji, sw, steinbergWeyl]
  rw [dennisSteinSteinbergLiftAt, dennisSteinSteinbergLiftAt]
  refine Eq.trans (b := (g * tw hij a b (pairUnit h) * g⁻¹) * ((g * sw hij (pairUnit h) * g⁻¹) * (g
    * sw hij (-1) * g⁻¹))⁻¹) (show g * (tw hij a b (pairUnit h) * (sw hij (pairUnit h) *
      sw hij (-1))⁻¹) * g⁻¹ = _ by group) ?_
  rw [tw, dennisSteinTransvectionWord, conj_mul4, hx_ji, hx_ij, hx_ji, hx_ij, ←
    dennisSteinTransvectionWord, hw, hw, sw, sw, ← steinbergCoroot]
/-- **Index independence**: `dennisSteinSteinbergLiftAt hij` equals `dennisSteinSteinbergLift`. -/
theorem dennisSteinSteinbergLiftAt_eq {i j : ℕ} (hij : i ≠ j) (a b : R) (h : IsAdmissiblePair a b)
  : dennisSteinSteinbergLiftAt hij a b h = dennisSteinSteinbergLift a b h := by
  let m := max (max i j) 1 + 1
  have hm0 : (0 : ℕ) ≠ m := by omega
  have him : i ≠ m := by omega
  have hjm : j ≠ m := by omega
  have s1 := dennisSteinSteinbergLiftAt_eq_of_conj hij him (sw hjm (-1))
    (fun r ↦ by simpa using steinbergWeyl_conj_gen_col_left hjm hij him (-1) r)
    (fun r ↦ by simpa [uinv] using steinbergWeyl_conj_gen_left hjm hij.symm him.symm (-1) r) a b h
  have s2 : dennisSteinSteinbergLiftAt him a b h = dennisSteinSteinbergLiftAt hm0 a b h := by
    rcases eq_or_ne i 0 with rfl | hi0
    · rfl
    · exact dennisSteinSteinbergLiftAt_eq_of_conj him hm0 (sw hi0 (-1))
        (fun r ↦ by simpa [uinv] using steinbergWeyl_conj_gen_left hi0 him hm0 (-1) r)
        (fun r ↦ by simpa using steinbergWeyl_conj_gen_col_left hi0 him.symm hm0.symm (-1) r) a b h
  have hm1 : m ≠ 1 := by omega
  exact s1.trans (s2.trans (dennisSteinSteinbergLiftAt_eq_of_conj hm0 n01 (sw hm1 (-1))
    (fun r ↦ by simpa using steinbergWeyl_conj_gen_col_left hm1 hm0 n01 (-1) r)
    (fun r ↦ by simpa [uinv] using steinbergWeyl_conj_gen_left hm1 hm0.symm n10 (-1) r) a b h))
/-- **Algebraic Dennis–Stein element** `⟨a, b⟩ ∈ K₂(R)` (`AlgebraicK2 R`) of `(a, b)`. -/
noncomputable def dennisSteinK2 (a b : R) (h : IsAdmissiblePair a b) : AlgebraicK2 R :=
  ⟨dennisSteinSteinbergLift a b h, toStableGL_dennisSteinSteinbergLift a b h⟩
/-- Underlying Steinberg element of `DennisStein.dennisSteinK2 a b h`. -/
@[scoped simp] theorem coe_dennisSteinK2 (a b : R) (h : IsAdmissiblePair a b) : (dennisSteinK2 a b
  h : PaperLib.Algebra.KTheory.SteinbergGroup R) = dennisSteinSteinbergLift a b h := by rfl
private lemma dennisSteinK2_congr {a₁ a₂ b₁ b₂ : R} (ha : a₁ = a₂) (hb : b₁ = b₂) (h₁ :
  IsAdmissiblePair a₁ b₁) (h₂ : IsAdmissiblePair a₂ b₂) : dennisSteinK2 a₁ b₁ h₁ =
    dennisSteinK2 a₂ b₂ h₂ := ha ▸ hb ▸ rfl
/-- Covariant functoriality of `dennisSteinK2` along any ring homomorphism `f : R →+* S`. -/
@[scoped simp] theorem map_dennisSteinK2 {S : Type v} [CommRing S] (f : R →+* S) (a b : R) (h :
  IsAdmissiblePair a b) : AlgebraicK2.map f (dennisSteinK2 a b h) = dennisSteinK2 (f a) (f
  b) (h.map f) := Subtype.ext <| by
    rw [PaperLib.Algebra.KTheory.AlgebraicK2.subtype_map, coe_dennisSteinK2, coe_dennisSteinK2,
      dennisSteinSteinbergLift, dennisSteinSteinbergLift, dennisSteinSteinbergLiftAt,
      dennisSteinSteinbergLiftAt, dennisSteinTransvectionWord, dennisSteinTransvectionWord,
      pairUnit_map f h, ← map_inv (Units.map (f : R →* S)) (pairUnit h)]
    simp [PaperLib.Algebra.KTheory.SteinbergGroup.map_gen, steinbergCoroot_map]
/-- Product compatibility of `dennisSteinK2` under `AlgebraicK2.prodEquiv R S`. -/
theorem prodEquiv_dennisSteinK2 {S : Type v} [CommRing S] (a b : R × S) (h : IsAdmissiblePair a b)
  : AlgebraicK2.prodEquiv R S (dennisSteinK2 a b h) = (dennisSteinK2 a.1 b.1
  (isAdmissiblePair_prod_iff.mp h).1, dennisSteinK2 a.2 b.2 (isAdmissiblePair_prod_iff.mp h).2) :=
  (AlgebraicK2.prodEquiv_apply _).trans (Prod.ext (map_dennisSteinK2 _ _ _ _)
    (map_dennisSteinK2 _ _ _ _))
private lemma steinbergWeyl_opp_word {i j : ℕ} (hij : i ≠ j) (v : Rˣ) : gen hij.symm (-uinv v) *
  gen hij (v : R) * gen hij.symm (-uinv v) = sw hij v := by
  rw [sw, ← steinbergWeyl_symm_eq hij v, steinbergWeyl, show (-((-v⁻¹)⁻¹ : Rˣ) : R) = (v : R) by
    simp, Units.val_neg]
private lemma dennisSteinTransvectionWord_alt1 {i j : ℕ} (hij : i ≠ j) (a b : R) (h :
  IsAdmissiblePair a b) : tw hij a b (pairUnit h) = gen hij (-a) * gen hij.symm b * gen hij (a *
  uinv (pairUnit h)) * gen hij.symm (-b * (pairUnit h : R)) := by
  set u := pairUnit h with hu_def
  set g := gen hij.symm (b * uinv u)
  have hcl : g * gen hij.symm (-b * uinv u) = 1 := by
    rw [gen_mul_gen, show b * uinv u + -b * uinv u = 0 by ring, gen_zero]
  have hpr : (sc hij u)⁻¹ * (g⁻¹ * sc hij u) = gen hij.symm (-b * (u : R)) := by
    have hc := steinbergCoroot_conj_gen_opp hij u (-b * (u : R))
    rw [show uinv u * uinv u * (-b * (u : R)) = -b * uinv u by
      linear_combination -b * uinv u * Units.mul_inv u,
      ← show g⁻¹ = gen hij.symm (-b * uinv u) from (gen_inv hij.symm _).trans (congrArg (gen
        hij.symm) (by ring))] at hc
    exact (st_assoc _ _ _).symm.trans (eq_of_conj_inv hc)
  have hmul := congrArg (· * sc hij u) (center_conj (dennisSteinSteinbergLiftAt_mem_center hij a b
    h) g)
  rw [dennisSteinSteinbergLiftAt, ← hu_def, inv_mul_cancel_right] at hmul
  rw [tw, ← hmul, dennisSteinTransvectionWord]
  simp only [sc, st_assoc, uinv] at hcl hpr ⊢
  rw [← st_assoc g, hcl, one_mul, hpr]
private lemma dennisSteinTransvectionWord_alt2 {i j : ℕ} (hij : i ≠ j) (a b : R) (h :
  IsAdmissiblePair a b) : tw hij a b (pairUnit h) = gen hij (a * (pairUnit h : R)) * gen hij.symm
  (-b * uinv (pairUnit h)) * gen hij (-a) * gen hij.symm b := by
  set u := pairUnit h with hu_def
  set g := gen hij (a * (u : R))
  have hpr : (sc hij u)⁻¹ * (g⁻¹ * sc hij u) = gen hij (-(a * uinv u)) := by
    have hc := steinbergCoroot_conj_gen_same hij u (-(a * uinv u))
    rw [show (u : R) * (u : R) * -(a * uinv u) = -(a * (u : R)) by
      linear_combination -a * (u : R) * Units.mul_inv u, ← gen_inv hij (a * (u : R))] at hc
    exact (st_assoc _ _ _).symm.trans (eq_of_conj_inv hc)
  have hcl : gen hij (a * uinv u) * gen hij (-(a * uinv u)) = 1 := by
    rw [gen_mul_gen, add_neg_cancel, gen_zero]
  have hmul := congrArg (· * sc hij u) (center_conj (dennisSteinSteinbergLiftAt_mem_center hij a b
    h) g)
  rw [dennisSteinSteinbergLiftAt, ← hu_def, inv_mul_cancel_right] at hmul
  rw [tw, ← hmul, dennisSteinTransvectionWord]
  simp only [sc, st_assoc, uinv] at hcl hpr ⊢
  rw [hpr, hcl, mul_one]
/-- **(DS2) in `K₂(R)`**: `⟨a, b⟩ * ⟨a, c⟩ = ⟨a, b + c - a * b * c⟩` in `AlgebraicK2 R`. -/
theorem dennisSteinK2_dennisSteinAdd (a b c : R) (hb : IsAdmissiblePair a b) (hc : IsAdmissiblePair
  a c) : dennisSteinK2 a b hb * dennisSteinK2 a c hc = dennisSteinK2 a (dennisSteinAdd a b c)
  (hb.dennisSteinAdd hc) := Subtype.ext <| show dennisSteinSteinbergLift a b hb *
  dennisSteinSteinbergLift a c hc = dennisSteinSteinbergLift a (dennisSteinAdd a b c) _ by
    set u := pairUnit hb
    set v := pairUnit hc with hv_def
    set d := dennisSteinAdd a b c
    set h02 := sc n02 u
    have hx01 : ∀ r : R, h02⁻¹ * gen n01 r * h02 = gen n01 (uinv u * r) := fun r ↦ eq_of_conj_inv
      (by simpa [← mul_assoc, Units.mul_inv] using
        steinbergCoroot_conj_gen_left n02 n01 (by decide) u (uinv u * r))
    have hx10 : ∀ r : R, h02⁻¹ * gen n10 r * h02 = gen n10 ((u : R) * r) := fun r ↦ eq_of_conj_inv
      (by simpa [← mul_assoc, Units.inv_mul] using
        steinbergCoroot_conj_gen_col_left n02 n10 n12 u ((u : R) * r))
    have hHc : h02⁻¹ * tw n01 a c v * h02 = gen n01 (-a * uinv u) * gen n10 ((u : R) * c) * gen n01
      (a * uinv (u * v)) * gen n10 (-(u : R) * c * (v : R)) := by
      rw [hv_def, dennisSteinTransvectionWord_alt1 n01 a c hc, ← hv_def, conj_inv_mul4, hx01, hx10,
        hx01, hx10, show uinv (u * v) = uinv v * uinv u by simp [uinv, mul_inv_rev]]
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (· * gen n10 ((u : R) * c)) (congrArg
        (gen n01) (by ring))) (congrArg (gen n01) (by ring))) (congrArg (gen n10) (by ring))
    have hw12 : ∀ t : Rˣ, (sc n12 u)⁻¹ * sw n01 t * sc n12 u = sw n01 (u * t) := fun t ↦
      eq_of_conj_inv (by
        rw [sw, steinbergWeyl, conj_mul3, steinbergCoroot_conj_gen_col_left n12 n01 n02 u ((u * t :
          Rˣ) : R), steinbergCoroot_conj_gen_left n12 n10 (by decide) u (-(u * t)⁻¹ : R), sw,
          steinbergWeyl, show uinv u * ((u * t : Rˣ) : R) = (t : R) by
            rw [Units.val_mul, ← mul_assoc, Units.inv_mul, one_mul],
          show (u : R) * (-(u * t)⁻¹ : R) = (-(t⁻¹ : Rˣ) : R) by
            simp only [mul_inv_rev, Units.val_mul]
            linear_combination -((t⁻¹ : Rˣ) : R) * Units.mul_inv u])
    have hc_def : ∀ t : Rˣ, sc n01 t = sw n01 t * sw n01 (-1) := fun _ ↦ rfl
    have hcor : sc n01 u * (h02⁻¹ * sc n01 v * h02) = sc n01 (u * v) := by
      rw [show h02 = sc n12 u * sc n01 u from (steinbergCoroot_mul_trans n01 n12 n02 u).symm]
      simp only [hc_def]
      refine Eq.trans (b := ((sc n12 u)⁻¹ * sw n01 v * sc n12 u) * ((sc n12 u)⁻¹ * sw n01 (-1) * sc
        n12 u) * (sw n01 u * sw n01 (-1))) (by group) ?_
      rw [hw12 v, hw12 (-1), show u * (-1 : Rˣ) = -u from Units.ext (by simp), sw, sw,
        ← steinbergWeyl_inv n01 u]
      group
    have hzb_cent := dennisSteinSteinbergLift_mem_center a b hb
    have hzc_cent := dennisSteinSteinbergLift_mem_center a c hc
    have hprod_eq : dennisSteinSteinbergLift a b hb * dennisSteinSteinbergLift a c hc =
      tw n01 a b u * (h02⁻¹ * tw n01 a c v * h02) * (sc n01 (u * v))⁻¹ := by
      have hzc_sh : dennisSteinSteinbergLift a c hc = (h02⁻¹ * tw n01 a c v * h02) *
          (h02⁻¹ * sc n01 v * h02)⁻¹ := (center_conj_inv hzc_cent h02).symm.trans
        ((show h02⁻¹ * (tw n01 a c v * (sc n01 v)⁻¹) * h02 = _ by group))
      have hswap : dennisSteinSteinbergLift a b hb * dennisSteinSteinbergLift a c hc =
        tw n01 a b u * dennisSteinSteinbergLift a c hc * (sc n01 u)⁻¹ := by
        rw [show dennisSteinSteinbergLift a b hb = tw n01 a b u * (sc n01 u)⁻¹ from rfl, st_assoc,
          center_comm hzc_cent _, ← st_assoc]
      rw [hswap, hzc_sh, ← hcor]
      group
    have hd_eq : b + (u : R) * c = d := (coe_pairUnit hb).symm ▸ show b + (1 - a * b) * c = b + c -
      a * b * c by ring
    have hmid : tw n01 a b u * (h02⁻¹ * tw n01 a c v * h02) = gen n10 (-b * uinv u) * gen n01 (-a)
      * gen n10 d * gen n01 (a * uinv (u * v)) * gen n10 (-(u : R) * c * (v : R)) := by
      rw [hHc, tw, dennisSteinTransvectionWord]
      simp only [st_assoc]
      rw [← mul_assoc (gen n01 (a * uinv u)) (gen n01 (-a * uinv u)), gen_mul_gen, show a * uinv u
        + (-a * uinv u) = 0 by ring, gen_zero, one_mul, ← mul_assoc (gen n10 b) (gen n10 ((u : R) *
        c)), gen_mul_gen, hd_eq]
    have htrail : gen n10 (-(u : R) * c * (v : R)) * (sc n01 (u * v))⁻¹ = (sc n01 (u * v))⁻¹ * gen
      n10 (-c * uinv (u * v)) := by
      have hc_opp := steinbergCoroot_conj_gen_opp n01 (u * v) (-(u : R) * c * (v : R))
      rw [show uinv (u * v) * uinv (u * v) * (-(u : R) * c * (v : R)) = -c * uinv (u * v) by
        simp only [uinv, mul_inv_rev, Units.val_mul]
        linear_combination -c * uinv v * uinv u * ((u : R) * uinv u * Units.inv_mul v +
          Units.inv_mul u)] at hc_opp
      exact hc_opp ▸ by group
    set g_cyc := gen n10 (-c * uinv (u * v))
    rw [← center_conj (Subgroup.mul_mem _ hzb_cent hzc_cent) g_cyc, hprod_eq, hmid]
    have hd_inv : -c * uinv (u * v) + (-b * uinv u) = -d * uinv (u * v) := by
      simp only [uinv, d, dennisSteinAdd, mul_inv_rev, Units.val_mul]
      linear_combination b * uinv u * (coe_pairUnit hc ▸ Units.mul_inv v : (1 - a * c) * _ = 1)
    refine Eq.trans (b := (g_cyc * gen n10 (-b * uinv u)) * gen n01 (-a) * gen n10 d * gen n01 (a *
      uinv (u * v)) * ((gen n10 (-(u : R) * c * (v : R)) * (sc n01 (u * v))⁻¹) * g_cyc⁻¹)) (by
      group) ?_
    rw [htrail, mul_inv_cancel_right, gen_mul_gen, hd_inv, dennisSteinSteinbergLift,
      dennisSteinSteinbergLiftAt, pairUnit_dennisSteinAdd hb hc, dennisSteinTransvectionWord]
/-- Right-zero vanishing `⟨a, 0⟩ = 1` in `PaperLib.Algebra.KTheory.AlgebraicK2 R`. -/
@[scoped simp] theorem dennisSteinK2_zero_right (a : R) : dennisSteinK2 a 0
  (isAdmissiblePair_zero_right a) = 1 := by
  have h := dennisSteinK2_dennisSteinAdd a 0 0 (isAdmissiblePair_zero_right a)
    (isAdmissiblePair_zero_right a)
  rw [dennisSteinK2_congr (b₁ := dennisSteinAdd a 0 0) (b₂ := 0) rfl (by simp [dennisSteinAdd]) _
    (isAdmissiblePair_zero_right a)] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)
/-- **(DS1) in `K₂(R)`**: skew-symmetry `⟨a, b⟩ * ⟨b, a⟩ = 1` in `AlgebraicK2 R`. -/
theorem dennisSteinK2_mul_swap (a b : R) (h : IsAdmissiblePair a b) : dennisSteinK2 a b h *
  dennisSteinK2 b a h.symm = 1 := by
  set u := pairUnit h with hu_def
  have hu_symm : pairUnit h.symm = u := Units.ext (by rw [coe_pairUnit, coe_pairUnit, mul_comm])
  set h' := h.symm.neg_mul_pairUnit_inv
  have hu' : pairUnit h' = u⁻¹ := by rw [pairUnit_neg_mul_pairUnit_inv, hu_symm]
  have heq_shift : dennisSteinK2 a b h = dennisSteinK2 b (-a * ((pairUnit h.symm)⁻¹ : Rˣ)) h' :=
    Subtype.ext <| show dennisSteinSteinbergLift a b h =
      dennisSteinSteinbergLift b (-a * ((pairUnit h.symm)⁻¹ : Rˣ)) h' by
      set wm := sw n01 (-1 : Rˣ)
      have hwm_x01 : ∀ r : R, wm * gen n01 r * wm⁻¹ = gen n10 (-r) := fun r ↦ by
        simpa [uinv] using steinbergWeyl_conj_gen_same n01 (-1) r
      have hwm_x10 : ∀ r : R, wm * gen n10 r * wm⁻¹ = gen n01 (-r) := fun r ↦ by
        simpa using steinbergWeyl_conj_gen_opp n01 (-1) r
      have hwm_cor : wm * sc n01 u * wm⁻¹ = sc n01 u⁻¹ := by
        have hw_u : wm * sw n01 u * wm⁻¹ = sw n01 u⁻¹ := by
          rw [sw, steinbergWeyl, conj_mul3, hwm_x01, hwm_x10, neg_neg,
            ← steinbergWeyl_opp_word n01 u⁻¹]
          simp [uinv]
        exact (show wm * (sw n01 u * wm) * wm⁻¹ = sw n01 u⁻¹ * wm from hw_u ▸ by group)
      rw [← center_conj (dennisSteinSteinbergLift_mem_center a b h) wm]
      conv_lhs => rw [dennisSteinSteinbergLift, dennisSteinSteinbergLiftAt, ← hu_def]
      refine Eq.trans (b := (wm * tw n01 a b u * wm⁻¹) * (wm * sc n01 u * wm⁻¹)⁻¹) (by group) ?_
      rw [tw, dennisSteinTransvectionWord, conj_mul4, hwm_x10, hwm_x01, hwm_x10, hwm_x01, hwm_cor,
        dennisSteinSteinbergLift, dennisSteinSteinbergLiftAt, show dennisSteinTransvectionWord
        n01 b _ (pairUnit h') = tw n01 b _ (pairUnit h') from rfl, dennisSteinTransvectionWord_alt2
        n01 b _ h', hu', hu_symm, show uinv u⁻¹ = (u : R) by simp [uinv],
        show -(-a * uinv u) * (u : R) = a by linear_combination a * Units.mul_inv u]
      simp only [sc, neg_neg, show -(-b * ((u⁻¹ : Rˣ) : R)) = b * ((u⁻¹ : Rˣ) : R) by ring,
        show -(a * ((u⁻¹ : Rˣ) : R)) = -a * ((u⁻¹ : Rˣ) : R) by ring]
  have hadd := dennisSteinK2_dennisSteinAdd b a (-a * ((pairUnit h.symm)⁻¹ : Rˣ)) h.symm h'
  have hd0 : dennisSteinAdd b a (-a * ((pairUnit h.symm)⁻¹ : Rˣ)) = 0 := hu_symm ▸
    show a + (-a * uinv u) - b * a * (-a * uinv u) = 0 by
      linear_combination -a * (coe_pairUnit h ▸ Units.mul_inv u : (1 - a * b) * uinv u = 1)
  rwa [dennisSteinK2_congr rfl hd0 _ (isAdmissiblePair_zero_right b), dennisSteinK2_zero_right, ←
    heq_shift, mul_comm] at hadd
/-- Left-zero vanishing `⟨0, b⟩ = 1` in `PaperLib.Algebra.KTheory.AlgebraicK2 R`. -/
@[scoped simp] theorem dennisSteinK2_zero_left (b : R) : dennisSteinK2 0 b
  (isAdmissiblePair_zero_left b) = 1 := by simpa using dennisSteinK2_mul_swap 0 b _
private def cyclicElimElem {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) (hk3 : k ≠ 3) (x y
  z : R) (u : Rˣ) : SteinbergGroup R := gen hki (-z) * gen hjk.symm (-(x * z)) * sc hk3 u *
  gen hjk (-y) * gen hij (-x)
private lemma cyclicElimElem_step {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) (hi3 : i ≠
  3) (hj3 : j ≠ 3) (hk3 : k ≠ 3) (x y z : R) (h : IsAdmissiblePair (x * y) z) : cyclicElimElem hij
  hjk hki hk3 x y z (pairUnit h) = cyclicElimElem hjk hki hij hi3 y z x (pairUnit
  h.symm.mul_left.symm.mul_left) * dennisSteinSteinbergLift (x * y) z h := by
  set u := pairUnit h with hu_def
  have hu_rot : pairUnit h.symm.mul_left.symm.mul_left = u := Units.ext (((coe_pairUnit _).trans
    (by ring)).trans (coe_pairUnit h).symm)
  set z_ds := dennisSteinSteinbergLiftAt hki.symm (x * y) z h
  have hz_cent : z_ds ∈ Subgroup.center _ := dennisSteinSteinbergLiftAt_mem_center hki.symm (x * y)
    z h
  have hcor_split : sc hi3 u * z_ds = sc hk3 u * tw hki.symm (x * y) z u := by
    have hz_swap : z_ds = (sc hki.symm u)⁻¹ * tw hki.symm (x * y) z u :=
      (center_conj_inv hz_cent (sc hki.symm u)).symm.trans
        (show (sc hki.symm u)⁻¹ * (tw hki.symm (x * y) z u * (sc hki.symm u)⁻¹) * _ = _ by group)
    rw [sc, ← steinbergCoroot_mul_trans hki.symm hk3 hi3 u, hz_swap]
    group
  have hc_ik : sc hk3 u * gen hki.symm (x * y * (u : R)) = gen hki.symm (y * x) * sc hk3 u :=
    eq_mul_of_mul_inv_eq <| by
      have hc := steinbergCoroot_conj_gen_col_left hk3 hki.symm hi3 u (x * y * (u : R))
      rwa [show uinv u * (x * y * (u : R)) = y * x by linear_combination x * y * u.mul_inv] at hc
  have hc_ki : sc hk3 u * gen hki (-z * uinv u) = gen hki (-z) * sc hk3 u :=
    eq_mul_of_mul_inv_eq <| by
      have hc := steinbergCoroot_conj_gen_left hk3 hki hi3.symm u (-z * uinv u)
      rwa [show (u : R) * (-z * uinv u) = -z by linear_combination -z * u.mul_inv] at hc
  have hleft_x : gen hij (-x) * gen hki (-z) = gen hki (-z) * gen hjk.symm (-(x * z)) * gen hij
    (-x) := by
    rw [eq_mul_of_mul_inv_eq (conj_gen_step_left hij hki hjk.symm (-x) (-z)), (commute_gen hjk.symm
      hki hjk hki _ (-z)).eq, show -((-z) * (-x)) = -(x * z) by ring]
  have hc_ij := steinbergCoroot_commute_gen_of_disjoint hk3 hij hki hjk.symm hi3.symm hj3.symm u
    (-x)
  have hright_x : gen hij (-x) * gen hki.symm (-(x * y)) * gen hjk (-y) = gen hjk (-y) * gen hij
    (-x) := by
    rw [(commute_gen hij hki.symm hij.symm hki.symm (-x) (-(x * y))).eq, st_assoc,
      eq_mul_of_mul_inv_eq (conj_gen_step_right hij hjk hki.symm (-x) (-y)), show -x * -y = x * y
      by ring]
    simp only [st_assoc]
    rw [← st_assoc (gen hki.symm (-(x * y))) (gen hki.symm (x * y)), gen_mul_gen, neg_add_cancel,
      gen_zero, one_mul]
  symm
  rw [hu_rot, ← dennisSteinSteinbergLiftAt_eq hki.symm (x * y) z h]
  change cyclicElimElem hjk hki hij hi3 y z x u * z_ds = cyclicElimElem hij hjk hki hk3 x y z u
  have hmove : cyclicElimElem hjk hki hij hi3 y z x u * z_ds = gen hij (-x) * gen hki.symm (-(y *
    x)) * (sc hi3 u * z_ds) * gen hki (-z) * gen hjk (-y) := by
    rw [cyclicElimElem, st_assoc _ (gen hjk (-y)) z_ds, center_comm hz_cent (gen hjk (-y)), ←
      st_assoc _ z_ds (gen hjk (-y)), st_assoc _ (gen hki (-z)) z_ds, center_comm hz_cent (gen hki
      (-z))]
    group
  rw [hmove, hcor_split, hu_def, dennisSteinTransvectionWord_alt2 hki.symm (x * y) z h, ← hu_def,
    cyclicElimElem]
  simp only [st_assoc]
  rw [← st_assoc (gen hki z) (gen hki (-z)), gen_mul_gen, add_neg_cancel, gen_zero, one_mul, ←
    st_assoc (sc hk3 u) (gen hki.symm (x * y * (u : R))), hc_ik, st_assoc (gen hki.symm _), ←
    st_assoc (gen hki.symm (-(y * x))) (gen hki.symm (y * x)), gen_mul_gen, neg_add_cancel,
    gen_zero, one_mul, ← st_assoc (sc hk3 u) (gen hki (-z * uinv u)), hc_ki, st_assoc (gen hki
    (-z)), ← st_assoc (gen hij (-x)) (gen hki (-z)), hleft_x]
  simp only [st_assoc]
  rw [← st_assoc (gen hij (-x)) (sc hk3 u), hc_ij.symm.eq, st_assoc (sc hk3 u), ← st_assoc (gen hij
    (-x)) (gen hki.symm (-(x * y))), hright_x]
private lemma comm_rearrange {G : Type*} [CommGroup G] (p q r s : G) : p * (q * r * s) = (p * r) *
  (s * q) := by rw [mul_assoc q r s, mul_left_comm q r s, mul_comm q s, ← mul_assoc p r (s * q)]
/-- **(DS3) in `K₂(R)`**: `⟨a, b * c⟩ = ⟨a * b, c⟩ * ⟨a * c, b⟩` in `AlgebraicK2 R`. -/
theorem dennisSteinK2_mul_right (a b c : R) (h : IsAdmissiblePair a (b * c)) : dennisSteinK2 a (b *
  c) h = dennisSteinK2 (a * b) c h.mul_left * dennisSteinK2 (a * c) b h.mul_right := by
  have hca : IsAdmissiblePair (c * a) b := mul_comm c a ▸ h.mul_right
  have s1 := cyclicElimElem_step n01 n12 n20 (by decide) (by decide) (by decide) a b c h.mul_left
  have s2 := cyclicElimElem_step n12 n20 n01 (by decide) (by decide) (by decide) b c a h.symm
  have s3 := cyclicElimElem_step n20 n01 n12 (by decide) (by decide) (by decide) c a b hca
  rw [s2, s3] at s1
  have hprod1 : dennisSteinK2 (c * a) b hca * dennisSteinK2 (b * c) a h.symm * dennisSteinK2 (a *
    b) c h.mul_left = 1 := Subtype.ext (mul_left_cancel (a := cyclicElimElem n01 n12 n20 (by
    decide) a b c (pairUnit h.mul_left)) (by simpa [mul_assoc] using s1.symm))
  rw [dennisSteinK2_congr (mul_comm c a) rfl hca h.mul_right] at hprod1
  refine (mul_one (dennisSteinK2 a (b * c) h)).symm.trans (hprod1 ▸ ?_)
  exact (comm_rearrange _ _ _ _).trans (by rw [dennisSteinK2_mul_swap a (b * c) h, one_mul])
/-- **Unit specialization**: when `a ∈ Rˣ`, `⟨a, b⟩ = {a, 1 - a * b}_St` in `AlgebraicK2 R`. -/
theorem dennisSteinK2_of_unit_left (a : Rˣ) (b : R) (h : IsAdmissiblePair (a : R) b) :
  dennisSteinK2 (a : R) b h = steinbergUnitSymbol a (pairUnit h) := Subtype.ext <| show
  dennisSteinSteinbergLift (a : R) b h = (steinbergUnitSymbol a (pairUnit h) : _) by
    set u := pairUnit h with hu_def
    have hu : (u : R) = 1 - (a : R) * b := coe_pairUnit h
    have ha_mul : (a : R) * uinv a = 1 := Units.mul_inv a
    have hw_ma : gen n10 (uinv a) * gen n01 (-(a : R)) * gen n10 (uinv a) = sw n01 (-a) := by
      simpa [uinv] using steinbergWeyl_opp_word n01 (-a)
    set wma := sw n01 (-a)
    have hw_c1 : wma * gen n10 (-(uinv a * (u : R))) * wma⁻¹ = gen n01 ((a : R) * (u : R)) := by
      have hc := steinbergWeyl_conj_gen_opp n01 (-a) (-(uinv a * (u : R)))
      rwa [show -(((-a : Rˣ) : R) * ((-a : Rˣ) : R) * (-(uinv a * (u : R)))) = (a : R) * (u : R) by
        rw [Units.val_neg]
        linear_combination (a : R) * (u : R) * ha_mul] at hc
    have hw_c2 : wma * gen n01 ((a : R) * uinv u) * wma⁻¹ = gen n10 (-uinv (a * u)) := by
      have hc := steinbergWeyl_conj_gen_same n01 (-a) ((a : R) * uinv u)
      rwa [show -(uinv (-a) * uinv (-a) * ((a : R) * uinv u)) = -uinv (a * u) by
        simp only [uinv, inv_neg, Units.val_neg, mul_inv_rev, Units.val_mul]
        linear_combination -uinv a * uinv u * ha_mul] at hc
    rw [dennisSteinSteinbergLift, dennisSteinSteinbergLiftAt, ← hu_def,
      dennisSteinTransvectionWord, show -b * uinv u = -uinv (a * u) + uinv a by
        simp only [uinv, mul_inv_rev, Units.val_mul]
        linear_combination -uinv a * uinv u * hu + b * uinv u * ha_mul + uinv a * Units.mul_inv u,
      show b = uinv a + (-(uinv a * (u : R))) by linear_combination uinv a * hu - b * ha_mul,
      ← gen_mul_gen n10, ← gen_mul_gen n10]
    have hL : gen n10 (-uinv (a * u)) * gen n10 (uinv a) * gen n01 (-(a : R)) * (gen n10 (uinv a) *
      gen n10 (-(uinv a * (u : R)))) * gen n01 ((a : R) * uinv u) = gen n10 (-uinv (a * u)) * (wma
      * gen n10 (-(uinv a * (u : R))) * wma⁻¹) * (wma * gen n01 ((a : R) * uinv u) * wma⁻¹) * wma
      := hw_ma ▸ by group
    have hc1 : steinbergWeyl n01 (-1) * steinbergWeyl n01 (1 : Rˣ) = 1 :=
      (show (-1 : Rˣ) = -(1 : Rˣ) from Units.ext (by simp)) ▸ steinbergWeyl_inv n01 (1 : Rˣ) ▸
      inv_mul_cancel (steinbergWeyl n01 (1 : Rˣ))
    rw [hL, hw_c1, hw_c2, ← Units.val_mul a u, steinbergWeyl_opp_word n01 (a * u)]
    dsimp only [wma, sw]
    rw [← steinbergWeyl_inv n01 a, coe_steinbergUnitSymbol, ← mul_one (steinbergWeyl n01 (a * u)),
      ← hc1]
    refine Eq.trans (b := (steinbergWeyl n01 (a * u) * steinbergWeyl n01 (-1)) * (steinbergWeyl n01
      a * (steinbergWeyl n01 (1 : Rˣ))⁻¹)⁻¹ * (steinbergCoroot n01 u)⁻¹) (by group) ?_
    rw [steinbergWeyl_inv n01 (1 : Rˣ), ← steinbergCoroot, ← steinbergCoroot]
end SteinbergWeylAndK2
section AbstractPresentation
/-- Subgroup generated by the `(DS1)`–`(DS3)` relators on `AdmissiblePair R`. -/
def dennisSteinRelSubgroup (R : Type u) [CommRing R] : Subgroup (Multiplicative (FreeAbelianGroup
  (AdmissiblePair R))) :=
  let fg (a b : R) (h : IsAdmissiblePair a b) :=
    Multiplicative.ofAdd (FreeAbelianGroup.of (⟨(a, b), h⟩ : AdmissiblePair R))
  Subgroup.closure ({x | ∃ (a b : R) (h : IsAdmissiblePair a b), x = fg a b h * fg b a h.symm} ∪
    {x | ∃ (a b c : R) (hb : IsAdmissiblePair a b) (hc : IsAdmissiblePair a c), x = fg a b hb *
      fg a c hc * (fg a (dennisSteinAdd a b c) (hb.dennisSteinAdd hc))⁻¹} ∪ {x | ∃ (a b c : R)
      (h : IsAdmissiblePair a (b * c)), x = fg a (b * c) h * (fg (a * b) c h.mul_left *
        fg (a * c) b h.mul_right)⁻¹})
/-- **Universal Dennis–Stein presentation group** `D(R)` modulo `(DS1)`, `(DS2)`, and `(DS3)`. -/
abbrev DennisSteinGroup (R : Type u) [CommRing R] : Type u := Multiplicative (FreeAbelianGroup
  (AdmissiblePair R)) ⧸ dennisSteinRelSubgroup R
variable {R : Type u} [CommRing R]
/-- Universal Dennis–Stein symbol `⟨a, b⟩ ∈ DennisSteinGroup R` of an admissible pair `(a, b)`. -/
def sym (a b : R) (h : IsAdmissiblePair a b) : DennisSteinGroup R :=
  QuotientGroup.mk (Multiplicative.ofAdd (FreeAbelianGroup.of ⟨(a, b), h⟩))
/-- Congruence of `DennisStein.sym` under equality of entries. -/
theorem sym_congr {a₁ a₂ b₁ b₂ : R} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (h₁ : IsAdmissiblePair a₁ b₁) (h₂ : IsAdmissiblePair a₂ b₂) : sym a₁ b₁ h₁ = sym a₂ b₂ h₂ :=
  ha ▸ hb ▸ rfl
/-- **(DS1)** in `DennisSteinGroup R`: skew-symmetry `⟨a, b⟩ * ⟨b, a⟩ = 1`. -/
theorem sym_mul_swap (a b : R) (h : IsAdmissiblePair a b) : sym a b h * sym b a h.symm = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure (Or.inl (Or.inl ⟨a, b, h, rfl⟩)))
/-- **(DS2)** in `DennisSteinGroup R`: `⟨a, b⟩ * ⟨a, c⟩ = ⟨a, b + c - a * b * c⟩`. -/
theorem sym_dennisSteinAdd (a b c : R) (hb : IsAdmissiblePair a b) (hc : IsAdmissiblePair a c) :
  sym a b hb * sym a c hc = sym a (dennisSteinAdd a b c) (hb.dennisSteinAdd hc) :=
  eq_of_mul_inv_eq_one ((QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_closure (Or.inl (Or.inr ⟨a, b, c, hb, hc, rfl⟩))))
/-- **(DS3)** in `DennisSteinGroup R`: `⟨a, b * c⟩ = ⟨a * b, c⟩ * ⟨a * c, b⟩`. -/
theorem sym_mul_right (a b c : R) (h : IsAdmissiblePair a (b * c)) : sym a (b * c) h = sym (a * b)
  c h.mul_left * sym (a * c) b h.mul_right := eq_of_mul_inv_eq_one ((QuotientGroup.eq_one_iff
  _).mpr (Subgroup.subset_closure (Or.inr ⟨a, b, c, h, rfl⟩)))
/-- Universal property of `DennisSteinGroup R` into any commutative group `G`. -/
def DennisSteinGroup.lift {G : Type v} [CommGroup G] (f : (a b : R) → IsAdmissiblePair a b → G) (h1
  : ∀ a b (h : IsAdmissiblePair a b), f a b h * f b a h.symm = 1) (h2 : ∀ a b c (hb :
  IsAdmissiblePair a b) (hc : IsAdmissiblePair a c), f a b hb * f a c hc = f a (dennisSteinAdd a b
  c) (hb.dennisSteinAdd hc)) (h3 : ∀ a b c (h : IsAdmissiblePair a (b * c)), f a (b * c) h = f (a *
  b) c h.mul_left * f (a * c) b h.mul_right) : DennisSteinGroup R →* G :=
  let fh : Multiplicative (FreeAbelianGroup (AdmissiblePair R)) →* G := MonoidHom.mk' (fun x ↦
    Additive.toMul (FreeAbelianGroup.lift (fun p : AdmissiblePair R ↦ Additive.ofMul
      (f p.1.1 p.1.2 p.2)) (Multiplicative.toAdd x))) fun x y ↦ by simp
  QuotientGroup.lift (dennisSteinRelSubgroup R) fh (by
    rw [dennisSteinRelSubgroup, Subgroup.closure_le]
    rintro x ((⟨a, b, h, rfl⟩ | ⟨a, b, c, hb, hc, rfl⟩) | ⟨a, b, c, h, rfl⟩)
    · simpa [SetLike.mem_coe, MonoidHom.mem_ker, fh] using h1 a b h
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_mul, map_inv]
      exact mul_inv_eq_one.mpr (by simpa [fh] using h2 a b c hb hc)
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, map_mul]
      exact mul_inv_eq_one.mpr (by simpa [fh] using h3 a b c h))
/-- Evaluation of `DennisSteinGroup.lift` on a generator `sym a b h`. -/
@[scoped simp] theorem DennisSteinGroup.lift_sym {G : Type v} [CommGroup G] (f : (a b : R) →
  IsAdmissiblePair a b → G) (h1 : ∀ a b (h : IsAdmissiblePair a b), f a b h * f b a h.symm = 1) (h2
  : ∀ a b c (hb : IsAdmissiblePair a b) (hc : IsAdmissiblePair a c), f a b hb * f a c hc = f a
  (dennisSteinAdd a b c) (hb.dennisSteinAdd hc)) (h3 : ∀ a b c (h : IsAdmissiblePair a (b * c)), f
  a (b * c) h = f (a * b) c h.mul_left * f (a * c) b h.mul_right) (a b : R) (h : IsAdmissiblePair a
  b) : DennisSteinGroup.lift f h1 h2 h3 (sym a b h) = f a b h := by
  simp [DennisSteinGroup.lift, sym]
private def precompFree {G : Type v} [CommGroup G] (φ : DennisSteinGroup R →* G) : FreeAbelianGroup
  (AdmissiblePair R) →+ Additive G := AddMonoidHom.mk' (fun y ↦ Additive.ofMul (φ
  (QuotientGroup.mk (Multiplicative.ofAdd y)))) fun y₁ y₂ ↦ by simp [ofAdd_add, ofMul_mul]
/-- Homomorphism extensionality out of `DennisSteinGroup R`. -/
theorem DennisSteinGroup.hom_ext {G : Type v} [CommGroup G] {φ ψ : DennisSteinGroup R →* G} (h : ∀
  a b (hab : IsAdmissiblePair a b), φ (sym a b hab) = ψ (sym a b hab)) : φ = ψ :=
  DFunLike.ext φ ψ fun z ↦ (QuotientGroup.mk_surjective z).elim fun x hx ↦ hx ▸
    Additive.ofMul.injective (DFunLike.congr_fun (FreeAbelianGroup.lift.symm.injective
      (funext fun p ↦ congrArg Additive.ofMul (h p.1.1 p.1.2 p.2)) : precompFree φ = precompFree ψ)
      (Multiplicative.toAdd x))
/-- Right-unit vanishing `⟨a, 1⟩ = 1` in `DennisSteinGroup R`. -/
@[scoped simp] theorem sym_one_right (a : R) (h : IsAdmissiblePair a 1) : sym a 1 h = 1 := by
  have h11 : IsAdmissiblePair a (1 * 1) := by rwa [mul_one]
  have h3 := sym_mul_right a 1 1 h11
  rw [sym_congr rfl (mul_one 1) h11 h, sym_congr (mul_one a) rfl h11.mul_left h] at h3
  exact mul_left_cancel (h3.symm.trans (mul_one _).symm)
/-- Right-zero vanishing `⟨a, 0⟩ = 1` in `DennisSteinGroup R`. -/
@[scoped simp] theorem sym_zero_right (a : R) : sym a 0 (isAdmissiblePair_zero_right a) = 1 := by
  have h := sym_dennisSteinAdd a 0 0 (isAdmissiblePair_zero_right a) (isAdmissiblePair_zero_right a)
  rw [sym_congr (b₁ := dennisSteinAdd a 0 0) (b₂ := 0) rfl (by simp [dennisSteinAdd]) _
    (isAdmissiblePair_zero_right a)] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)
/-- Left-zero vanishing `⟨0, b⟩ = 1` in `DennisSteinGroup R`. -/
@[scoped simp] theorem sym_zero_left (b : R) : sym 0 b (isAdmissiblePair_zero_left b) = 1 :=
  by simpa using sym_mul_swap 0 b (isAdmissiblePair_zero_left b)
/-- Inverse via skew-symmetry: `⟨a, b⟩⁻¹ = ⟨b, a⟩` in `DennisSteinGroup R`. -/
theorem sym_inv_eq_swap (a b : R) (h : IsAdmissiblePair a b) : (sym a b h)⁻¹ = sym b a h.symm :=
  inv_eq_of_mul_eq_one_right (sym_mul_swap a b h)
/-- Inverse via unit-shifted second coordinate: `⟨a, b⟩⁻¹ = ⟨a, -b * (1 - a * b)⁻¹⟩`. -/
theorem sym_inv_eq_neg_mul (a b : R) (h : IsAdmissiblePair a b) : (sym a b h)⁻¹ = sym a (-b *
  ((pairUnit h)⁻¹ : Rˣ)) h.neg_mul_pairUnit_inv := inv_eq_of_mul_eq_one_right <|
  (sym_dennisSteinAdd a b _ h _).trans <| (sym_congr rfl (show b + (-b * ((pairUnit h)⁻¹ : Rˣ)) - a
  * b * (-b * ((pairUnit h)⁻¹ : Rˣ)) = 0 by linear_combination -b * (coe_pairUnit h ▸ Units.mul_inv
  (pairUnit h) : (1 - a * b) * ((pairUnit h)⁻¹ : Rˣ) = 1)) _ (isAdmissiblePair_zero_right a)).trans
  (sym_zero_right a)
/-- Covariant functoriality `DennisSteinGroup.map f : DennisSteinGroup R →* DennisSteinGroup S`. -/
def DennisSteinGroup.map {S : Type v} [CommRing S] (f : R →+* S) : DennisSteinGroup R →*
  DennisSteinGroup S := DennisSteinGroup.lift (fun a b h ↦ sym (f a) (f b) (h.map f)) (fun a b h ↦
  sym_mul_swap (f a) (f b) (h.map f)) (fun a b c hb hc ↦ (sym_dennisSteinAdd (f a) (f b) (f c)
  (hb.map f) (hc.map f)).trans (sym_congr rfl (by simp [dennisSteinAdd]) _ _)) (fun a b c h ↦ by
      have hm : IsAdmissiblePair (f a) (f b * f c) := by simpa [map_mul] using h.map f
      rw [sym_congr rfl (map_mul f b c) (h.map f) hm, sym_congr (map_mul f a b) rfl (h.mul_left.map
        f) hm.mul_left, sym_congr (map_mul f a c) rfl (h.mul_right.map f) hm.mul_right]
      exact sym_mul_right (f a) (f b) (f c) hm)
/-- Action of `DennisSteinGroup.map f` on `sym a b h`. -/
@[scoped simp] theorem DennisSteinGroup.map_sym {S : Type v} [CommRing S] (f : R →+* S) (a b : R)
  (h : IsAdmissiblePair a b) : DennisSteinGroup.map f (sym a b h) = sym (f a) (f b) (h.map f) :=
  DennisSteinGroup.lift_sym _ _ _ _ a b h
/-- Identity law `DennisSteinGroup.map (RingHom.id A) = MonoidHom.id _`. -/
@[scoped simp] theorem DennisSteinGroup.map_id (A : Type u) [CommRing A] : DennisSteinGroup.map
  (RingHom.id A) = MonoidHom.id _ := DennisSteinGroup.hom_ext fun _ _ _ ↦ by simp [map_sym]
/-- Composition law for `DennisSteinGroup.map`. -/
theorem DennisSteinGroup.map_comp {S : Type v} {T : Type w} [CommRing S] [CommRing T] (g : S →+* T)
  (f : R →+* S) : DennisSteinGroup.map (g.comp f) = (DennisSteinGroup.map g).comp
  (DennisSteinGroup.map f) := DennisSteinGroup.hom_ext fun _ _ _ ↦ by simp [map_sym]
/-- Product homomorphism `DennisSteinGroup (A × B) →* DennisSteinGroup A × DennisSteinGroup B`. -/
def DennisSteinGroup.prodHom (A : Type u) (B : Type v) [CommRing A] [CommRing B] : DennisSteinGroup
  (A × B) →* DennisSteinGroup A × DennisSteinGroup B := (DennisSteinGroup.map (RingHom.fst A
  B)).prod (DennisSteinGroup.map (RingHom.snd A B))
/-- Coordinatewise action of `DennisSteinGroup.prodHom` on `sym a b h`. -/
@[scoped simp] theorem DennisSteinGroup.prodHom_sym {S : Type v} [CommRing S] (a b : R × S) (h :
  IsAdmissiblePair a b) : DennisSteinGroup.prodHom R S (sym a b h) = (sym a.1 b.1
  (isAdmissiblePair_prod_iff.mp h).1, sym a.2 b.2 (isAdmissiblePair_prod_iff.mp h).2) := by rfl
/-- **Comparison homomorphism** `toAlgebraicK2 A : DennisSteinGroup A →* AlgebraicK2 A`. -/
noncomputable def toAlgebraicK2 (A : Type u) [CommRing A] : DennisSteinGroup A →*
  AlgebraicK2 A := DennisSteinGroup.lift dennisSteinK2 dennisSteinK2_mul_swap
  dennisSteinK2_dennisSteinAdd dennisSteinK2_mul_right
/-- `toAlgebraicK2 R` sends the universal symbol `sym a b h` to `dennisSteinK2 a b h`. -/
@[scoped simp] theorem toAlgebraicK2_sym (a b : R) (h : IsAdmissiblePair a b) :
    toAlgebraicK2 R (sym a b h) = dennisSteinK2 a b h := DennisSteinGroup.lift_sym _ _ _ _ a b h
/-- Naturality of `toAlgebraicK2` along any ring homomorphism `f : R →+* S`. -/
theorem map_comp_toAlgebraicK2 {S : Type v} [CommRing S] (f : R →+* S) :
    (PaperLib.Algebra.KTheory.AlgebraicK2.map f).comp (toAlgebraicK2 R) =
      (toAlgebraicK2 S).comp (DennisSteinGroup.map f) :=
  DennisSteinGroup.hom_ext fun a b h ↦ by
    simp [DennisSteinGroup.map_sym, toAlgebraicK2_sym, map_dennisSteinK2]
/-- Every `DennisSteinGroup R` class pushed to `R ⧸ I` vanishes under `connectingHom R I`. -/
theorem connectingHom_toAlgebraicK2_map_quotient (I : Ideal R) (z : DennisSteinGroup R) :
    PaperLib.Algebra.KTheory.RelativeSpecialK1.connectingHom R I
      (toAlgebraicK2 (R ⧸ I) (DennisSteinGroup.map (Ideal.Quotient.mk I) z)) = 1 :=
  MonoidHom.mem_ker.mp ((AlgebraicKTheory.mem_ker_connectingHom_iff_mem_range_map I _).mpr
    ⟨toAlgebraicK2 R z, DFunLike.congr_fun (map_comp_toAlgebraicK2 (Ideal.Quotient.mk I)) z⟩)
/-- Right-unit specialization `⟨a, 1⟩ = 1` in `AlgebraicK2 R` whenever `1 - a ∈ Rˣ`. -/
@[scoped simp] theorem dennisSteinK2_one_right (a : R) (h : IsAdmissiblePair a 1) : dennisSteinK2 a
  1 h = 1 := by rw [← toAlgebraicK2_sym, sym_one_right, map_one]
private lemma one_sub_unit_arg (u v : Rˣ) : 1 - (u : R) * (((u⁻¹ : Rˣ) : R) * (1 - (v : R))) =
  (v : R) := by linear_combination -(1 - (v : R)) * Units.mul_inv u
/-- Admissibility of `(u, u⁻¹ * (1 - v))` in `R` for any units `u, v ∈ Rˣ`. -/
theorem isAdmissiblePair_unit_inv_mul_one_sub (u v : Rˣ) :
    IsAdmissiblePair (u : R) (((u⁻¹ : Rˣ) : R) * (1 - (v : R))) :=
  isAdmissiblePair_iff.mpr ((one_sub_unit_arg u v).symm ▸ v.isUnit)
private lemma pairUnit_unit_arg (u v : Rˣ) :
    pairUnit (isAdmissiblePair_unit_inv_mul_one_sub u v) = v :=
  Units.ext ((coe_pairUnit _).trans (one_sub_unit_arg u v))
/-- Unit symbol `{u, v}_DS := ⟨u, u⁻¹ * (1 - v)⟩` in `DennisSteinGroup R` for `u, v ∈ Rˣ`. -/
def unitSymbol (u v : Rˣ) : DennisSteinGroup R := sym (u : R) (((u⁻¹ : Rˣ) : R) * (1 - (v : R)))
  (isAdmissiblePair_unit_inv_mul_one_sub u v)
/-- `toAlgebraicK2 R` sends `unitSymbol u v` to `steinbergUnitSymbol u v`. -/
@[scoped simp] theorem toAlgebraicK2_unitSymbol (u v : Rˣ) : toAlgebraicK2 R (unitSymbol u v) =
  steinbergUnitSymbol u v := by
  rw [unitSymbol, toAlgebraicK2_sym, dennisSteinK2_of_unit_left, pairUnit_unit_arg]
/-- When `u ∈ Rˣ`, `sym (u : R) b h = unitSymbol u (pairUnit h)` in `DennisSteinGroup R`. -/
theorem sym_of_unit_left (u : Rˣ) (b : R) (h : IsAdmissiblePair (u : R) b) : sym (u : R) b h =
  unitSymbol u (pairUnit h) := sym_congr rfl
  (coe_pairUnit h ▸ by linear_combination -b * Units.inv_mul u) h _
/-- Steinberg relation `{u, v}_DS = 1` in `DennisSteinGroup R` whenever `u + v = 1`. -/
theorem unitSymbol_eq_one_of_add_eq_one {u v : Rˣ} (huv : (u : R) + (v : R) = 1) :
    unitSymbol u v = 1 := by
  have hb1 : ((u⁻¹ : Rˣ) : R) * (1 - (v : R)) = 1 := by
    linear_combination -((u⁻¹ : Rˣ) : R) * huv + u.inv_mul
  rw [unitSymbol, sym_congr rfl hb1 _ (hb1 ▸ isAdmissiblePair_unit_inv_mul_one_sub u v),
    sym_one_right]
/-- Right multiplicativity of `DennisStein.unitSymbol` in `DennisSteinGroup R`. -/
theorem unitSymbol_mul_right (u v₁ v₂ : Rˣ) :
    unitSymbol u (v₁ * v₂) = unitSymbol u v₁ * unitSymbol u v₂ := by
  rw [unitSymbol, unitSymbol, unitSymbol, sym_dennisSteinAdd]
  exact sym_congr rfl (by
    rw [Units.val_mul, dennisSteinAdd]
    linear_combination ((u⁻¹ : Rˣ) : R) * (1 - (v₁ : R)) * (1 - (v₂ : R)) * u.mul_inv) _ _
private lemma sym_swap_unit (x : R) (u v : Rˣ) (h : IsAdmissiblePair x (u : R)) (hp : pairUnit
  h.symm = v) : sym x (u : R) h = (unitSymbol u v)⁻¹ := eq_inv_of_mul_eq_one_left (by
    simpa [sym_of_unit_left u x h.symm, hp] using sym_mul_swap x (u : R) h)
/-- Left multiplicativity of `DennisStein.unitSymbol` in `DennisSteinGroup R`. -/
theorem unitSymbol_mul_left (u₁ u₂ v : Rˣ) :
    unitSymbol (u₁ * u₂) v = unitSymbol u₁ v * unitSymbol u₂ v := by
  let a : R := (((u₁ * u₂)⁻¹ : Rˣ) : R) * (1 - (v : R))
  have habc : IsAdmissiblePair a ((u₁ : R) * (u₂ : R)) := Units.val_mul u₁ u₂ ▸
    (isAdmissiblePair_unit_inv_mul_one_sub (u₁ * u₂) v).symm
  have h3 := sym_mul_right a (u₁ : R) (u₂ : R) habc
  have he12 : sym a ((u₁ : R) * (u₂ : R)) habc = (unitSymbol (u₁ * u₂) v)⁻¹ := (sym_congr rfl
    (Units.val_mul u₁ u₂).symm habc (isAdmissiblePair_unit_inv_mul_one_sub (u₁ * u₂) v).symm).trans
    (sym_swap_unit a (u₁ * u₂) v _ (pairUnit_unit_arg (u₁ * u₂) v))
  have he2 : sym (a * (u₁ : R)) (u₂ : R) habc.mul_left = (unitSymbol u₂ v)⁻¹ := sym_swap_unit _ u₂
    v habc.mul_left (Units.ext (by
      simp only [coe_pairUnit, a, mul_inv_rev, Units.val_mul]
      linear_combination -(1 - (v : R)) * ((u₂ : R) * ((u₂⁻¹ : Rˣ) : R) * Units.inv_mul u₁ +
        Units.mul_inv u₂)))
  have he1 : sym (a * (u₂ : R)) (u₁ : R) habc.mul_right = (unitSymbol u₁ v)⁻¹ := sym_swap_unit _ u₁
    v habc.mul_right (Units.ext (by
      simp only [coe_pairUnit, a, mul_inv_rev, Units.val_mul]
      linear_combination -(1 - (v : R)) * (((u₁ : R) * ((u₁⁻¹ : Rˣ) : R)) * Units.mul_inv u₂ +
        Units.mul_inv u₁)))
  rw [he12, he2, he1, mul_comm (unitSymbol u₂ v)⁻¹, ← mul_inv] at h3
  exact inv_injective h3
/-- Canonical homomorphism `Multiplicative (MilnorKGroup A 2) →* DennisSteinGroup A`. -/
noncomputable def milnorToDennisStein (A : Type u) [CommRing A] : Multiplicative (MilnorKGroup A 2)
  →* DennisSteinGroup A :=
  let b : Additive Aˣ →+ Additive Aˣ →+ Additive (DennisSteinGroup A) := AddMonoidHom.mk' (fun u ↦
    (MonoidHom.mk' (unitSymbol (Additive.toMul u))
      (unitSymbol_mul_right (Additive.toMul u))).toAdditive) fun u₁ u₂ ↦ AddMonoidHom.ext fun v ↦
        show Additive.ofMul (unitSymbol (Additive.toMul (u₁ + u₂)) (Additive.toMul v)) = _ by
          simp [toMul_add, unitSymbol_mul_left]
  MonoidHom.mk' (fun x ↦ Additive.toMul (liftDegreeTwo b (fun u v huv ↦ (congrArg Additive.ofMul
    (unitSymbol_eq_one_of_add_eq_one huv)).trans ofMul_one) (Multiplicative.toAdd x)))
    fun x y ↦ by simp
/-- Evaluation of `milnorToDennisStein R` on `symbol₂ u v`. -/
@[scoped simp] theorem milnorToDennisStein_symbol2 (u v : Rˣ) : milnorToDennisStein R
  (Multiplicative.ofAdd (symbol₂ u v)) = unitSymbol u v := congrArg Additive.toMul
  (liftDegreeTwo_symbol₂ _ _ u v)
/-- **Loday–Milnor homomorphism** `Multiplicative (MilnorKGroup A 2) →* AlgebraicK2 A`. -/
noncomputable def milnorToAlgebraicK2 (A : Type u) [CommRing A] : Multiplicative (MilnorKGroup A 2)
  →* PaperLib.Algebra.KTheory.AlgebraicK2 A := (toAlgebraicK2 A).comp (milnorToDennisStein A)
/-- `milnorToAlgebraicK2 R` evaluates on `symbol₂ u v` to `steinbergUnitSymbol u v`. -/
@[scoped simp] theorem milnorToAlgebraicK2_symbol2 (u v : Rˣ) : milnorToAlgebraicK2 R
  (Multiplicative.ofAdd (symbol₂ u v)) = steinbergUnitSymbol u v := by
  rw [milnorToAlgebraicK2, MonoidHom.comp_apply, milnorToDennisStein_symbol2,
    toAlgebraicK2_unitSymbol]
private lemma milnorMulHom_ext {G : Type v} [CommGroup G] {φ ψ : Multiplicative (MilnorKGroup R 2)
  →* G} (h : ∀ u v : Rˣ, φ (Multiplicative.ofAdd (symbol₂ u v)) = ψ (Multiplicative.ofAdd (symbol₂
  u v))) : φ = ψ := by
  have hfg : (AddMonoidHom.mk' (fun y ↦ Additive.ofMul (φ (Multiplicative.ofAdd y))) fun a b ↦ by
      rw [ofAdd_add, map_mul, ofMul_mul]) =
    AddMonoidHom.mk' (fun y ↦ Additive.ofMul (ψ (Multiplicative.ofAdd y))) fun a b ↦ by
      rw [ofAdd_add, map_mul, ofMul_mul] :=
    hom_ext_symbol₂ fun u v ↦ congrArg Additive.ofMul (h u v)
  exact DFunLike.ext φ ψ fun x ↦ Additive.ofMul.injective (DFunLike.congr_fun hfg
    (Multiplicative.toAdd x))
/-- Naturality of `milnorToDennisStein` along `f : R →+* S`. -/
theorem map_comp_milnorToDennisStein {S : Type v} [CommRing S] (f : R →+* S) :
  (DennisSteinGroup.map f).comp (milnorToDennisStein R) = (milnorToDennisStein S).comp
  (AddMonoidHom.toMultiplicative (MilnorKGroup.map 2 f)) := milnorMulHom_ext fun u v ↦ by
    change DennisSteinGroup.map f (milnorToDennisStein R (Multiplicative.ofAdd (symbol₂ u v))) =
      milnorToDennisStein S (Multiplicative.ofAdd (MilnorKGroup.map 2 f (symbol₂ u v)))
    rw [milnorToDennisStein_symbol2, MilnorKGroup.map_symbol₂, milnorToDennisStein_symbol2,
      unitSymbol, unitSymbol, DennisSteinGroup.map_sym]
    exact sym_congr rfl (by simp) _ _
/-- **Local-ring surjectivity (Dennis–Stein 1973)**: `milnorToDennisStein A` is surjective. -/
theorem milnorToDennisStein_surjective_of_isLocalRing (A : Type u) [CommRing A] [IsLocalRing A] :
  Function.Surjective (milnorToDennisStein A) := by
  have hunit_mem : ∀ (u : Aˣ) (b : A) (h : IsAdmissiblePair (u : A) b), sym (u : A) b h ∈
    (milnorToDennisStein A).range := fun u b h ↦ ⟨Multiplicative.ofAdd (symbol₂ u (pairUnit h)), by
      rw [milnorToDennisStein_symbol2, ← sym_of_unit_left]⟩
  have hsym_mem : ∀ (a b : A) (h : IsAdmissiblePair a b), sym a b h ∈ (milnorToDennisStein A).range
    := fun a b h ↦ by
    by_cases ha : IsUnit a
    · exact hunit_mem ha.unit b h
    · have ha_max : a ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.mem_maximalIdeal a).mpr ha
      by_cases hb : IsUnit b
      · exact sym_inv_eq_swap b a h.symm ▸ Subgroup.inv_mem _ (hunit_mem hb.unit a h.symm)
      · have h1a := isAdmissiblePair_of_mem_maximalIdeal_left ha_max 1
        have h1b := isAdmissiblePair_of_mem_maximalIdeal_left ((IsLocalRing.mem_maximalIdeal b).mpr
          hb) 1
        let c : Aˣ := (pairUnit h1a)⁻¹ * (-pairUnit h1b)
        have hc_adm := isAdmissiblePair_of_mem_maximalIdeal_left ha_max (c : A)
        have hadd_eq : dennisSteinAdd a 1 (c : A) = b := by
          simp only [dennisSteinAdd, c, Units.val_mul, Units.val_neg, coe_pairUnit h1b]
          linear_combination -(1 - b * 1) * (coe_pairUnit h1a ▸ Units.mul_inv (pairUnit h1a) :
            (1 - a * 1) * _ = 1)
        have hds2 := sym_dennisSteinAdd a 1 (c : A) h1a hc_adm
        rw [sym_one_right, one_mul, sym_congr rfl hadd_eq _ h] at hds2
        exact hds2 ▸ sym_inv_eq_swap (c : A) a hc_adm.symm ▸ Subgroup.inv_mem _ (hunit_mem c a _)
  intro z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
  let S : AddSubgroup (FreeAbelianGroup (AdmissiblePair A)) := Subgroup.toAddSubgroup
    (((milnorToDennisStein A).range).comap (QuotientGroup.mk' (dennisSteinRelSubgroup A)))
  have htop : S = ⊤ := eq_top_iff.mpr fun y _ ↦ FreeAbelianGroup.induction_on (motive := fun y ↦ y
    ∈ S) y S.zero_mem (fun p ↦ hsym_mem p.1.1 p.1.2 p.2) (fun _ hp ↦ S.neg_mem hp) (fun _ _ ↦
    S.add_mem)
  exact (htop.symm ▸ trivial : Multiplicative.toAdd x ∈ S)
/-- Forward field symbol homomorphism `DennisSteinGroup F →* Multiplicative (MilnorKGroup F 2)`. -/
noncomputable def dennisSteinToMilnorField (F : Type u) [Field F] : DennisSteinGroup F →*
  Multiplicative (MilnorKGroup F 2) :=
  let uo (x : F) : Fˣ := @dite _ (x = 0) (Classical.propDecidable _) (fun _ ↦ 1)
    (fun hx ↦ Units.mk0 x hx)
  let fm (a b : F) (h : IsAdmissiblePair a b) : Multiplicative (MilnorKGroup F 2) :=
    Multiplicative.ofAdd (symbol₂ (uo a) (pairUnit h))
  DennisSteinGroup.lift fm (fun a b h ↦ by
      by_cases hab : a * b = 0
      · simp [fm, show pairUnit h = 1 from Units.ext (by simp [coe_pairUnit, hab]), show
        pairUnit h.symm = 1 from Units.ext (by simp [coe_pairUnit, mul_comm b a, hab])]
      · simp only [fm, uo, left_ne_zero_of_mul hab, right_ne_zero_of_mul hab, ↓reduceDIte,
          show pairUnit h.symm = pairUnit h from Units.ext (by simp [coe_pairUnit, mul_comm]),
          ← ofAdd_add, ← symbol₂_mul_left]
        rw [symbol₂_eq_zero_of_add_eq_one (by simp [coe_pairUnit]), ofAdd_zero])
    (fun a b c hb hc ↦ by
      dsimp only [fm]
      rw [← ofAdd_add, ← symbol₂_mul_right, pairUnit_dennisSteinAdd])
    (fun a b c h ↦ by
      by_cases habc : a * (b * c) = 0
      · simp [fm, show pairUnit h = 1 from Units.ext (by simp [coe_pairUnit, habc]), show
        pairUnit h.mul_left = 1 from Units.ext (by simp [coe_pairUnit, mul_assoc, habc]), show
        pairUnit h.mul_right = 1 from Units.ext (by
            simp [coe_pairUnit, show a * c * b = a * (b * c) by ring, habc])]
      · have ha : a ≠ 0 := left_ne_zero_of_mul habc
        have hb : b ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul habc)
        have hc : c ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul habc)
        simp only [fm, uo, ha, mul_ne_zero ha hb, mul_ne_zero ha hc, ↓reduceDIte,
          show pairUnit h.mul_left = pairUnit h from Units.ext (by simp [coe_pairUnit, mul_assoc]),
          show pairUnit h.mul_right = pairUnit h from Units.ext (((coe_pairUnit _).trans (by
          ring)).trans (coe_pairUnit h).symm), ← ofAdd_add]
        refine congrArg Multiplicative.ofAdd ?_
        let sa := symbol₂ (Units.mk0 a ha) (pairUnit h)
        let sb := symbol₂ (Units.mk0 b hb) (pairUnit h)
        let sc_m := symbol₂ (Units.mk0 c hc) (pairUnit h)
        have hst : symbol₂ (Units.mk0 a ha * Units.mk0 b hb * Units.mk0 c hc) (pairUnit h) = 0 :=
          symbol₂_eq_zero_of_add_eq_one (by
            simp only [Units.val_mul, Units.val_mk0, coe_pairUnit]
            ring)
        rw [symbol₂_mul_left, symbol₂_mul_left] at hst
        rw [show Units.mk0 (a * b) (mul_ne_zero ha hb) = Units.mk0 a ha * Units.mk0 b hb from
          Units.ext rfl, show Units.mk0 (a * c) (mul_ne_zero ha hc) = Units.mk0 a ha * Units.mk0 c
          hc from Units.ext rfl, symbol₂_mul_left, symbol₂_mul_left]
        exact (by abel : sa = -(sa + sb + sc_m) + ((sa + sb) + (sa + sc_m))).trans
          (by rw [hst, neg_zero, zero_add]))
/-- `dennisSteinToMilnorField F` is a left inverse to `milnorToDennisStein F`. -/
theorem dennisSteinToMilnorField_milnorToDennisStein (F : Type u) [Field F]
    (x : Multiplicative (MilnorKGroup F 2)) :
    dennisSteinToMilnorField F (milnorToDennisStein F x) = x :=
  DFunLike.congr_fun (milnorMulHom_ext (φ := (dennisSteinToMilnorField F).comp (milnorToDennisStein
  F)) (ψ := MonoidHom.id _) fun u v ↦ by
      change dennisSteinToMilnorField F (milnorToDennisStein F (Multiplicative.ofAdd (symbol₂ u
        v))) = Multiplicative.ofAdd (symbol₂ u v)
      rw [milnorToDennisStein_symbol2, unitSymbol, dennisSteinToMilnorField,
        DennisSteinGroup.lift_sym, pairUnit_unit_arg]
      simp [u.ne_zero]) x
/-- **Field isomorphism (Matsumoto / Dennis–Stein)**: `DennisSteinGroup F ≃* K₂^M(F)`. -/
noncomputable def dennisSteinFieldEquiv (F : Type u) [Field F] : DennisSteinGroup F ≃*
  Multiplicative (MilnorKGroup F 2) where
  toFun := dennisSteinToMilnorField F
  invFun := milnorToDennisStein F
  left_inv z := (milnorToDennisStein_surjective_of_isLocalRing F z).elim fun x hx ↦ hx ▸
    congrArg (milnorToDennisStein F) (dennisSteinToMilnorField_milnorToDennisStein F x)
  right_inv := dennisSteinToMilnorField_milnorToDennisStein F
  map_mul' := map_mul (dennisSteinToMilnorField F)
/-- Evaluation of `dennisSteinFieldEquiv F` on `sym a b h` when `a ≠ 0`. -/
@[scoped simp] theorem dennisSteinFieldEquiv_sym_of_ne_zero {F : Type u} [Field F] {a b : F}
    (ha : a ≠ 0) (h : IsAdmissiblePair a b) : dennisSteinFieldEquiv F (sym a b h) =
      Multiplicative.ofAdd (symbol₂ (Units.mk0 a ha) (pairUnit h)) := by
  change dennisSteinToMilnorField F (sym a b h) = _
  rw [dennisSteinToMilnorField, DennisSteinGroup.lift_sym]
  simp [ha]
/-- `(dennisSteinFieldEquiv F).symm` equals `milnorToDennisStein F`. -/
@[scoped simp] theorem dennisSteinFieldEquiv_symm_apply {F : Type u} [Field F] (x : Multiplicative
  (MilnorKGroup F 2)) : (dennisSteinFieldEquiv F).symm x = milnorToDennisStein F x := by rfl
end AbstractPresentation
section TameSymbolAndDedekind
open IsDedekindDomain (HeightOneSpectrum)
section DVR
open IsDiscreteValuationRing (exists_irreducible exists_units_eq_smul_zpow_of_irreducible
  eq_unit_mul_pow_irreducible)
open IsLocalRing (maximalIdeal mem_maximalIdeal residue residue_eq_zero_iff)
variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
/-- **Dennis–Stein tame homomorphism** `DennisSteinGroup K →* (IsLocalRing.ResidueField R)ˣ`. -/
noncomputable def dennisSteinTameHom : DennisSteinGroup K →* (IsLocalRing.ResidueField R)ˣ :=
  (tameHom R K).comp (dennisSteinFieldEquiv K).toMonoidHom
/-- On `sym a b h` (`a ≠ 0`), `dennisSteinTameHom R K` recovers `TauCeti.tameSymbol`. -/
@[scoped simp] theorem dennisSteinTameHom_sym_of_ne_zero {a b : K} (ha : a ≠ 0) (h :
  IsAdmissiblePair a b) : dennisSteinTameHom R K (sym a b h) = TauCeti.tameSymbol R K (Units.mk0 a
  ha) (pairUnit h) := by
  simp [dennisSteinTameHom, dennisSteinFieldEquiv_sym_of_ne_zero ha h, tameHom_ofAdd_symbol₂]
/-- Surjectivity of `dennisSteinTameHom R K` onto `(IsLocalRing.ResidueField R)ˣ`. -/
theorem dennisSteinTameHom_surjective : Function.Surjective (dennisSteinTameHom R K) :=
  (tameHom_surjective R K).comp (dennisSteinFieldEquiv K).surjective
/-- `MilnorKTheory.tameHom R K` vanishes on the image of `MilnorKGroup R 2`. -/
theorem tameHom_comp_milnorMap_eq_one : (tameHom R K).comp (AddMonoidHom.toMultiplicative
  (MilnorKGroup.map 2 (algebraMap R K))) = 1 := milnorMulHom_ext fun u w ↦
    (congrArg (tameHom R K ∘ Multiplicative.ofAdd)
      (MilnorKGroup.map_symbol₂ (algebraMap R K) u w)).trans (tameHom_units_map R K u w)
/-- `dennisSteinTameHom R K` vanishes on the image of `DennisSteinGroup R`. -/
theorem dennisSteinTameHom_comp_map_eq_one : (dennisSteinTameHom R K).comp (DennisSteinGroup.map
  (algebraMap R K)) = 1 := DFunLike.ext _ _ fun z ↦
    (milnorToDennisStein_surjective_of_isLocalRing R z).elim fun x hx ↦ hx ▸ by
      have hnat := DFunLike.congr_fun (map_comp_milnorToDennisStein (algebraMap R K)) x
      simp only [MonoidHom.comp_apply] at hnat ⊢
      rw [hnat, dennisSteinTameHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ←
        dennisSteinFieldEquiv_symm_apply, MulEquiv.apply_symm_apply]
      exact DFunLike.congr_fun (tameHom_comp_milnorMap_eq_one R K) x
/-- **Tame Kernel Generation**: `ker(tameHom R K) = range(MilnorKGroup R 2 → K₂^M(K))`. -/
theorem ker_tameHom_eq_range_milnorMap : (tameHom R K).ker = (AddMonoidHom.toMultiplicative
  (MilnorKGroup.map 2 (algebraMap R K))).range := by
  refine le_antisymm (fun x hx ↦ ?_) fun _ ⟨z, hz⟩ ↦ hz ▸ DFunLike.congr_fun
    (tameHom_comp_milnorMap_eq_one R K) z
  let U : AddSubgroup (MilnorKGroup K 2) := (MilnorKGroup.map 2 (algebraMap R K)).range
  suffices hy : Multiplicative.toAdd x ∈ U from hy.elim fun z hz ↦ ⟨Multiplicative.ofAdd z,
    Multiplicative.toAdd.injective hz⟩
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  have hπ : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  let π : Kˣ := Units.mk0 (algebraMap R K ϖ) hπ
  let ι : Rˣ →* Kˣ := Units.map (algebraMap R K : R →* K)
  have huU : ∀ u w : Rˣ, symbol₂ (ι u) (ι w) ∈ U := fun u w ↦ ⟨symbol₂ u w,
    MilnorKGroup.map_symbol₂ (algebraMap R K) u w⟩
  have hsym_decomp : ∀ a b : Kˣ, ∃ t : Rˣ, symbol₂ a b - symbol₂ (ι t) π ∈ U := fun a b ↦ by
    obtain ⟨α, u, ha_s⟩ := exists_units_eq_smul_zpow_of_irreducible hϖ a.ne_zero
    obtain ⟨β, w, hb_s⟩ := exists_units_eq_smul_zpow_of_irreducible hϖ b.ne_zero
    have ht3 : symbol₂ (π ^ α) (ι w) = symbol₂ (ι (w ^ (-α))) π := by
      rw [symbol₂_zpow_left, symbol₂_symm π (ι w), zsmul_neg, ← neg_zsmul, ← symbol₂_zpow_left,
        map_zpow]
    have ht4 : symbol₂ (π ^ α) (π ^ β) = symbol₂ (ι ((-1 : Rˣ) ^ (-(α * β)))) π := by
      rw [symbol₂_zpow_left, symbol₂_zpow_right, smul_smul, symbol₂_self_eq_neg_one π, symbol₂_symm
        π (-1), zsmul_neg, ← neg_zsmul, ← symbol₂_zpow_left, map_zpow, show ι (-1 : Rˣ) = (-1 : Kˣ)
        from Units.ext (by simp [ι])]
    refine ⟨u ^ β * w ^ (-α) * (-1 : Rˣ) ^ (-(α * β)), ?_⟩
    rw [show a = ι u * π ^ α from Units.ext (by simpa [ι, π, Units.smul_def, Algebra.smul_def]
        using ha_s),
      show b = ι w * π ^ β from Units.ext (by simpa [ι, π, Units.smul_def, Algebra.smul_def]
        using hb_s), symbol₂_mul_left, symbol₂_mul_right, symbol₂_mul_right,
      show symbol₂ (ι u) (π ^ β) = symbol₂ (ι (u ^ β)) π by
        rw [symbol₂_zpow_right, ← symbol₂_zpow_left, map_zpow],
      ht3, ht4, map_mul, map_mul, symbol₂_mul_left, symbol₂_mul_left]
    convert huU u w using 1
    abel
  have hdecomp : ∀ y : MilnorKGroup K 2, ∃ t : Rˣ, y - symbol₂ (ι t) π ∈ U := fun y ↦ by
    have hmem : y ∈ AddSubgroup.closure (Set.range fun p : Kˣ × Kˣ ↦ symbol₂ p.1 p.2) :=
      span_symbol₂_eq_top (R := K) ▸ trivial
    induction hmem using AddSubgroup.closure_induction with
    | mem _ hp => exact hp.elim fun p hp' ↦ hp' ▸ hsym_decomp p.1 p.2
    | zero => exact ⟨1, by simp⟩
    | add y₁ y₂ _ _ ih₁ ih₂ => exact ih₁.elim fun t₁ ht₁ ↦ ih₂.elim fun t₂ ht₂ ↦ ⟨t₁ * t₂, by
        rw [map_mul, symbol₂_mul_left]
        convert U.add_mem ht₁ ht₂ using 1
        abel⟩
    | neg y₁ _ ih => exact ih.elim fun t ht ↦ ⟨t⁻¹, by
        rw [map_inv, symbol₂_inv_left]
        convert U.neg_mem ht using 1
        abel⟩
  have hϖ_max : ϖ ∈ maximalIdeal R := (mem_maximalIdeal ϖ).mpr hϖ.not_isUnit
  have hm_unit : ∀ (m : ℕ) (r : R), IsUnit (1 - r * ϖ ^ (m + 1)) := fun m r ↦
    pow_succ ϖ m ▸ mul_assoc r (ϖ ^ m) ϖ ▸ isAdmissiblePair_of_mem_maximalIdeal_right (r * ϖ ^ m)
      hϖ_max
  have h1mod : ∀ (m : ℕ) (w : Rˣ), symbol₂ (ι (hm_unit m w).unit) π ∈ U := fun m w ↦ by
    induction m generalizing w with
    | zero =>
      have hst : symbol₂ (ι (hm_unit 0 w).unit) (ι w * π) = 0 :=
        symbol₂_eq_zero_of_add_eq_one (by simp [ι, π])
      rw [symbol₂_mul_right] at hst
      exact eq_neg_of_add_eq_zero_right hst ▸ U.neg_mem (huU (hm_unit 0 w).unit w)
    | succ m ih =>
      let u₁ : Rˣ := (hm_unit m w).unit
      let w' : Rˣ := -(u₁⁻¹ * w * (hm_unit 0 1).unit)
      have hprod : (hm_unit (m + 1) w).unit = u₁ * (hm_unit m w').unit := Units.ext (by
        rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec]
        simp only [w', Units.val_mul, Units.val_neg, IsUnit.unit_spec]
        linear_combination -(w : R) * (1 - ϖ) * ϖ ^ (m + 1) *
          (IsUnit.unit_spec (hm_unit m w) ▸ Units.mul_inv u₁ : (1 - (w : R) * ϖ ^ (m + 1)) * _ = 1))
      rw [hprod, map_mul, symbol₂_mul_left]
      exact U.add_mem (ih w) (ih w')
  obtain ⟨t, ht⟩ := hdecomp (Multiplicative.toAdd x)
  have hU_ker : ∀ u₀ ∈ U, tameHom R K (Multiplicative.ofAdd u₀) = 1 := fun _ ⟨z, hz⟩ ↦ hz ▸
    DFunLike.congr_fun (tameHom_comp_milnorMap_eq_one R K) (Multiplicative.ofAdd z)
  have ht_tame : tameHom R K (Multiplicative.ofAdd (symbol₂ (ι t) π)) = 1 := by
    have hx1 : tameHom R K (Multiplicative.ofAdd (Multiplicative.toAdd x)) = 1 := by simpa using hx
    rwa [show Multiplicative.ofAdd (Multiplicative.toAdd x) = Multiplicative.ofAdd
      (Multiplicative.toAdd x - symbol₂ (ι t) π) * Multiplicative.ofAdd (symbol₂ (ι t) π) by rw [←
      ofAdd_add, sub_add_cancel], map_mul, hU_ker _ ht, one_mul] at hx1
  rw [tameHom_unit_irreducible R K t hϖ hπ] at ht_tame
  have hmax : 1 - (t : R) ∈ maximalIdeal R := (residue_eq_zero_iff _).mp (by
    rw [map_sub, map_one, show residue R (t : R) = 1 from congrArg Units.val ht_tame, sub_self])
  have ht_mem : symbol₂ (ι t) π ∈ U := by
    by_cases h0 : 1 - (t : R) = 0
    · rw [show t = 1 from Units.ext (sub_eq_zero.mp h0).symm, map_one, symbol₂_one_left]
      exact U.zero_mem
    · obtain ⟨k, w, hkw⟩ := eq_unit_mul_pow_irreducible h0 hϖ
      have hk0 : k ≠ 0 := fun hk ↦ ((mem_maximalIdeal (1 - (t : R))).mp hmax) (by
        rw [hk, pow_zero, mul_one] at hkw
        exact hkw ▸ w.isUnit)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [Nat.succ_eq_add_one] at hkw
      exact (Units.ext ((IsUnit.unit_spec _).trans (by linear_combination hkw)).symm :
        t = (hm_unit m w).unit) ▸ h1mod m w
  simpa using U.add_mem ht ht_mem
/-- **Dennis–Stein Tame Kernel Generation**: `ker(dennisSteinTameHom R K) = range(map)`. -/
theorem ker_dennisSteinTameHom_eq_range_map : (dennisSteinTameHom R K).ker = (DennisSteinGroup.map
  (algebraMap R K)).range := by
  refine le_antisymm (fun z hz ↦ ?_) fun _ ⟨z, hz⟩ ↦ hz ▸ DFunLike.congr_fun
    (dennisSteinTameHom_comp_map_eq_one R K) z
  obtain ⟨x, hx⟩ := (ker_tameHom_eq_range_milnorMap R K).le hz
  refine ⟨milnorToDennisStein R x, ?_⟩
  have hnat := DFunLike.congr_fun (map_comp_milnorToDennisStein (algebraMap R K)) x
  simp only [MonoidHom.comp_apply] at hnat
  rw [hnat, hx, ← dennisSteinFieldEquiv_symm_apply]
  exact (dennisSteinFieldEquiv K).symm_apply_apply z
end DVR
section DedekindAndNumberFields
variable (A : Type u) [CommRing A] [IsDedekindDomain A]
  (F : Type v) [Field F] [Algebra A F] [IsFractionRing A F] (v : HeightOneSpectrum A)
/-- Canonical ring embedding `Localization.AtPrime v.asIdeal →+* F` at a height-one prime `v`. -/
noncomputable def heightOneLocalizationToField : Localization.AtPrime v.asIdeal →+* F :=
  IsLocalization.lift fun y : v.asIdeal.primeCompl ↦ isUnit_iff_ne_zero.mpr ((map_ne_zero_iff
  (algebraMap A F) (IsFractionRing.injective A F)).mpr (nonZeroDivisors.ne_zero
  (v.asIdeal.primeCompl_le_nonZeroDivisors y.2)))
/-- `F` is a fraction ring of `A_v` via `heightOneLocalizationToField A F v`. -/
theorem isFractionRing_heightOneLocalization : @IsFractionRing (Localization.AtPrime v.asIdeal) _
    F _ (heightOneLocalizationToField A F v).toAlgebra :=
  @IsFractionRing.isFractionRing_of_isDomain_of_isLocalization A _ v.asIdeal.primeCompl _
    (Localization.AtPrime v.asIdeal) F _ _ _ _ (heightOneLocalizationToField A F v).toAlgebra
    (@IsScalarTower.of_algebraMap_eq A (Localization.AtPrime v.asIdeal) F _ _ _ _
      (heightOneLocalizationToField A F v).toAlgebra _ fun x ↦ (IsLocalization.lift_eq _ x).symm)
    _ _
/-- **Dennis–Stein tame homomorphism at a height-one prime** `v` of a Dedekind domain `A`. -/
noncomputable def heightOneTameHom : DennisSteinGroup F →* (IsLocalRing.ResidueField
  (Localization.AtPrime v.asIdeal))ˣ := @dennisSteinTameHom _ _ _
  (IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A v.ne_bot _) F _
  (heightOneLocalizationToField A F v).toAlgebra (isFractionRing_heightOneLocalization A F v)
/-- Surjectivity of `heightOneTameHom A F v` onto the residue field units at `v`. -/
theorem heightOneTameHom_surjective : Function.Surjective (heightOneTameHom A F v) :=
  @dennisSteinTameHom_surjective _ _ _
    (IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A v.ne_bot _) F _
    (heightOneLocalizationToField A F v).toAlgebra (isFractionRing_heightOneLocalization A F v)
/-- Kernel of `heightOneTameHom A F v` equals `range(DennisSteinGroup.map (A_v →+* F))`. -/
theorem ker_heightOneTameHom_eq_range : (heightOneTameHom A F v).ker =
  (DennisSteinGroup.map (heightOneLocalizationToField A F v)).range :=
  @ker_dennisSteinTameHom_eq_range_map _ _ _
    (IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A v.ne_bot _) F _
    (heightOneLocalizationToField A F v).toAlgebra (isFractionRing_heightOneLocalization A F v)
/-- Bass stable range `2` for the DVR localization `A_v` at any height-one prime `v`. -/
theorem hasStableRange_two_heightOneLocalization :
    Ring.HasStableRange 2 (Localization.AtPrime v.asIdeal) :=
  AlgebraicKTheory.hasStableRange_two_of_isLocalization_isDedekindDomain A v.asIdeal.primeCompl _
end DedekindAndNumberFields
variable (K : Type u) [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))
/-- Embedding `(𝓞 K)_w →+* K` of the local ring at any finite place `w` of a number field `K`. -/
noncomputable def numberFieldLocalToField : Localization.AtPrime w.asIdeal →+* K :=
  heightOneLocalizationToField (𝓞 K) K w
/-- Dennis–Stein tame homomorphism at a finite place `w` of an arbitrary number field `K`. -/
noncomputable def numberFieldTameHom :
    DennisSteinGroup K →* (IsLocalRing.ResidueField (Localization.AtPrime w.asIdeal))ˣ :=
  heightOneTameHom (𝓞 K) K w
/-- Surjectivity of `numberFieldTameHom K w` at every finite place `w` of a number field `K`. -/
theorem numberFieldTameHom_surjective : Function.Surjective (numberFieldTameHom K w) :=
  heightOneTameHom_surjective (𝓞 K) K w
/-- **Local Tame Kernel Generation for Number Fields** at `w : HeightOneSpectrum (𝓞 K)`. -/
theorem ker_numberFieldTameHom_eq_range :
    (numberFieldTameHom K w).ker = (DennisSteinGroup.map (numberFieldLocalToField K w)).range :=
  ker_heightOneTameHom_eq_range (𝓞 K) K w
end TameSymbolAndDedekind
/-- Ground admissible pair `(2, 1)` in `ℤ`, with `1 - 2 * 1 = -1 ∈ ℤˣ`. -/
def intNonUnitPair : AdmissiblePair ℤ := ⟨(2, 1), ⟨-1, rfl⟩⟩
/-- Ground Steinberg word `H_{01}(2, 1)` in `PaperLib.Algebra.KTheory.SteinbergGroup ℤ`. -/
def intDennisSteinWord : PaperLib.Algebra.KTheory.SteinbergGroup ℤ :=
  dennisSteinTransvectionWord Nat.zero_ne_one 2 1 (-1)
/-- Ground Dennis–Stein symbol `⟨2, 1⟩ ∈ DennisSteinGroup ℤ`. -/
def intNonUnitSym : DennisSteinGroup ℤ := sym 2 1 intNonUnitPair.2
/-- Admissibility of `((2, 0), (1, 3))` in the rank-`2` product ring `Fin 2 → ℤ`. -/
theorem isAdmissiblePair_vecTwoInt : IsAdmissiblePair (![2, 0] : Fin 2 → ℤ) ![1, 3] :=
  have h : (![-1, 1] : Fin 2 → ℤ) * ![-1, 1] = 1 :=
    funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.cases rfl (fun z ↦ Fin.elim0 z) j) i
  ⟨⟨![-1, 1], ![-1, 1], h, h⟩,
    funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.cases rfl (fun z ↦ Fin.elim0 z) j) i⟩
/-- Closed rank-`2` admissible pair in `AdmissiblePair (Fin 2 → ℤ)`. -/
def vecTwoAdmissiblePair : AdmissiblePair (Fin 2 → ℤ) :=
  ⟨(![2, 0], ![1, 3]), isAdmissiblePair_vecTwoInt⟩
/-- Closed rank-`2` universal Dennis–Stein symbol in `DennisSteinGroup (Fin 2 → ℤ)`. -/
def vecTwoDennisSteinSym : DennisSteinGroup (Fin 2 → ℤ) :=
  sym ![2, 0] ![1, 3] isAdmissiblePair_vecTwoInt
/-- Admissibility of `((2, 4, 0), (1, 0, 5))` in the rank-`3` product ring `Fin 3 → ℤ`. -/
theorem isAdmissiblePair_vecThreeInt : IsAdmissiblePair (![2, 4, 0] : Fin 3 → ℤ) ![1, 0, 5] :=
  have h : (![-1, 1, 1] : Fin 3 → ℤ) * ![-1, 1, 1] = 1 :=
    funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.cases rfl
      (fun z ↦ Fin.elim0 z) k) j) i
  ⟨⟨![-1, 1, 1], ![-1, 1, 1], h, h⟩, funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.cases rfl
    (fun k ↦ Fin.cases rfl (fun z ↦ Fin.elim0 z) k) j) i⟩
/-- Closed rank-`3` admissible pair in `AdmissiblePair (Fin 3 → ℤ)`. -/
def vecThreeAdmissiblePair : AdmissiblePair (Fin 3 → ℤ) :=
  ⟨(![2, 4, 0], ![1, 0, 5]), isAdmissiblePair_vecThreeInt⟩
/-- Closed rank-`3` universal Dennis–Stein symbol in `DennisSteinGroup (Fin 3 → ℤ)`. -/
def vecThreeDennisSteinSym : DennisSteinGroup (Fin 3 → ℤ) :=
  sym ![2, 4, 0] ![1, 0, 5] isAdmissiblePair_vecThreeInt
/-- The first entry `2` of `intNonUnitPair` is not a unit of `ℤ`. -/
theorem not_isUnit_fst_intNonUnitPair : ¬ IsUnit intNonUnitPair.1.1 :=
  mt Int.isUnit_iff.mp (by decide)
/-- Existence of an admissible Dennis–Stein pair in `ℤ` whose entries are not units. -/
theorem exists_nonUnit_admissiblePair_int : ∃ a b : ℤ, ¬ IsUnit a ∧ IsAdmissiblePair a b :=
  ⟨2, 1, not_isUnit_fst_intNonUnitPair, intNonUnitPair.2⟩
/-- Sharpness of the Jacobson radical hypothesis: `(3, 1)` in `ℤ` is not admissible. -/
theorem not_isAdmissiblePair_three_one_int : ¬ IsAdmissiblePair (3 : ℤ) 1 :=
  mt Int.isUnit_iff.mp (by decide)
/-- Existence of nonzero integers failing `IsAdmissiblePair`. -/
theorem exists_not_isAdmissiblePair_int : ∃ a b : ℤ, a ≠ 0 ∧ ¬ IsAdmissiblePair a b :=
  ⟨3, 1, by decide, not_isAdmissiblePair_three_one_int⟩
/-- Ground height-one prime ideal `(3) ∈ HeightOneSpectrum ℤ`. -/
def heightOneThreeInt : IsDedekindDomain.HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(3 : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by decide)).mpr Int.prime_three
  ne_bot := mt Ideal.span_singleton_eq_bot.mp (by decide)
/-- Rational pair `(-1, 2)` is admissible in `ℚ` since `1 - (-1) * 2 = 3 ∈ ℚˣ`. -/
theorem isAdmissiblePair_neg_one_two_rat : IsAdmissiblePair (-1 : ℚ) 2 :=
  ⟨Units.mk0 3 (by norm_num), by norm_num⟩
/-- Closed rational Dennis–Stein symbol `⟨-1, 2⟩ ∈ DennisSteinGroup ℚ`. -/
def ratThreeAdicSym : DennisSteinGroup ℚ := sym (-1 : ℚ) 2 isAdmissiblePair_neg_one_two_rat
/-- Non-triviality of the `3`-adic Dennis–Stein tame map on `ratThreeAdicSym`. -/
theorem heightOneTameHom_neg_one_two_ne_one :
    heightOneTameHom ℤ ℚ heightOneThreeInt ratThreeAdicSym ≠ 1 := by
  let R₃ := Localization.AtPrime heightOneThreeInt.asIdeal
  let ι := heightOneLocalizationToField ℤ ℚ heightOneThreeInt
  have hdvr := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ
    heightOneThreeInt.ne_bot R₃
  have hfrac := isFractionRing_heightOneLocalization ℤ ℚ heightOneThreeInt
  let π₀ : R₃ := algebraMap ℤ R₃ 3
  have hπ₀_ne : π₀ ≠ 0 := (map_ne_zero_iff (algebraMap ℤ R₃) (IsLocalization.injective R₃
    heightOneThreeInt.asIdeal.primeCompl_le_nonZeroDivisors)).mpr (by decide)
  have hmax : Ideal.span {π₀} = IsLocalRing.maximalIdeal R₃ := (Set.image_singleton ▸
    Ideal.map_span (algebraMap ℤ R₃) {(3 : ℤ)}).symm.trans Localization.AtPrime.map_eq_maximalIdeal
  have hϖ : Irreducible π₀ := ((Ideal.span_singleton_prime hπ₀_ne).mp (hmax.symm ▸
    (IsLocalRing.maximalIdeal.isMaximal R₃).isPrime)).irreducible
  have hι3 : ι π₀ = (3 : ℚ) := (IsLocalization.lift_eq _ (3 : ℤ)).trans (by norm_num)
  have hπ : ι π₀ ≠ 0 := hι3 ▸ by norm_num
  rw [show heightOneTameHom ℤ ℚ heightOneThreeInt ratThreeAdicSym =
      (-1 : (IsLocalRing.ResidueField R₃)ˣ) by
    change @dennisSteinTameHom R₃ _ _ hdvr ℚ _ ι.toAlgebra hfrac _ = -1
    rw [ratThreeAdicSym, @dennisSteinTameHom_sym_of_ne_zero R₃ _ _ hdvr ℚ _ ι.toAlgebra hfrac
        (-1) 2 (by norm_num), show Units.mk0 (-1 : ℚ) (by norm_num) =
        Units.map (ι : R₃ →* ℚ) (-1 : R₃ˣ) from Units.ext (by simp),
      show pairUnit isAdmissiblePair_neg_one_two_rat = Units.mk0 (ι π₀) hπ from
        Units.ext ((coe_pairUnit _).trans ((by norm_num : (1 : ℚ) - -1 * 2 = 3).trans hι3.symm))]
    exact (@TauCeti.tameSymbol_unit_irreducible R₃ _ _ hdvr ℚ _ ι.toAlgebra hfrac (-1) π₀ hϖ
      hπ).trans (Units.ext (by simp))]
  refine fun h1 ↦ ((IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp
    (by rw [show (-2 : ℤ) = -1 - 1 by decide, map_sub, map_neg, map_one, map_sub, map_neg, map_one,
      show (-1 : IsLocalRing.ResidueField R₃) = 1 from congrArg Units.val h1, sub_self] :
        IsLocalRing.residue R₃ (algebraMap ℤ R₃ (-2)) = 0)))
    (IsLocalization.map_units R₃ (⟨-2, mt Ideal.mem_span_singleton.mp (by decide)⟩ :
      heightOneThreeInt.asIdeal.primeCompl))
/-- The `3`-adic Dennis–Stein tame kernel in `DennisSteinGroup ℚ` is a proper subgroup. -/
theorem ker_heightOneTameHom_three_ne_top : (heightOneTameHom ℤ ℚ heightOneThreeInt).ker ≠ ⊤ :=
  fun htop ↦ heightOneTameHom_neg_one_two_ne_one (MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top _))
/-- `DennisSteinGroup ℚ` is a nontrivial group. -/
theorem nontrivial_dennisSteinGroup_rat : Nontrivial (DennisSteinGroup ℚ) :=
  ⟨⟨ratThreeAdicSym, 1, fun h ↦ heightOneTameHom_neg_one_two_ne_one (by rw [h, map_one])⟩⟩
end DennisStein
