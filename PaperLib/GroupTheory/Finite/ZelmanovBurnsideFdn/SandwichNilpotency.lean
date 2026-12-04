module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.IdealOperations
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Lie.Submodule
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic
public import PaperLib.GroupTheory.Finite.ZelmanovBurnsideFdn.KostrikinLieRing

public section

namespace PaperLib.GroupTheory.Finite.ZelmanovBurnsideFdn.SandwichNilpotency

open PaperLib.GroupTheory.Finite.ZelmanovBurnsideFdn.KostrikinLieRing

/-! ## Section 1: Sandwich Elements and Thick Sandwiches -/

/-- Iterated adjoint operator along a list of elements:
`adWord R L [x₁, ..., xₖ] y = ⁅x₁, ⁅..., ⁅xₖ, y⁆...⁆⁆`. -/
@[expose] def adWord (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    List L → L →ₗ[R] L
  | [] => LinearMap.id
  | x :: xs => (LieAlgebra.ad R L x).comp (adWord R L xs)

@[simp]
private lemma adWord_nil {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (y : L) :
    adWord R L [] y = y := rfl

@[simp]
private lemma adWord_cons {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x : L) (xs : List L) (y : L) :
    adWord R L (x :: xs) y = ⁅x, adWord R L xs y⁆ := rfl

private lemma adWord_append {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (xs ys : List L) (y : L) :
    adWord R L (xs ++ ys) y = adWord R L xs (adWord R L ys y) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [adWord_cons, ih]

/-- A (thin) sandwich element in a Lie algebra `L` over `R` satisfies
`(ad a)^2 = 0` and `ad a ∘ ad x ∘ ad a = 0` for all `x ∈ L`. -/
@[expose] def IsSandwich (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] (a : L) : Prop :=
  LieAlgebra.IsAdSquareZero R L a ∧ ∀ x y : L, ⁅a, ⁅x, ⁅a, y⁆⁆⁆ = 0

/-- A thick sandwich of thickness `m` in a Lie algebra `L` satisfies
`ad a ∘ ad x₁ ∘ ⋯ ∘ ad xₖ ∘ ad a = 0` for all `k ≤ m`. -/
@[expose] def IsThickSandwich (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (m : ℕ) (a : L) : Prop :=
  ∀ (xs : List L), xs.length ≤ m → ∀ y : L, ⁅a, adWord R L xs ⁅a, y⁆⁆ = 0

lemma isThickSandwich_zero_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (a : L) : IsThickSandwich R L 0 a ↔ LieAlgebra.IsAdSquareZero R L a := by
  rw [LieAlgebra.isAdSquareZero_iff_forall_lie_lie_left]
  constructor
  · intro h y
    simpa using h [] le_rfl y
  · intro h xs hxs y
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hxs)
    subst hnil
    simpa using h y

lemma isThickSandwich_one_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (a : L) : IsThickSandwich R L 1 a ↔ IsSandwich R L a := by
  constructor
  · intro h
    refine ⟨(isThickSandwich_zero_iff a).mp (fun xs hxs y => h xs (by omega) y), ?_⟩
    intro x y
    simpa using h [x] (by simp) y
  · rintro ⟨h0, h1⟩ xs hxs y
    match xs with
    | [] => exact (isThickSandwich_zero_iff a).mpr h0 [] (by simp) y
    | [x] => simpa using h1 x y
    | _ :: _ :: _ => simp at hxs

private lemma isThickSandwich_mono {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {k m : ℕ} (a : L) (hkm : k ≤ m) (ha : IsThickSandwich R L m a) :
    IsThickSandwich R L k a :=
  fun xs hxs => ha xs (hxs.trans hkm)

/-- Over a commutative ring in which `2` is invertible, every `ad`-square-zero element
is a sandwich element. -/
theorem isSandwich_of_isAdSquareZero_of_invertible_two
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Invertible (2 : R)]
    (a : L) (ha : LieAlgebra.IsAdSquareZero R L a) : IsSandwich R L a := by
  refine ⟨ha, fun x y => ?_⟩
  rw [adSquareZero_triple_eq_bracket ha x y]
  have h2 : (2 : R) • ⁅⁅a, x⁆, ⁅a, y⁆⁆ = 0 := by
    rw [← Nat.cast_ofNat, Nat.cast_smul_eq_nsmul]
    exact adSquareZero_two_nsmul_bracket ha x y
  calc ⁅⁅a, x⁆, ⁅a, y⁆⁆
      = (⅟(2 : R) * (2 : R)) • ⁅⁅a, x⁆, ⁅a, y⁆⁆ := by rw [invOf_mul_self, one_smul]
    _ = ⅟(2 : R) • ((2 : R) • ⁅⁅a, x⁆, ⁅a, y⁆⁆) := by rw [mul_smul]
    _ = 0 := by rw [h2, smul_zero]

/-- Over a field of odd prime characteristic, every `ad`-square-zero element is a sandwich. -/
theorem isSandwich_of_isAdSquareZero_of_odd_prime
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) [CharP K p]
    (a : L) (ha : LieAlgebra.IsAdSquareZero K L a) : IsSandwich K L a :=
  ⟨ha, adSquareZero_triple_eq_zero_of_odd_prime hp hp2 ha⟩

/-- The image of `ad a` for a sandwich element `a` is an abelian Lie subalgebra. -/
theorem ad_range_isLieAbelian_of_isSandwich
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (a : L) (ha : IsSandwich R L a) (x y : L) :
    ⁅⁅a, x⁆, ⁅a, y⁆⁆ = 0 := by
  rw [← adSquareZero_triple_eq_bracket ha.1 x y]
  exact ha.2 x y

/-- The fundamental sandwich square identity: for any sandwich `a`,
`(ad ⁅a, x⁆)^2 y = - ⁅a, ⁅x, ⁅x, ⁅a, y⁆⁆⁆⁆`. -/
theorem ad_bracket_sq_of_isSandwich
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (a : L) (ha : IsSandwich R L a) (x y : L) :
    ⁅⁅a, x⁆, ⁅⁅a, x⁆, y⁆⁆ = -⁅a, ⁅x, ⁅x, ⁅a, y⁆⁆⁆⁆ := by
  have h0 : ∀ z : L, ⁅a, ⁅a, z⁆⁆ = 0 :=
    LieAlgebra.isAdSquareZero_iff_forall_lie_lie_left.mp ha.1
  rw [lie_lie, lie_lie]
  simp [lie_sub, h0, ha.2]

/-- Bracketing a thick sandwich of thickness `m + 2` with an arbitrary element produces
a thick sandwich of thickness `m`. -/
theorem isThickSandwich_bracket_of_isThickSandwich
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {m : ℕ} (a : L) (ha : IsThickSandwich R L (m + 2) a) (x : L) :
    IsThickSandwich R L m ⁅a, x⁆ := by
  intro xs hxs y
  have hax : ∀ z : L, ⁅⁅a, x⁆, z⁆ = ⁅a, ⁅x, z⁆⁆ - ⁅x, ⁅a, z⁆⁆ :=
    fun z => eq_sub_of_add_eq (leibniz_lie a x z).symm
  have h1 : ⁅a, adWord R L xs ⁅a, ⁅x, y⁆⁆⁆ = 0 :=
    ha xs (by omega) ⁅x, y⁆
  have h2 : ⁅a, adWord R L xs ⁅x, ⁅a, y⁆⁆⁆ = 0 := by
    have := ha (xs ++ [x]) (by simp; omega) y
    simpa [adWord_append] using this
  have h3 : ⁅a, ⁅x, adWord R L xs ⁅a, ⁅x, y⁆⁆⁆⁆ = 0 :=
    ha (x :: xs) (by simp; omega) ⁅x, y⁆
  have h4 : ⁅a, ⁅x, adWord R L xs ⁅x, ⁅a, y⁆⁆⁆⁆ = 0 := by
    have := ha (x :: (xs ++ [x])) (by simp; omega) y
    simpa [adWord_append] using this
  rw [hax y, map_sub, hax, lie_sub, lie_sub, lie_sub, h1, h2, h3, h4]
  simp

/-! ## Section 2: 3-Graded Lie Algebras and Jordan Pairs -/

/-- A 3-grading `L = L₋₁ + L₀ + L₁` on a Lie algebra `L` over `R`. -/
structure ThreeGrading (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] where
  /-- The degree `-1` homogeneous component `L₋₁`. -/
  neg : Submodule R L
  /-- The degree `0` homogeneous component `L₀`. -/
  zero : Submodule R L
  /-- The degree `1` homogeneous component `L₁`. -/
  pos : Submodule R L
  span_eq_top : neg ⊔ zero ⊔ pos = ⊤
  lie_pos_pos : ∀ x ∈ pos, ∀ y ∈ pos, ⁅x, y⁆ = 0
  lie_neg_neg : ∀ x ∈ neg, ∀ y ∈ neg, ⁅x, y⁆ = 0
  lie_pos_neg : ∀ x ∈ pos, ∀ y ∈ neg, ⁅x, y⁆ ∈ zero
  lie_zero_pos : ∀ h ∈ zero, ∀ x ∈ pos, ⁅h, x⁆ ∈ pos
  lie_zero_neg : ∀ h ∈ zero, ∀ y ∈ neg, ⁅h, y⁆ ∈ neg
  lie_zero_zero : ∀ h₁ ∈ zero, ∀ h₂ ∈ zero, ⁅h₁, h₂⁆ ∈ zero

/-- The positive Jordan triple product `{x, y, z}⁺ = ⁅⁅x, y⁆, z⁆` of a 3-graded Lie algebra. -/
@[expose] def ThreeGrading.jordanTriplePos {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (G : ThreeGrading R L) (x : G.pos) (y : G.neg) (z : G.pos) : G.pos :=
  ⟨⁅⁅(x : L), (y : L)⁆, (z : L)⁆,
    G.lie_zero_pos _ (G.lie_pos_neg _ x.2 _ y.2) _ z.2⟩

/-- The negative Jordan triple product `{y, x, w}⁻ = ⁅⁅y, x⁆, w⁆` of a 3-graded Lie algebra. -/
@[expose] def ThreeGrading.jordanTripleNeg {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (G : ThreeGrading R L) (y : G.neg) (x : G.pos) (w : G.neg) : G.neg :=
  ⟨⁅⁅(y : L), (x : L)⁆, (w : L)⁆, by
    have h : ⁅(y : L), (x : L)⁆ = -⁅(x : L), (y : L)⁆ := (lie_skew _ _).symm
    rw [h]
    exact G.lie_zero_neg _ (G.zero.neg_mem (G.lie_pos_neg _ x.2 _ y.2)) _ w.2⟩

/-- Outer symmetry of the positive Jordan triple product: `{x, y, z}⁺ = {z, y, x}⁺`. -/
theorem jordanTriplePos_symm {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (G : ThreeGrading R L) (x : G.pos) (y : G.neg) (z : G.pos) :
    G.jordanTriplePos x y z = G.jordanTriplePos z y x := by
  apply Subtype.ext
  change ⁅⁅(x : L), (y : L)⁆, (z : L)⁆ = ⁅⁅(z : L), (y : L)⁆, (x : L)⁆
  have h1 := leibniz_lie (x : L) (y : L) (z : L)
  rw [G.lie_pos_pos _ x.2 _ z.2, lie_zero, add_zero] at h1
  rw [← h1, ← lie_skew (y : L) (z : L), lie_neg, ← lie_skew (x : L), neg_neg]

/-- The fundamental Jordan pair identity (JP3) for the pair `(L₁, L₋₁)` of a 3-graded
Lie algebra. -/
theorem jordanTriplePos_fundamental {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (G : ThreeGrading R L) (u x z : G.pos) (v y : G.neg) :
    G.jordanTriplePos u v (G.jordanTriplePos x y z) =
      G.jordanTriplePos (G.jordanTriplePos u v x) y z -
      G.jordanTriplePos x (G.jordanTripleNeg v u y) z +
      G.jordanTriplePos x y (G.jordanTriplePos u v z) := by
  ext
  simp only [ThreeGrading.jordanTriplePos, ThreeGrading.jordanTripleNeg,
    Submodule.coe_sub, Submodule.coe_add]
  have h : ⁅⁅(u : L), (v : L)⁆, (y : L)⁆ = -⁅⁅(v : L), (u : L)⁆, (y : L)⁆ := by
    rw [← lie_skew (u : L) (v : L), neg_lie]
  rw [leibniz_lie ⁅(u : L), (v : L)⁆ ⁅(x : L), (y : L)⁆ (z : L),
    leibniz_lie ⁅(u : L), (v : L)⁆ (x : L) (y : L), h, lie_neg, add_lie, neg_lie, sub_eq_add_neg]

/-- In a 3-graded Lie algebra, an element `x ∈ L₁` is `ad`-square-zero in `L` if and only
if it is an absolute zero divisor of the associated Jordan pair `(L₁, L₋₁)`. -/
theorem isAdSquareZero_iff_absZeroDivisor_of_threeGrading
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (G : ThreeGrading R L) (x : G.pos) :
    LieAlgebra.IsAdSquareZero R L (x : L) ↔
      ∀ y : G.neg, G.jordanTriplePos x y x = 0 := by
  rw [← isThickSandwich_zero_iff]
  constructor
  · intro h y
    apply Subtype.ext
    change ⁅⁅(x : L), (y : L)⁆, (x : L)⁆ = 0
    rw [← neg_eq_zero, lie_skew]
    exact h [] le_rfl (y : L)
  · intro h xs hxs w
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hxs)
    subst hnil
    simp only [adWord_nil]
    have hw : w ∈ G.neg ⊔ G.zero ⊔ G.pos := by
      rw [G.span_eq_top]
      exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hw with ⟨u, hu, p, hp, rfl⟩
    rcases Submodule.mem_sup.mp hu with ⟨y, hy, z, hz, rfl⟩
    simp only [lie_add]
    have h1 : ⁅(x : L), ⁅(x : L), y⁆⁆ = 0 := by
      have hy0 : ⁅⁅(x : L), y⁆, (x : L)⁆ = 0 := congrArg Subtype.val (h ⟨y, hy⟩)
      rw [← lie_skew, hy0, neg_zero]
    have h2 : ⁅(x : L), ⁅(x : L), z⁆⁆ = 0 := by
      have hxz : ⁅(x : L), z⁆ ∈ G.pos := by
        rw [← lie_skew]
        exact G.pos.neg_mem (G.lie_zero_pos z hz x.1 x.2)
      exact G.lie_pos_pos x.1 x.2 _ hxz
    have h3 : ⁅(x : L), ⁅(x : L), p⁆⁆ = 0 := by
      rw [G.lie_pos_pos x.1 x.2 p hp, lie_zero]
    rw [h1, h2, h3, add_zero, add_zero]

/-! ## Section 3: Fitting's Theorem and the Nilpotent Radical -/

/-- Iterated lower central ideals of a Lie ideal `I` inside `L`:
`idealLcs I 0 = I` and `idealLcs I (n + 1) = ⁅I, idealLcs I n⁆`. -/
@[expose] def idealLcs {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (I : LieIdeal R L) : ℕ → LieIdeal R L
  | 0 => I
  | n + 1 => ⁅I, idealLcs I n⁆

private lemma idealLcs_le {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (I : LieIdeal R L) (n : ℕ) : idealLcs I n ≤ I := by
  cases n with
  | zero => exact le_rfl
  | succ n => apply LieSubmodule.lie_le_left

private lemma isNilpotent_iff_exists_idealLcs_eq_bot
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (I : LieIdeal R L) :
    LieRing.IsNilpotent I ↔ ∃ n : ℕ, idealLcs I n = ⊥ := by
  have h : ∀ n : ℕ, ∀ x : I,
      (x : L) ∈ idealLcs I n ↔ x ∈ LieModule.lowerCentralSeries ℤ I I n := by
    intro n
    induction n with
    | zero =>
      intro x
      simp [idealLcs, x.2]
    | succ n ih =>
      have hsmul : ∀ (r : R) (y : I),
          y ∈ LieModule.lowerCentralSeries ℤ I I (n + 1) →
          r • y ∈ LieModule.lowerCentralSeries ℤ I I (n + 1) := by
        intro r y hy
        rw [LieModule.lowerCentralSeries_succ] at hy ⊢
        rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span] at hy ⊢
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨a, b, rfl⟩
          rw [← smul_lie]
          exact Submodule.subset_span ⟨⟨r • (a : I), trivial⟩, b, rfl⟩
        · simp
        · intro u v _ _ hu hv
          rw [smul_add]
          exact add_mem hu hv
        · intro c u _ hu
          rw [smul_comm]
          exact Submodule.smul_mem _ c hu
      intro x
      constructor
      · intro hx
        change (x : L) ∈ (⁅I, idealLcs I n⁆ : LieSubmodule R L L) at hx
        rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span] at hx
        have hP : ∃ hxI : (x : L) ∈ I,
            (⟨(x : L), hxI⟩ : I) ∈ LieModule.lowerCentralSeries ℤ I I (n + 1) := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨a, b, rfl⟩
            have hbI : (b : L) ∈ I := idealLcs_le I n b.2
            refine ⟨I.lie_mem hbI, ?_⟩
            rw [LieModule.lowerCentralSeries_succ]
            exact LieSubmodule.lie_mem_lie
              (show a ∈ (⊤ : LieIdeal ℤ I) from trivial) ((ih ⟨(b : L), hbI⟩).mp b.2)
          · exact ⟨zero_mem I, zero_mem _⟩
          · rintro u v _ _ ⟨huI, hu⟩ ⟨hvI, hv⟩
            exact ⟨add_mem huI hvI, add_mem hu hv⟩
          · rintro r u _ ⟨huI, hu⟩
            exact ⟨I.smul_mem r huI, hsmul r ⟨u, huI⟩ hu⟩
        exact hP.2
      · intro hx
        rw [LieModule.lowerCentralSeries_succ] at hx
        rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span] at hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨a, b, rfl⟩
          exact LieSubmodule.lie_mem_lie (a : I).2 ((ih (b : I)).mpr b.2)
        · exact zero_mem _
        · intro u v _ _ hu hv
          exact add_mem hu hv
        · intro c u _ hu
          exact zsmul_mem hu c
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, eq_bot_iff.mpr fun z hz => ?_⟩
    have hzI : z ∈ I := idealLcs_le I n hz
    have hmem : (⟨z, hzI⟩ : I) ∈ LieModule.lowerCentralSeries ℤ I I n :=
      (h n ⟨z, hzI⟩).mp hz
    rw [hn] at hmem
    have : (⟨z, hzI⟩ : I) = 0 := hmem
    simpa using congrArg Subtype.val this
  · rintro ⟨n, hn⟩
    refine ⟨⟨n, eq_bot_iff.mpr fun x hx => ?_⟩⟩
    have hmem : (x : L) ∈ idealLcs I n := (h n x).mpr hx
    rw [hn] at hmem
    have : (x : L) = 0 := hmem
    exact Subtype.ext this

/-- Fitting's theorem for Lie algebras: the supremum of two nilpotent Lie ideals
is a nilpotent Lie ideal. -/
theorem isNilpotent_sup_of_isNilpotent
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (I J : LieIdeal R L)
    (hI : LieRing.IsNilpotent I) (hJ : LieRing.IsNilpotent J) :
    LieRing.IsNilpotent ↥(I ⊔ J) := by
  rw [isNilpotent_iff_exists_idealLcs_eq_bot] at hI hJ ⊢
  obtain ⟨c₁, hc₁⟩ := hI
  obtain ⟨c₂, hc₂⟩ := hJ
  have hmono_right : ∀ {A B C : LieIdeal R L}, B ≤ C → ⁅A, B⁆ ≤ ⁅A, C⁆ := by
    intro A B C hBC
    have hsup : (⨆ b : Bool, if b then B else C) = C :=
      le_antisymm (iSup_le fun b => by cases b <;> simp [hBC])
        (le_iSup_of_le false (by simp))
    calc ⁅A, B⁆ ≤ ⨆ b : Bool, ⁅A, if b then B else C⁆ := le_iSup_of_le true (by simp)
      _ = ⁅A, ⨆ b : Bool, if b then B else C⁆ := by rw [LieSubmodule.lie_iSup]
      _ = ⁅A, C⁆ := by rw [hsup]
  have hanti : ∀ (K : LieIdeal R L) {m n : ℕ}, m ≤ n → idealLcs K n ≤ idealLcs K m := by
    intro K m n hmn
    induction hmn with
    | refl => exact le_rfl
    | step _ ih => exact (LieSubmodule.lie_le_right _ _).trans ih
  let P : ℕ → ℕ → LieIdeal R L
    | 0, 0 => ⊤
    | a + 1, 0 => idealLcs I a
    | 0, b + 1 => idealLcs J b
    | a + 1, b + 1 => idealLcs I a ⊓ idealLcs J b
  have hPI : ∀ a b, ⁅I, P a b⁆ ≤ P (a + 1) b := by
    intro a b
    cases a with
    | zero =>
      cases b with
      | zero => exact LieSubmodule.lie_le_left I ⊤
      | succ b => exact le_inf (LieSubmodule.lie_le_left _ _) (LieSubmodule.lie_le_right _ _)
    | succ a =>
      cases b with
      | zero => exact le_rfl
      | succ b =>
        exact le_inf
          (hmono_right inf_le_left)
          ((LieSubmodule.lie_le_right _ _).trans inf_le_right)
  have hPJ : ∀ a b, ⁅J, P a b⁆ ≤ P a (b + 1) := by
    intro a b
    cases b with
    | zero =>
      cases a with
      | zero => exact LieSubmodule.lie_le_left J ⊤
      | succ a => exact le_inf (LieSubmodule.lie_le_right _ _) (LieSubmodule.lie_le_left _ _)
    | succ b =>
      cases a with
      | zero => exact le_rfl
      | succ a =>
        exact le_inf
          ((LieSubmodule.lie_le_right _ _).trans inf_le_left)
          (hmono_right inf_le_right)
  have hstep : ∀ k : ℕ,
      idealLcs (I ⊔ J) k ≤ ⨆ p : {p : ℕ × ℕ // p.1 + p.2 = k + 1}, P p.1.1 p.1.2 := by
    intro k
    induction k with
    | zero =>
      refine sup_le ?_ ?_
      · exact le_iSup_of_le ⟨(1, 0), rfl⟩ le_rfl
      · exact le_iSup_of_le ⟨(0, 1), rfl⟩ le_rfl
    | succ k ih =>
      calc idealLcs (I ⊔ J) (k + 1)
          = ⁅I ⊔ J, idealLcs (I ⊔ J) k⁆ := rfl
        _ ≤ ⁅I ⊔ J, ⨆ p : {p : ℕ × ℕ // p.1 + p.2 = k + 1}, P p.1.1 p.1.2⁆ :=
            hmono_right ih
        _ = ⁅I, ⨆ p : {p : ℕ × ℕ // p.1 + p.2 = k + 1}, P p.1.1 p.1.2⁆ ⊔
            ⁅J, ⨆ p : {p : ℕ × ℕ // p.1 + p.2 = k + 1}, P p.1.1 p.1.2⁆ :=
            LieSubmodule.sup_lie _ _ _
        _ ≤ ⨆ p : {p : ℕ × ℕ // p.1 + p.2 = k + 2}, P p.1.1 p.1.2 := by
            refine sup_le ?_ ?_
            · rw [LieSubmodule.lie_iSup]
              refine iSup_le fun ⟨⟨a, b⟩, hab⟩ => ?_
              exact (hPI a b).trans
                (le_iSup_of_le ⟨(a + 1, b), by dsimp at hab ⊢; omega⟩ le_rfl)
            · rw [LieSubmodule.lie_iSup]
              refine iSup_le fun ⟨⟨a, b⟩, hab⟩ => ?_
              exact (hPJ a b).trans
                (le_iSup_of_le ⟨(a, b + 1), by dsimp at hab ⊢; omega⟩ le_rfl)
  refine ⟨c₁ + c₂, le_bot_iff.mp ((hstep (c₁ + c₂)).trans ?_)⟩
  refine iSup_le fun ⟨⟨a, b⟩, hab⟩ => ?_
  dsimp at hab ⊢
  by_cases ha : c₁ + 1 ≤ a
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have hbot : idealLcs I a' = ⊥ := le_bot_iff.mp ((hanti I (by omega)).trans hc₁.le)
    cases b with
    | zero => exact hbot.le
    | succ b => exact inf_le_left.trans hbot.le
  · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hbot : idealLcs J b' = ⊥ := le_bot_iff.mp ((hanti J (by omega)).trans hc₂.le)
    cases a with
    | zero => exact hbot.le
    | succ a => exact inf_le_right.trans hbot.le

/-- The nilpotent (Baer) radical of a Lie algebra: the supremum of all nilpotent ideals. -/
@[expose] def nilpotentRadical (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    LieIdeal R L :=
  ⨆ (I : LieIdeal R L) (_ : LieRing.IsNilpotent I), I

/-- The nilpotent radical of any Lie algebra is locally nilpotent. -/
theorem isLocallyNilpotent_nilpotentRadical
    (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    IsLocallyNilpotent R (nilpotentRadical R L) := by
  have hbot : LieRing.IsNilpotent (⊥ : LieIdeal R L) :=
    (isNilpotent_iff_exists_idealLcs_eq_bot ⊥).mpr ⟨0, rfl⟩
  have hmem : ∀ x : L, x ∈ nilpotentRadical R L →
      ∃ I : LieIdeal R L, LieRing.IsNilpotent I ∧ x ∈ I := by
    intro x hx
    let ι := {I : LieIdeal R L // LieRing.IsNilpotent I}
    have : Nonempty ι := ⟨⟨⊥, hbot⟩⟩
    have hrad : nilpotentRadical R L = ⨆ I : ι, I.1 := by
      unfold nilpotentRadical
      exact iSup_subtype' (p := fun I : LieIdeal R L => LieRing.IsNilpotent I)
        (f := fun I _ => I)
    have hdir : Directed (· ≤ ·) (fun I : ι => I.1.toSubmodule) := by
      intro I J
      refine ⟨⟨I.1 ⊔ J.1, isNilpotent_sup_of_isNilpotent I.1 J.1 I.2 J.2⟩, ?_, ?_⟩
      · intro z hz
        exact (le_sup_left : I.1 ≤ I.1 ⊔ J.1) hz
      · intro z hz
        exact (le_sup_right : J.1 ≤ I.1 ⊔ J.1) hz
    have hx' : x ∈ ⨆ I : ι, I.1.toSubmodule := by
      rw [← LieSubmodule.iSup_toSubmodule]
      rw [hrad] at hx
      exact hx
    rcases (Submodule.mem_iSup_of_directed _ hdir).mp hx' with ⟨⟨I, hI⟩, hxI⟩
    exact ⟨I, hI, hxI⟩
  intro s
  have hfin : ∃ I : LieIdeal R L, LieRing.IsNilpotent I ∧ ∀ x ∈ s, (x : L) ∈ I := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨⊥, hbot, by simp⟩
    | @insert a t _ ih =>
      rcases hmem a.1 a.2 with ⟨I₁, hI₁, ha⟩
      rcases ih with ⟨I₂, hI₂, ht⟩
      refine ⟨I₁ ⊔ I₂, isNilpotent_sup_of_isNilpotent I₁ I₂ hI₁ hI₂, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxt
      · exact (le_sup_left : I₁ ≤ I₁ ⊔ I₂) ha
      · exact (le_sup_right : I₂ ≤ I₁ ⊔ I₂) (ht x hxt)
  rcases hfin with ⟨I, hI, hs⟩
  let A := LieSubalgebra.lieSpan R ↥(nilpotentRadical R L) (s : Set ↥(nilpotentRadical R L))
  let K : LieSubalgebra R ↥(nilpotentRadical R L) :=
    { carrier := {x | (x : L) ∈ I}
      add_mem' := fun hx hy => I.add_mem hx hy
      zero_mem' := I.zero_mem
      smul_mem' := fun r _ hx => I.smul_mem r hx
      lie_mem' := fun _ hy => I.lie_mem hy }
  have hAK : A ≤ K := LieSubalgebra.lieSpan_le.mpr (fun x hx => hs x hx)
  let f : A →ₗ⁅R⁆ I :=
    { toFun := fun x => ⟨(x.1 : L), hAK x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {_ _} => rfl }
  have hf : Function.Injective f := fun x y hxy =>
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : I → L) hxy))
  have : LieRing.IsNilpotent I := hI
  exact hf.lieAlgebra_isNilpotent

/-- A Lie algebra has trivial nilpotent radical if and only if it has no nonzero
abelian ideals (semiprimeness). -/
theorem nilpotentRadical_eq_bot_iff_no_nonzero_abelian_ideal
    (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    nilpotentRadical R L = ⊥ ↔
      ∀ I : LieIdeal R L, ⁅I, I⁆ = ⊥ → I = ⊥ := by
  constructor
  · intro h I hI
    have hnil : LieRing.IsNilpotent I :=
      (isNilpotent_iff_exists_idealLcs_eq_bot I).mpr ⟨1, hI⟩
    have hle : I ≤ nilpotentRadical R L :=
      le_iSup_of_le I (le_iSup_of_le hnil le_rfl)
    rw [h] at hle
    exact le_bot_iff.mp hle
  · intro h
    rw [eq_bot_iff]
    refine iSup_le fun I => iSup_le fun hI => ?_
    rw [le_bot_iff]
    obtain ⟨n, hn⟩ := (isNilpotent_iff_exists_idealLcs_eq_bot I).mp hI
    induction n with
    | zero => exact hn
    | succ n ih =>
      apply ih
      apply h
      rw [← le_bot_iff, ← hn]
      exact LieSubmodule.mono_lie_left _ (idealLcs_le I n)

/-! ## Section 4: Nilpotency of 2- and 3-Generated Sandwich Subalgebras -/

/-- Helper: if every `(k + 1)`-fold right-normed bracket of elements in `s` vanishes,
then `lieSpan R L s` is nilpotent (with lower central series vanishing at `k`). -/
private lemma lieSpan_isNilpotent_of_adWord_eq_zero
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (s : Set L) (k : ℕ)
    (h : ∀ (xs : List L), xs.length = k → (∀ x ∈ xs, x ∈ s) →
      ∀ y ∈ s, adWord R L xs y = 0) :
    LieRing.IsNilpotent (LieSubalgebra.lieSpan R L s) := by
  have had_zero : ∀ (xs : List L), k ≤ xs.length → (∀ x ∈ xs, x ∈ s) →
      ∀ y ∈ s, adWord R L xs y = 0 := by
    intro xs hlen hxs y hy
    induction xs with
    | nil =>
      have hk : k = 0 := Nat.eq_zero_of_le_zero hlen
      exact h [] hk.symm hxs y hy
    | cons x xs' ih =>
      by_cases hlen' : k ≤ xs'.length
      · rw [adWord_cons, ih hlen' (fun z hz => hxs z (List.mem_cons_of_mem x hz)), lie_zero]
      · have heq : (x :: xs').length = k := by
          simp only [List.length_cons] at hlen ⊢
          omega
        exact h (x :: xs') heq hxs y hy
  let W : ℕ → Submodule R L := fun n =>
    Submodule.span R { z : L | ∃ (xs : List L) (y : L),
      n ≤ xs.length ∧ (∀ x ∈ xs, x ∈ s) ∧ y ∈ s ∧ z = adWord R L xs y }
  have hW_anti : ∀ {m n : ℕ}, m ≤ n → W n ≤ W m := by
    intro m n hmn
    refine Submodule.span_mono ?_
    rintro z ⟨xs, y, hlen, hxs, hy, rfl⟩
    exact ⟨xs, y, hmn.trans hlen, hxs, hy, rfl⟩
  have hWk : W k = ⊥ := by
    rw [eq_bot_iff]
    refine Submodule.span_le.mpr ?_
    rintro z ⟨xs, y, hlen, hxs, hy, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_bot]
    exact had_zero xs hlen hxs y hy
  have hlie_s : ∀ x ∈ s, ∀ (n : ℕ), ∀ z ∈ W n, ⁅x, z⁆ ∈ W (n + 1) := by
    intro x hx n z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨xs, y, hlen, hxs, hy, rfl⟩
      refine Submodule.subset_span ⟨x :: xs, y, ?_, ?_, hy, rfl⟩
      · simp only [List.length_cons]; omega
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hx
        · exact hxs u hu'
    · rw [lie_zero]; exact (W (n + 1)).zero_mem
    · intro a b _ _ ha hb
      rw [lie_add]; exact (W (n + 1)).add_mem ha hb
    · intro r a _ ha
      rw [lie_smul]; exact (W (n + 1)).smul_mem r ha
  have hlie_ad : ∀ (xs : List L), (∀ x ∈ xs, x ∈ s) → ∀ y ∈ s,
      ∀ (n : ℕ), ∀ z ∈ W n, ⁅adWord R L xs y, z⁆ ∈ W (n + 1) := by
    intro xs hxs y hy
    induction xs with
    | nil =>
      intro n z hz
      exact hlie_s y hy n z hz
    | cons x xs' ih =>
      intro n z hz
      have hx : x ∈ s := hxs x (List.mem_cons_self ..)
      have hxs' : ∀ u ∈ xs', u ∈ s := fun u hu => hxs u (List.mem_cons_of_mem x hu)
      rw [adWord_cons, lie_lie]
      have h1 : ⁅x, ⁅adWord R L xs' y, z⁆⁆ ∈ W (n + 1) :=
        hW_anti (Nat.le_succ (n + 1)) (hlie_s x hx (n + 1) _ (ih hxs' n z hz))
      have h2 : ⁅adWord R L xs' y, ⁅x, z⁆⁆ ∈ W (n + 1) :=
        hW_anti (Nat.le_succ (n + 1)) (ih hxs' (n + 1) _ (hlie_s x hx n z hz))
      exact (W (n + 1)).sub_mem h1 h2
  have hlie_W : ∀ u ∈ W 0, ∀ (n : ℕ), ∀ z ∈ W n, ⁅u, z⁆ ∈ W (n + 1) := by
    intro u hu n z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨xs, y, _, hxs, hy, rfl⟩
      exact hlie_ad xs hxs y hy n z hz
    · rw [zero_lie]; exact (W (n + 1)).zero_mem
    · intro a b _ _ ha hb
      rw [add_lie]; exact (W (n + 1)).add_mem ha hb
    · intro r a _ ha
      rw [smul_lie]; exact (W (n + 1)).smul_mem r ha
  let W0_sub : LieSubalgebra R L :=
    { W 0 with
      lie_mem' := fun {x y} hx hy => hW_anti (Nat.zero_le 1) (hlie_W x hx 0 y hy) }
  have hK_le : LieSubalgebra.lieSpan R L s ≤ W0_sub := by
    rw [LieSubalgebra.lieSpan_le]
    intro x hx
    exact Submodule.subset_span ⟨[], x, Nat.zero_le 0, by simp, hx, rfl⟩
  let K := LieSubalgebra.lieSpan R L s
  let WK : ℕ → LieSubmodule ℤ K K := fun n =>
    { carrier := { z : K | (z : L) ∈ W n }
      add_mem' := fun ha hb => (W n).add_mem ha hb
      zero_mem' := (W n).zero_mem
      smul_mem' := fun r {x} hx => (W n).toAddSubgroup.zsmul_mem hx r
      lie_mem := fun {x m} hm => hW_anti (Nat.le_succ n) (hlie_W (x : L) (hK_le x.2) n (m : L) hm) }
  have hlcs : ∀ n : ℕ, LieModule.lowerCentralSeries ℤ K K n ≤ WK n := by
    intro n
    induction n with
    | zero =>
      intro z _
      exact hK_le z.2
    | succ n ih =>
      rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
      intro x _ m hm
      exact hlie_W (x : L) (hK_le x.2) n (m : L) (ih hm)
  refine ⟨k, ?_⟩
  rw [eq_bot_iff]
  intro z hz
  have hzk : (z : L) ∈ W k := hlcs k hz
  rw [hWk, Submodule.mem_bot] at hzk
  exact Subtype.ext hzk

/-- Every 3-fold right-normed bracket in two sandwiches `{a, b}` vanishes. -/
private lemma adWord_three_eq_zero_of_two_sandwiches
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (a b : L) (ha : IsSandwich R L a) (hb : IsSandwich R L b)
    (x y z : L) (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    ⁅x, ⁅y, z⁆⁆ = 0 := by
  have ha0 : ∀ w : L, ⁅a, ⁅a, w⁆⁆ = 0 := fun w =>
    (isThickSandwich_zero_iff a).mpr ha.1 [] (le_refl 0) w
  have hb0 : ∀ w : L, ⁅b, ⁅b, w⁆⁆ = 0 := fun w =>
    (isThickSandwich_zero_iff b).mpr hb.1 [] (le_refl 0) w
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
    simp only [hx, hy, hz, lie_self, lie_zero]
  · exact ha0 b
  · rw [← lie_skew b a, lie_neg, ha0, neg_zero]
  · rw [← lie_skew a b, lie_neg, hb0, neg_zero]
  · exact hb0 a

/-- The Lie subalgebra generated by two sandwich elements is nilpotent (of class ≤ 2). -/
theorem two_sandwich_lieSpan_isNilpotent
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (a b : L) (ha : IsSandwich R L a) (hb : IsSandwich R L b) :
    LieRing.IsNilpotent (LieSubalgebra.lieSpan R L ({a, b} : Set L)) := by
  apply lieSpan_isNilpotent_of_adWord_eq_zero ({a, b} : Set L) 2
  intro xs hlen hxs z hz
  match xs with
  | [x, y] =>
    simp only [adWord_cons, adWord_nil]
    exact adWord_three_eq_zero_of_two_sandwiches a b ha hb x y z
      (by simpa using hxs x (by simp))
      (by simpa using hxs y (by simp))
      (by simpa using hz)
  | [] | [_] | _ :: _ :: _ :: _ => simp at hlen

/-- Every 5-fold right-normed bracket in three sandwiches `{a, b, c}` vanishes. -/
private lemma adWord_five_eq_zero_of_three_sandwiches
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (a b c : L) (ha : IsSandwich R L a) (hb : IsSandwich R L b) (hc : IsSandwich R L c)
    (x₁ x₂ x₃ x₄ x₅ : L)
    (h₁ : x₁ ∈ ({a, b, c} : Set L)) (h₂ : x₂ ∈ ({a, b, c} : Set L))
    (h₃ : x₃ ∈ ({a, b, c} : Set L)) (h₄ : x₄ ∈ ({a, b, c} : Set L))
    (h₅ : x₅ ∈ ({a, b, c} : Set L)) :
    ⁅x₁, ⁅x₂, ⁅x₃, ⁅x₄, x₅⁆⁆⁆⁆ = 0 := by
  have hsq : ∀ {x : L}, IsSandwich R L x → ∀ y : L, ⁅x, ⁅x, y⁆⁆ = 0 := fun hx y =>
    (isThickSandwich_zero_iff (R := R) _).mpr hx.1 [] (le_refl 0) y
  have hmem : ∀ {x : L}, x ∈ ({a, b, c} : Set L) → IsSandwich R L x := by
    rintro x (rfl | rfl | rfl)
    · exact ha
    · exact hb
    · exact hc
  have h4 : ⁅x₂, ⁅x₃, ⁅x₄, x₅⁆⁆⁆ = 0 := by
    by_cases h45 : x₄ = x₅
    · simp [h45]
    by_cases h34 : x₃ = x₄
    · rw [h34, hsq (hmem h₄), lie_zero]
    by_cases h35 : x₃ = x₅
    · rw [h35, ← lie_skew x₄ x₅, lie_neg, hsq (hmem h₅), neg_zero, lie_zero]
    have h2_mem : x₂ = x₃ ∨ x₂ = x₄ ∨ x₂ = x₅ := by
      rcases h₃ with rfl | rfl | rfl <;>
      rcases h₄ with rfl | rfl | rfl <;>
      rcases h₅ with rfl | rfl | rfl <;>
      try contradiction
      all_goals rcases h₂ with rfl | rfl | rfl <;> simp
    rcases h2_mem with rfl | rfl | rfl
    · exact hsq (hmem h₂) _
    · exact (hmem h₂).2 x₃ x₅
    · rw [← lie_skew x₄ x₂, lie_neg, lie_neg, (hmem h₂).2 x₃ x₄, neg_zero]
  rw [h4, lie_zero]

/-- The Lie subalgebra generated by three sandwich elements is nilpotent (of class ≤ 4). -/
theorem three_sandwich_lieSpan_isNilpotent
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (a b c : L) (ha : IsSandwich R L a) (hb : IsSandwich R L b) (hc : IsSandwich R L c) :
    LieRing.IsNilpotent (LieSubalgebra.lieSpan R L ({a, b, c} : Set L)) := by
  apply lieSpan_isNilpotent_of_adWord_eq_zero _ 4
  intro xs hlen hxs y hy
  match xs, hlen with
  | [x₁, x₂, x₃, x₄], _ =>
    simp only [adWord_cons, adWord_nil]
    exact adWord_five_eq_zero_of_three_sandwiches a b c ha hb hc x₁ x₂ x₃ x₄ y
      (hxs x₁ (by simp)) (hxs x₂ (by simp)) (hxs x₃ (by simp)) (hxs x₄ (by simp)) hy

/-! ## Section 5: Linearized Engel Identities and Local Nilpotency -/

/-- A Lie algebra `L` over `R` satisfies the multilinear (linearized) `n`-Engel identity
if `∑_{σ ∈ Sₙ} ad(x_{σ(1)}) ⋯ ad(x_{σ(n)})(y) = 0` for all `x₁, ..., xₙ, y ∈ L`. -/
@[expose] def IsMultilinearEngel (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (n : ℕ) : Prop :=
  ∀ (xs : Fin n → L) (y : L),
    ∑ σ : Equiv.Perm (Fin n), adWord R L (List.ofFn (xs ∘ σ)) y = 0

/-- If `n!` is a unit in `R`, the multilinear `n`-Engel identity implies the
bounded `n`-Engel condition. -/
theorem isBoundedEngel_of_isMultilinearEngel
    {R : Type*} (L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (n : ℕ) (hu : IsUnit ((n.factorial : ℕ) : R))
    (h : IsMultilinearEngel R L n) : LieRing.IsBoundedEngel n L := by
  have hof : ∀ (k : ℕ) (x : L), List.ofFn (fun _ : Fin k => x) = List.replicate k x := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih => rw [List.ofFn_succ, List.replicate_succ, ih]
  have had : ∀ (k : ℕ) (x y : L),
      adWord R L (List.replicate k x) y = ((LieAlgebra.ad ℤ L x) ^ k) y := by
    intro k x y
    induction k with
    | zero => simp [pow_zero]
    | succ k ih =>
      rw [List.replicate_succ, adWord_cons, ih, pow_succ']
      rfl
  have h2 : ∀ x y : L, ((LieAlgebra.ad ℤ L x) ^ n) y = 0 := by
    intro x y
    have hsum : n.factorial • ((LieAlgebra.ad ℤ L x) ^ n) y = 0 := by
      have hspec := h (fun _ => x) y
      have hconst : ∀ σ : Equiv.Perm (Fin n),
          adWord R L (List.ofFn ((fun _ => x) ∘ σ)) y = ((LieAlgebra.ad ℤ L x) ^ n) y := by
        intro σ
        change adWord R L (List.ofFn (fun _ : Fin n => x)) y = _
        rw [hof, had]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        at hspec
      exact hspec
    obtain ⟨u, hu⟩ := hu
    have h1 : (u : R) • ((LieAlgebra.ad ℤ L x) ^ n) y = 0 := by
      rw [hu, Nat.cast_smul_eq_nsmul]
      exact hsum
    have h3 := congr_arg (fun z : L => (↑u⁻¹ : R) • z) h1
    simp only [smul_smul, Units.inv_mul, one_smul, smul_zero] at h3
    exact h3
  constructor
  intro x y
  have hrel : ∀ k y,
      LieRing.engelBracket y x k = (-1 : ℤ) ^ k • ((LieAlgebra.ad ℤ L x) ^ k) y := by
    intro k
    induction k with
    | zero => intro y; simp [pow_zero]
    | succ k ih =>
      intro y
      change ⁅LieRing.engelBracket y x k, x⁆ = _
      rw [ih, ← lie_skew, lie_smul, pow_succ' (-1 : ℤ), mul_smul, neg_smul, one_smul, pow_succ']
      rfl
  rw [hrel, h2, smul_zero]

/-- Every 2-Engel Lie algebra satisfies the multilinear 2-Engel identity. -/
theorem isMultilinearEngel_two_of_isBoundedEngel_two
    (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing.IsBoundedEngel 2 L] : IsMultilinearEngel R L 2 := by
  intro xs y
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [huniv, Finset.sum_pair hne]
  simp only [List.ofFn_succ, List.ofFn_zero, Function.comp_apply, Equiv.Perm.coe_one, id_eq,
    Fin.succ_zero_eq_one, Equiv.swap_apply_left, Equiv.swap_apply_right, adWord_cons, adWord_nil]
  have hsq : ∀ a : L, ⁅a, ⁅a, y⁆⁆ = 0 := fun a =>
    (isThickSandwich_zero_iff (R := R) a).mpr (isAdSquareZero_of_isBoundedEngel_two a) [] le_rfl y
  have h12 := hsq (xs 0 + xs 1)
  simp only [add_lie, lie_add, hsq (xs 0), hsq (xs 1), zero_add, add_zero] at h12
  rwa [add_comm]

/-- Any Noetherian Lie algebra satisfying the multilinear `n`-Engel identity with
`n!` invertible is nilpotent and locally nilpotent. -/
theorem isNilpotent_of_isMultilinearEngel_of_isNoetherian
    (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [IsNoetherian R L]
    (n : ℕ) (hu : IsUnit ((n.factorial : ℕ) : R))
    (h : IsMultilinearEngel R L n) :
    LieRing.IsNilpotent L ∧ IsLocallyNilpotent R L := by
  have : LieRing.IsBoundedEngel n L := isBoundedEngel_of_isMultilinearEngel L n hu h
  exact isNilpotent_of_isBoundedEngel_of_isNoetherian R L (n := n)

/-- Any solvable Lie algebra over a field of prime characteristic `p` satisfying the
multilinear `(p - 1)`-Engel identity is nilpotent and locally nilpotent. -/
theorem isNilpotent_of_isMultilinearEngel_of_isSolvable_charP
    (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    (p : ℕ) (hp : p.Prime) [CharP K p] [LieAlgebra.IsSolvable L]
    (h : IsMultilinearEngel K L (p - 1)) :
    LieRing.IsNilpotent L ∧ IsLocallyNilpotent K L := by
  have hu : IsUnit (((p - 1).factorial : ℕ) : K) := isUnit_factorial_pred_of_prime K p hp
  have : LieRing.IsBoundedEngel (p - 1) L := isBoundedEngel_of_isMultilinearEngel L (p - 1) hu h
  exact kostrikin_solvable_charP K L p hp

/-- Any Lie algebra over a field of prime characteristic `p ≤ 3` satisfying the
multilinear `(p - 1)`-Engel identity is nilpotent and locally nilpotent. -/
theorem isNilpotent_of_isMultilinearEngel_small_prime_charP
    (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    (p : ℕ) (hp : p.Prime) (hp3 : p ≤ 3) [CharP K p]
    (h : IsMultilinearEngel K L (p - 1)) :
    LieRing.IsNilpotent L ∧ IsLocallyNilpotent K L := by
  have hu : IsUnit (((p - 1).factorial : ℕ) : K) := isUnit_factorial_pred_of_prime K p hp
  have : LieRing.IsBoundedEngel (p - 1) L := isBoundedEngel_of_isMultilinearEngel L (p - 1) hu h
  exact kostrikin_small_prime_charP K L p hp hp3

end PaperLib.GroupTheory.Finite.ZelmanovBurnsideFdn.SandwichNilpotency
