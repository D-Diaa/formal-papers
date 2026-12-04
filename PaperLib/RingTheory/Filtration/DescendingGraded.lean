module

public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Descending `ℕ`-Filtrations and Associated Graded Algebras

For a descending `ℕ`-filtration `F : ℕ → Submodule R A` on a unital associative `R`-algebra `A`
satisfying `Algebra.DescendingFiltration.IsMultiplicative F` (`F 0 = ⊤`, `Antitone F`, and
`F i * F j ⊆ F (i + j)`), this module constructs the associated graded `R`-algebra
`Algebra.DescendingFiltration.AssociatedGraded F = ⨁ n, GradedPiece F n` with `GradedPiece F n =
F n ⧸ (F (n + 1)).comap (F n).subtype`, together with principal symbol maps, functoriality along
filtered `R`-algebra homomorphisms, and injective compatibility under restriction to subalgebras.

All declarations are proved under standard Lean axioms.

## Main declarations

- `Algebra.DescendingFiltration.IsMultiplicative`, `Algebra.DescendingFiltration.GradedPiece`,
  `Algebra.DescendingFiltration.AssociatedGraded`, `Algebra.DescendingFiltration.principalSymbol`,
  `Algebra.DescendingFiltration.symbol`.
- `Algebra.DescendingFiltration.gradedMul`, `Algebra.DescendingFiltration.gradedOne`,
  `Algebra.DescendingFiltration.gradedAlgebraMapZero`, `Algebra.DescendingFiltration.instGMonoid`,
  `Algebra.DescendingFiltration.instGRing`, `Algebra.DescendingFiltration.instGAlgebra`,
  `Algebra.DescendingFiltration.instRingAssociatedGraded`.
- `Algebra.DescendingFiltration.IsFilteredAlgHom`, `Algebra.DescendingFiltration.mapGradedPiece`,
  `Algebra.DescendingFiltration.mapAssociatedGraded`.
- `Algebra.DescendingFiltration.subalgebraRestrict`, `Algebra.DescendingFiltration.subalgebraMap`,
  `Algebra.DescendingFiltration.subalgebraMap_injective`.
-/

public section

open scoped DirectSum

namespace Algebra.DescendingFiltration

/-! ### Multiplicative descending `ℕ`-filtrations and associated graded algebras -/

section DescendingFiltration

variable {R A B C : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
  [Ring B] [_root_.Algebra R B] [Ring C] [_root_.Algebra R C]

/-- A descending `ℕ`-filtration `F : ℕ → Submodule R A` is multiplicative if `F 0 = ⊤`,
`F` is antitone (`m ≤ n → F n ≤ F m`), and `F i * F j ⊆ F (i + j)`. -/
class IsMultiplicative (F : ℕ → Submodule R A) : Prop where
  /-- The degree-`0` piece is the whole algebra `A`. -/
  top_zero : F 0 = ⊤
  /-- The filtration is descending (`m ≤ n → F n ≤ F m`). -/
  antitone : Antitone F
  /-- Multiplication adds filtration degrees: `F i * F j ⊆ F (i + j)`. -/
  mul_mem : ∀ ⦃i j : ℕ⦄ ⦃a b : A⦄, a ∈ F i → b ∈ F j → a * b ∈ F (i + j)

/-- Characterization of `IsMultiplicative F` by its three defining axioms. -/
@[grind =]
theorem isMultiplicative_iff (F : ℕ → Submodule R A) :
    IsMultiplicative F ↔
      F 0 = ⊤ ∧ Antitone F ∧ ∀ ⦃i j : ℕ⦄ ⦃a b : A⦄, a ∈ F i → b ∈ F j → a * b ∈ F (i + j) :=
  ⟨fun h ↦ ⟨h.top_zero, h.antitone, h.mul_mem⟩, fun ⟨h0, ha, hm⟩ ↦ ⟨h0, ha, hm⟩⟩

section BasicProps

variable (F : ℕ → Submodule R A) [IsMultiplicative F]

/-- The multiplicative identity `1 : A` lies in filtration degree `0`. -/
@[simp]
theorem one_mem_zero : (1 : A) ∈ F 0 :=
  IsMultiplicative.top_zero (F := F) ▸ Submodule.mem_top

/-- `algebraMap R A r` lies in filtration degree `0`. -/
@[simp]
theorem algebraMap_mem_zero (r : R) : algebraMap R A r ∈ F 0 :=
  IsMultiplicative.top_zero (F := F) ▸ Submodule.mem_top

/-- Monotonicity in reverse order: `m ≤ n → F n ≤ F m`. -/
theorem le_of_le {m n : ℕ} (h : m ≤ n) : F n ≤ F m :=
  IsMultiplicative.antitone h

/-- Successor inclusion `F (n + 1) ≤ F n`. -/
theorem succ_le (n : ℕ) : F (n + 1) ≤ F n :=
  IsMultiplicative.antitone (Nat.le_succ n)

end BasicProps

/-- Degree-`n` graded piece `F n / F (n + 1)` of a descending filtration `F : ℕ → Submodule R A`. -/
abbrev GradedPiece (F : ℕ → Submodule R A) (n : ℕ) : Type _ :=
  (F n) ⧸ (F (n + 1)).comap (F n).subtype

/-- Associated graded `R`-algebra `⨁ n : ℕ, GradedPiece F n` of `F : ℕ → Submodule R A`. -/
abbrev AssociatedGraded (F : ℕ → Submodule R A) : Type _ :=
  DirectSum ℕ (GradedPiece F)

/-- Degree-`n` principal symbol projection `F n →ₗ[R] GradedPiece F n`. -/
@[expose]
def principalSymbol (F : ℕ → Submodule R A) (n : ℕ) : F n →ₗ[R] GradedPiece F n :=
  Submodule.mkQ ((F (n + 1)).comap (F n).subtype)

/-- Definitional unfolding of `Algebra.DescendingFiltration.principalSymbol`. -/
theorem principalSymbol_def (F : ℕ → Submodule R A) (n : ℕ) :
    principalSymbol F n = Submodule.mkQ ((F (n + 1)).comap (F n).subtype) := by rfl

/-- `principalSymbol F n` is surjective onto `GradedPiece F n`. -/
theorem principalSymbol_surjective (F : ℕ → Submodule R A) (n : ℕ) :
    Function.Surjective (principalSymbol F n) :=
  Submodule.Quotient.mk_surjective _

/-- The principal symbol of `x : F n` vanishes iff `(x : A)` lies in `F (n + 1)`. -/
@[simp, grind =]
theorem principalSymbol_eq_zero_iff (F : ℕ → Submodule R A) {n : ℕ} (x : F n) :
    principalSymbol F n x = 0 ↔ (x : A) ∈ F (n + 1) := by
  rw [principalSymbol_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.subtype_apply]

/-- Homogeneous degree-`n` symbol map `F n →ₗ[R] AssociatedGraded F`. -/
@[expose]
noncomputable def symbol (F : ℕ → Submodule R A) (n : ℕ) : F n →ₗ[R] AssociatedGraded F :=
  DirectSum.lof R ℕ (GradedPiece F) n ∘ₗ principalSymbol F n

/-- Definitional unfolding of `Algebra.DescendingFiltration.symbol`. -/
theorem symbol_def (F : ℕ → Submodule R A) (n : ℕ) :
    symbol F n = DirectSum.lof R ℕ (GradedPiece F) n ∘ₗ principalSymbol F n := by rfl

/-- Rewrites `DirectSum.lof` composed with `principalSymbol` to `symbol`. -/
@[simp]
theorem lof_principalSymbol (F : ℕ → Submodule R A) (n : ℕ) (x : F n) :
    DirectSum.lof R ℕ (GradedPiece F) n (principalSymbol F n x) = symbol F n x := by rfl

/-- The homogeneous symbol `symbol F n x` vanishes iff `(x : A)` lies in `F (n + 1)`. -/
@[simp, grind =]
theorem symbol_eq_zero_iff (F : ℕ → Submodule R A) {n : ℕ} (x : F n) :
    symbol F n x = 0 ↔ (x : A) ∈ F (n + 1) := by
  refine ⟨fun h ↦ (principalSymbol_eq_zero_iff F x).mp ?_, fun hx ↦ ?_⟩
  · have hn := congrArg (fun z : AssociatedGraded F ↦ z n) h
    rw [symbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same,
      DirectSum.zero_apply] at hn
    exact hn
  · rw [symbol_def, LinearMap.comp_apply, (principalSymbol_eq_zero_iff F x).mpr hx, map_zero]

@[elab_as_elim]
private lemma symbol_induction {F : ℕ → Submodule R A} {motive : AssociatedGraded F → Prop}
    (u : AssociatedGraded F) (zero : motive 0)
    (of : ∀ (n : ℕ) (x : F n), motive (symbol F n x))
    (add : ∀ u v, motive u → motive v → motive (u + v)) : motive u := by
  induction u using DirectSum.induction_on with
  | zero => exact zero
  | of n a => obtain ⟨x, rfl⟩ := principalSymbol_surjective F n a; exact of n x
  | add _ _ ih₁ ih₂ => exact add _ _ ih₁ ih₂

private lemma linearMap_ext_symbol {F : ℕ → Submodule R A} {M : Type*} [AddCommGroup M]
    [Module R M] {f g : AssociatedGraded F →ₗ[R] M}
    (h : ∀ (n : ℕ) (x : F n), f (symbol F n x) = g (symbol F n x)) : f = g :=
  DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun u ↦ by
    obtain ⟨x, rfl⟩ := principalSymbol_surjective F n u
    exact h n x

private lemma coe_cast_filtration (F : ℕ → Submodule R A) {i j : ℕ} (h : i = j) (x : F i) :
    ((_root_.cast (congrArg (fun k ↦ ↥(F k)) h) x : F j) : A) = x.1 := by
  subst h; rfl

private lemma gradedPiece_cast_mk (F : ℕ → Submodule R A) {i j : ℕ} (h : i = j) (x : F i) :
    _root_.cast (congrArg (GradedPiece F) h) (principalSymbol F i x) =
      principalSymbol F j (_root_.cast (congrArg (fun k ↦ ↥(F k)) h) x) := by
  subst h; rfl

section RingStructure

variable (F : ℕ → Submodule R A) [IsMultiplicative F]

/-- Induced `R`-bilinear multiplication on homogeneous graded pieces. -/
@[expose]
def gradedMul (i j : ℕ) : GradedPiece F i →ₗ[R] GradedPiece F j →ₗ[R] GradedPiece F (i + j) :=
  LinearMap.liftQ₂ ((F (i + 1)).comap (F i).subtype) ((F (j + 1)).comap (F j).subtype)
    { toFun := fun x ↦
        { toFun := fun y ↦
            principalSymbol F (i + j) ⟨x.1 * y.1, IsMultiplicative.mul_mem x.2 y.2⟩
          map_add' := fun y₁ y₂ ↦ by
            rw [← map_add]; exact congrArg _ (Subtype.ext (mul_add x.1 y₁.1 y₂.1))
          map_smul' := fun r y ↦ by
            rw [← map_smul]; exact congrArg _ (Subtype.ext (mul_smul_comm r x.1 y.1)) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ← map_add]
        exact congrArg _ (Subtype.ext (add_mul x₁.1 x₂.1 y.1))
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, ← map_smul]
        exact congrArg _ (Subtype.ext (smul_mul_assoc r x.1 y.1)) }
    (fun _ hx ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun y ↦
      (principalSymbol_eq_zero_iff F _).mpr (by
        have h := IsMultiplicative.mul_mem hx y.2
        rwa [Nat.succ_add] at h))
    (fun _ hy ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun x ↦
      (principalSymbol_eq_zero_iff F _).mpr
        (IsMultiplicative.mul_mem (i := i) (j := j + 1) x.2 hy))

/-- Multiplying principal symbols of `x : F i` and `y : F j` via `gradedMul F i j` yields the
principal symbol of `x * y` in degree `i + j`. -/
@[simp]
theorem gradedMul_principalSymbol (i j : ℕ) (x : F i) (y : F j) :
    gradedMul F i j (principalSymbol F i x) (principalSymbol F j y) =
      principalSymbol F (i + j) ⟨x.1 * y.1, IsMultiplicative.mul_mem x.2 y.2⟩ := by
  rw [gradedMul]; exact LinearMap.liftQ₂_mk _ _ x y

private lemma gradedMul_mk_eq_cast {i j k : ℕ} (h : i + j = k) (x : F i) (y : F j) (z : F k)
    (hz : x.1 * y.1 = z.1) :
    _root_.cast (congrArg (GradedPiece F) h)
        (gradedMul F i j (principalSymbol F i x) (principalSymbol F j y)) =
      principalSymbol F k z := by
  rw [gradedMul_principalSymbol, gradedPiece_cast_mk F h]
  exact congrArg (principalSymbol F k) (Subtype.ext ((coe_cast_filtration F h _).trans hz))

/-- Degree-zero multiplicative identity `σ_0(1)` in `GradedPiece F 0`. -/
@[expose]
def gradedOne : GradedPiece F 0 := principalSymbol F 0 ⟨1, one_mem_zero F⟩

/-- Definitional unfolding of `Algebra.DescendingFiltration.gradedOne`. -/
theorem gradedOne_def :
    gradedOne F = principalSymbol F 0 ⟨1, one_mem_zero F⟩ := rfl

/-- Additive degree-zero scalar map `R →+ GradedPiece F 0`. -/
@[expose]
def gradedAlgebraMapZero : R →+ GradedPiece F 0 where
  toFun r := principalSymbol F 0 ⟨algebraMap R A r, algebraMap_mem_zero F r⟩
  map_zero' := by rw [principalSymbol_eq_zero_iff]; simp
  map_add' r s := by
    rw [← map_add]
    exact congrArg (principalSymbol F 0) (Subtype.ext (map_add (algebraMap R A) r s))

/-- Evaluation of `Algebra.DescendingFiltration.gradedAlgebraMapZero` on `r : R`. -/
@[simp, grind =]
theorem gradedAlgebraMapZero_apply (r : R) :
    gradedAlgebraMapZero F r =
      principalSymbol F 0 ⟨algebraMap R A r, algebraMap_mem_zero F r⟩ := rfl

/-- `GradedMonoid.GOne` instance on `GradedPiece F`. -/
instance instGOne : GradedMonoid.GOne (GradedPiece F) where
  one := gradedOne F

/-- `GradedMonoid.GMul` instance on `GradedPiece F`. -/
instance instGMul : GradedMonoid.GMul (GradedPiece F) where
  mul {_ _} x y := gradedMul F _ _ x y

/-- `GradedMonoid.GMonoid` instance on `GradedPiece F`. -/
instance instGMonoid : GradedMonoid.GMonoid (GradedPiece F) :=
  { instGMul F, instGOne F with
    one_mul := fun ⟨k, x⟩ ↦ Sigma.ext (Nat.zero_add k) <|
      heq_of_cast_eq (congrArg (GradedPiece F) (Nat.zero_add k)) <| by
        obtain ⟨x, rfl⟩ := principalSymbol_surjective F k x
        exact gradedMul_mk_eq_cast F (Nat.zero_add k) ⟨1, one_mem_zero F⟩ x x (one_mul x.1)
    mul_one := fun ⟨k, x⟩ ↦ Sigma.ext (Nat.add_zero k) <|
      heq_of_cast_eq (congrArg (GradedPiece F) (Nat.add_zero k)) <| by
        obtain ⟨x, rfl⟩ := principalSymbol_surjective F k x
        exact gradedMul_mk_eq_cast F (Nat.add_zero k) x ⟨1, one_mem_zero F⟩ x (mul_one x.1)
    mul_assoc := fun ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ ↦ Sigma.ext (Nat.add_assoc i j k) <|
      heq_of_cast_eq (congrArg (GradedPiece F) (Nat.add_assoc i j k)) <| by
        obtain ⟨x, rfl⟩ := principalSymbol_surjective F i x
        obtain ⟨y, rfl⟩ := principalSymbol_surjective F j y
        obtain ⟨z, rfl⟩ := principalSymbol_surjective F k z
        change _root_.cast _ (gradedMul F (i + j) k
            (gradedMul F i j (principalSymbol F i x) (principalSymbol F j y))
            (principalSymbol F k z)) =
          gradedMul F i (j + k) (principalSymbol F i x)
            (gradedMul F j k (principalSymbol F j y) (principalSymbol F k z))
        rw [gradedMul_principalSymbol, gradedMul_principalSymbol, gradedMul_principalSymbol]
        exact gradedMul_mk_eq_cast F (Nat.add_assoc i j k)
          ⟨x.1 * y.1, IsMultiplicative.mul_mem x.2 y.2⟩ z
          ⟨x.1 * (y.1 * z.1),
            IsMultiplicative.mul_mem x.2 (IsMultiplicative.mul_mem y.2 z.2)⟩
          (mul_assoc x.1 y.1 z.1) }

/-- `DirectSum.GRing` instance on `GradedPiece F`. -/
instance instGRing : DirectSum.GRing (GradedPiece F) where
  mul_zero x := (gradedMul F _ _ x).map_zero
  zero_mul x := by change gradedMul F _ _ 0 x = 0; rw [LinearMap.map_zero]; rfl
  mul_add x y z := (gradedMul F _ _ x).map_add y z
  add_mul x y z := by change gradedMul F _ _ (x + y) z = _; rw [LinearMap.map_add]; rfl
  natCast n := gradedAlgebraMapZero F n
  natCast_zero := by change gradedAlgebraMapZero F (0 : ℕ) = 0; rw [Nat.cast_zero, map_zero]
  natCast_succ n := by
    change gradedAlgebraMapZero F ((n + 1 : ℕ) : R) = gradedAlgebraMapZero F n + gradedOne F
    rw [Nat.cast_succ, map_add]; congr 1
    exact congrArg (principalSymbol F 0) (Subtype.ext (map_one (algebraMap R A)))
  intCast z := gradedAlgebraMapZero F z
  intCast_ofNat n := by
    change gradedAlgebraMapZero F ((n : ℤ) : R) = gradedAlgebraMapZero F n; norm_cast
  intCast_negSucc_ofNat n := by
    change gradedAlgebraMapZero F ((Int.negSucc n : ℤ) : R) =
      -gradedAlgebraMapZero F ((n + 1 : ℕ) : R)
    rw [Int.cast_negSucc, map_neg]

/-- `DirectSum.GSemiring` instance on `GradedPiece F`. -/
instance instGSemiring : DirectSum.GSemiring (GradedPiece F) :=
  @DirectSum.GRing.toGSemiring ℕ (GradedPiece F) _ _ (instGRing F)

/-- `DirectSum.GAlgebra` instance on `GradedPiece F`, which automatically induces
`_root_.Algebra R (AssociatedGraded F)` via Mathlib's `DirectSum.GAlgebra` instance. -/
instance instGAlgebra : DirectSum.GAlgebra R (GradedPiece F) where
  toFun := gradedAlgebraMapZero F
  map_one := congrArg (principalSymbol F 0) (Subtype.ext (map_one (algebraMap R A)))
  map_mul r s := Sigma.ext rfl <| heq_of_eq <| by
    change principalSymbol F 0 ⟨algebraMap R A (r * s), algebraMap_mem_zero F (r * s)⟩ =
      gradedMul F 0 0 (principalSymbol F 0 ⟨algebraMap R A r, algebraMap_mem_zero F r⟩)
        (principalSymbol F 0 ⟨algebraMap R A s, algebraMap_mem_zero F s⟩)
    rw [gradedMul_principalSymbol]
    exact congrArg (principalSymbol F 0) (Subtype.ext (map_mul (algebraMap R A) r s))
  commutes r := fun ⟨k, x⟩ ↦ Sigma.ext ((Nat.zero_add k).trans (Nat.add_zero k).symm) <|
    heq_of_cast_eq (congrArg (GradedPiece F) ((Nat.zero_add k).trans (Nat.add_zero k).symm)) <| by
      obtain ⟨x, rfl⟩ := principalSymbol_surjective F k x
      change _root_.cast _ (gradedMul F 0 k
          (principalSymbol F 0 ⟨algebraMap R A r, algebraMap_mem_zero F r⟩)
          (principalSymbol F k x)) =
        gradedMul F k 0 (principalSymbol F k x)
          (principalSymbol F 0 ⟨algebraMap R A r, algebraMap_mem_zero F r⟩)
      conv_rhs => rw [gradedMul_principalSymbol]
      exact gradedMul_mk_eq_cast F ((Nat.zero_add k).trans (Nat.add_zero k).symm)
        ⟨algebraMap R A r, algebraMap_mem_zero F r⟩ x
        ⟨x.1 * algebraMap R A r, IsMultiplicative.mul_mem x.2 (algebraMap_mem_zero F r)⟩
        (_root_.Algebra.commutes r x.1)
  smul_def r := fun ⟨k, x⟩ ↦ Sigma.ext (Nat.zero_add k).symm <|
    heq_of_cast_eq (congrArg (GradedPiece F) (Nat.zero_add k).symm) <| by
      obtain ⟨x, rfl⟩ := principalSymbol_surjective F k x
      change _root_.cast _ (r • principalSymbol F k x) =
        gradedMul F 0 k (principalSymbol F 0 ⟨algebraMap R A r, algebraMap_mem_zero F r⟩)
          (principalSymbol F k x)
      symm; rw [← map_smul]
      simpa only [_root_.cast_cast, _root_.cast_eq] using
        congrArg (_root_.cast (congrArg (GradedPiece F) (Nat.zero_add k).symm))
          (gradedMul_mk_eq_cast F (Nat.zero_add k)
            ⟨algebraMap R A r, algebraMap_mem_zero F r⟩ x (r • x)
            (_root_.Algebra.smul_def r x.1).symm)

/-- Associated graded `Ring` structure on `AssociatedGraded F`. -/
noncomputable instance instRingAssociatedGraded : Ring (AssociatedGraded F) :=
  DirectSum.ring (GradedPiece F)

/-- Multiplication of homogeneous symbols satisfies
`symbol F i x * symbol F j y = symbol F (i + j) (x * y)`. -/
@[simp, grind =]
theorem symbol_mul_symbol {i j : ℕ} (x : F i) (y : F j) :
    symbol F i x * symbol F j y =
      symbol F (i + j) ⟨x.1 * y.1, IsMultiplicative.mul_mem x.2 y.2⟩ := by
  simp only [symbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_mul_of]
  exact congrArg (DirectSum.of (GradedPiece F) (i + j)) (gradedMul_principalSymbol F i j x y)

/-- The homogeneous symbol of `1 : F 0` is `1 : AssociatedGraded F`. -/
@[simp, grind =]
theorem symbol_one : symbol F 0 ⟨1, one_mem_zero F⟩ = 1 := by rfl

/-- The homogeneous symbol of `algebraMap R A r` in degree `0` equals
`algebraMap R (AssociatedGraded F) r`. -/
@[simp, grind =]
theorem symbol_algebraMap (r : R) :
    symbol F 0 ⟨algebraMap R A r, algebraMap_mem_zero F r⟩ =
      algebraMap R (AssociatedGraded F) r := by
  change DirectSum.of (GradedPiece F) 0 (gradedAlgebraMapZero F r) = _; rfl

end RingStructure

/-! ### Filtered algebra homomorphisms and functoriality -/

/-- A unital `R`-algebra homomorphism `φ : A →ₐ[R] B` is filtered with respect to descending
filtrations `FA` and `FB` if `φ (FA n) ⊆ FB n` for every `n : ℕ`. -/
@[expose]
def IsFilteredAlgHom (FA : ℕ → Submodule R A) (FB : ℕ → Submodule R B) (φ : A →ₐ[R] B) : Prop :=
  ∀ (n : ℕ) ⦃a : A⦄, a ∈ FA n → φ a ∈ FB n

/-- Definitional unfolding of `Algebra.DescendingFiltration.IsFilteredAlgHom`. -/
theorem isFilteredAlgHom_def (FA : ℕ → Submodule R A) (FB : ℕ → Submodule R B) (φ : A →ₐ[R] B) :
    IsFilteredAlgHom FA FB φ = ∀ (n : ℕ) ⦃a : A⦄, a ∈ FA n → φ a ∈ FB n := rfl

/-- Characterization of `IsFilteredAlgHom` as degree-preserving membership on every `FA n`. -/
@[grind =]
theorem isFilteredAlgHom_iff (FA : ℕ → Submodule R A) (FB : ℕ → Submodule R B) (φ : A →ₐ[R] B) :
    IsFilteredAlgHom FA FB φ ↔ ∀ (n : ℕ) ⦃a : A⦄, a ∈ FA n → φ a ∈ FB n := Iff.rfl

/-- The identity `R`-algebra morphism is a filtered algebra morphism. -/
theorem isFilteredAlgHom_id (FA : ℕ → Submodule R A) :
    IsFilteredAlgHom FA FA (AlgHom.id R A) := fun _ _ ha ↦ ha

/-- Composition of filtered `R`-algebra morphisms is a filtered `R`-algebra morphism. -/
theorem IsFilteredAlgHom.comp {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    {FC : ℕ → Submodule R C} {ψ : B →ₐ[R] C} {φ : A →ₐ[R] B}
    (hψ : IsFilteredAlgHom FB FC ψ) (hφ : IsFilteredAlgHom FA FB φ) :
    IsFilteredAlgHom FA FC (ψ.comp φ) := fun n _ ha ↦ hψ n (hφ n ha)

/-- Induced `R`-linear map on the `n`-th graded piece from `hφ : IsFilteredAlgHom FA FB φ`. -/
@[expose]
def mapGradedPiece {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B} {φ : A →ₐ[R] B}
    (hφ : IsFilteredAlgHom FA FB φ) (n : ℕ) : GradedPiece FA n →ₗ[R] GradedPiece FB n :=
  Submodule.mapQ ((FA (n + 1)).comap (FA n).subtype) ((FB (n + 1)).comap (FB n).subtype)
    { toFun := fun x ↦ ⟨φ x.1, (isFilteredAlgHom_iff FA FB φ).mp hφ n x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add φ x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul φ r x.1) }
    (fun _ hx ↦ (isFilteredAlgHom_iff FA FB φ).mp hφ (n + 1) hx)

/-- `mapGradedPiece hφ n` sends the principal symbol of `x : FA n` to that of `φ x`. -/
@[simp]
theorem mapGradedPiece_principalSymbol {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    {φ : A →ₐ[R] B} (hφ : IsFilteredAlgHom FA FB φ) (n : ℕ) (x : FA n) :
    mapGradedPiece hφ n (principalSymbol FA n x) =
      principalSymbol FB n ⟨φ x.1, (isFilteredAlgHom_iff FA FB φ).mp hφ n x.2⟩ := by rfl

/-- Induced graded `R`-algebra homomorphism `AssociatedGraded FA →ₐ[R] AssociatedGraded FB` of a
filtered `R`-algebra homomorphism `φ : A →ₐ[R] B`. -/
noncomputable def mapAssociatedGraded {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    [IsMultiplicative FA] [IsMultiplicative FB] {φ : A →ₐ[R] B}
    (hφ : IsFilteredAlgHom FA FB φ) : AssociatedGraded FA →ₐ[R] AssociatedGraded FB :=
  AlgHom.ofLinearMap
    (DirectSum.toModule R ℕ (AssociatedGraded FB) fun n ↦
      DirectSum.lof R ℕ (GradedPiece FB) n ∘ₗ mapGradedPiece hφ n)
    (by
      rw [← symbol_one FA, symbol_def, LinearMap.comp_apply, DirectSum.toModule_lof,
        LinearMap.comp_apply, mapGradedPiece_principalSymbol, lof_principalSymbol, ← symbol_one FB]
      exact congrArg (symbol FB 0) (Subtype.ext (map_one φ)))
    (fun x y ↦ by
      let L := DirectSum.toModule R ℕ (AssociatedGraded FB) fun n ↦
        DirectSum.lof R ℕ (GradedPiece FB) n ∘ₗ mapGradedPiece hφ n
      have hl : ∀ (k : ℕ) (z : FA k), L (symbol FA k z) =
          symbol FB k ⟨φ z.1, (isFilteredAlgHom_iff FA FB φ).mp hφ k z.2⟩ := fun k z ↦ by
        rw [symbol_def, LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.comp_apply,
          mapGradedPiece_principalSymbol, lof_principalSymbol]
      refine symbol_induction x (by simp) (fun i a ↦ symbol_induction y (by simp) (fun j b ↦ ?_)
        (fun _ _ ih₁ ih₂ ↦ by rw [mul_add, map_add, map_add, ih₁, ih₂, mul_add]))
        (fun _ _ ih₁ ih₂ ↦ by rw [add_mul, map_add, map_add, ih₁, ih₂, add_mul])
      change L (symbol FA i a * symbol FA j b) = L (symbol FA i a) * L (symbol FA j b)
      rw [symbol_mul_symbol, hl, hl, hl, symbol_mul_symbol]
      exact congrArg (symbol FB (i + j)) (Subtype.ext (map_mul φ a.1 b.1)))

/-- Underlying `R`-linear map formula for `Algebra.DescendingFiltration.mapAssociatedGraded`. -/
theorem mapAssociatedGraded_def {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    [IsMultiplicative FA] [IsMultiplicative FB] {φ : A →ₐ[R] B}
    (hφ : IsFilteredAlgHom FA FB φ) :
    (mapAssociatedGraded hφ).toLinearMap =
      DirectSum.toModule R ℕ (AssociatedGraded FB) fun n ↦
        DirectSum.lof R ℕ (GradedPiece FB) n ∘ₗ mapGradedPiece hφ n := by rfl

/-- `mapAssociatedGraded hφ` maps homogeneous symbols `symbol FA n x` to `symbol FB n (φ x)`. -/
@[simp, grind =]
theorem mapAssociatedGraded_symbol {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    [IsMultiplicative FA] [IsMultiplicative FB] {φ : A →ₐ[R] B}
    (hφ : IsFilteredAlgHom FA FB φ) {n : ℕ} (x : FA n) :
    mapAssociatedGraded hφ (symbol FA n x) =
      symbol FB n ⟨φ x.1, (isFilteredAlgHom_iff FA FB φ).mp hφ n x.2⟩ := by
  change (mapAssociatedGraded hφ).toLinearMap (DirectSum.lof R ℕ _ n (principalSymbol FA n x)) = _
  rw [mapAssociatedGraded_def, DirectSum.toModule_lof, LinearMap.comp_apply,
    mapGradedPiece_principalSymbol, lof_principalSymbol]

/-- Functoriality of `mapAssociatedGraded` on the identity filtered algebra morphism. -/
@[simp]
theorem mapAssociatedGraded_id (FA : ℕ → Submodule R A) [IsMultiplicative FA] :
    mapAssociatedGraded (isFilteredAlgHom_id FA) = AlgHom.id R (AssociatedGraded FA) :=
  AlgHom.toLinearMap_injective <| linearMap_ext_symbol fun _ x ↦
    mapAssociatedGraded_symbol (isFilteredAlgHom_id FA) x

/-- Functoriality of `mapAssociatedGraded` under composition of filtered `R`-algebra morphisms. -/
theorem mapAssociatedGraded_comp {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    {FC : ℕ → Submodule R C} [IsMultiplicative FA] [IsMultiplicative FB]
    [IsMultiplicative FC] {ψ : B →ₐ[R] C} {φ : A →ₐ[R] B}
    (hψ : IsFilteredAlgHom FB FC ψ) (hφ : IsFilteredAlgHom FA FB φ) :
    mapAssociatedGraded (hψ.comp hφ) = (mapAssociatedGraded hψ).comp (mapAssociatedGraded hφ) :=
  AlgHom.toLinearMap_injective <| linearMap_ext_symbol fun _ x ↦ by
    change mapAssociatedGraded (hψ.comp hφ) (symbol FA _ x) =
      mapAssociatedGraded hψ (mapAssociatedGraded hφ (symbol FA _ x))
    simp

private lemma mapAssociatedGraded_apply_deg {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    [IsMultiplicative FA] [IsMultiplicative FB] {φ : A →ₐ[R] B}
    (hφ : IsFilteredAlgHom FA FB φ) (z : AssociatedGraded FA) (n : ℕ) :
    (mapAssociatedGraded hφ z) n = mapGradedPiece hφ n (z n) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of m a =>
    obtain ⟨x, rfl⟩ := principalSymbol_surjective FA m a
    rw [← DirectSum.lof_eq_of R ℕ (GradedPiece FA) m, lof_principalSymbol,
      mapAssociatedGraded_symbol, symbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of,
      symbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of]
    rcases eq_or_ne m n with rfl | hne
    · simp
    · rw [DirectSum.of_eq_of_ne _ _ _ hne.symm, DirectSum.of_eq_of_ne _ _ _ hne.symm, map_zero]
  | add u v ihu ihv =>
    simp only [map_add, DirectSum.add_apply, ihu, ihv]

/-! ### Compatible subalgebra filtrations -/

/-- Restriction of a descending filtration `F : ℕ → Submodule R A` to a subalgebra
`S : Subalgebra R A`: `(subalgebraRestrict S F n) = (F n).comap S.toSubmodule.subtype`. -/
@[expose]
def subalgebraRestrict (S : Subalgebra R A) (F : ℕ → Submodule R A) (n : ℕ) : Submodule R S :=
  (F n).comap S.toSubmodule.subtype

/-- Definitional unfolding of `Algebra.DescendingFiltration.subalgebraRestrict`. -/
theorem subalgebraRestrict_def (S : Subalgebra R A) (F : ℕ → Submodule R A) (n : ℕ) :
    subalgebraRestrict S F n = (F n).comap S.toSubmodule.subtype := rfl

/-- An element `x : S` lies in `subalgebraRestrict S F n` iff `(x : A) ∈ F n`. -/
@[simp, grind =]
theorem mem_subalgebraRestrict_iff (S : Subalgebra R A) (F : ℕ → Submodule R A)
    (n : ℕ) (x : S) : x ∈ subalgebraRestrict S F n ↔ (x : A) ∈ F n := Iff.rfl

/-- Restricting a multiplicative descending filtration to a subalgebra yields a multiplicative
descending filtration. -/
instance instIsMultiplicativeSubalgebraRestrict (S : Subalgebra R A)
    (F : ℕ → Submodule R A) [IsMultiplicative F] :
    IsMultiplicative (subalgebraRestrict S F) where
  top_zero := by ext x; simp [IsMultiplicative.top_zero]
  antitone _ _ hmn _ hx := IsMultiplicative.antitone (F := F) hmn hx
  mul_mem _ _ _ _ hx hy := IsMultiplicative.mul_mem (F := F) hx hy

/-- The subalgebra inclusion `S.val : S →ₐ[R] A` is a filtered `R`-algebra homomorphism from
`subalgebraRestrict S F` to `F`. -/
theorem isFilteredAlgHom_subalgebraVal (S : Subalgebra R A) (F : ℕ → Submodule R A) :
    IsFilteredAlgHom (subalgebraRestrict S F) F S.val := fun _ _ hx ↦ hx

/-- Canonical `R`-algebra homomorphism `AssociatedGraded (subalgebraRestrict S F) →ₐ[R]
AssociatedGraded F` induced by the subalgebra inclusion `S.val : S →ₐ[R] A`. -/
@[expose]
noncomputable def subalgebraMap (S : Subalgebra R A) (F : ℕ → Submodule R A)
    [IsMultiplicative F] :
    AssociatedGraded (subalgebraRestrict S F) →ₐ[R] AssociatedGraded F :=
  mapAssociatedGraded (isFilteredAlgHom_subalgebraVal S F)

/-- Definitional unfolding of `Algebra.DescendingFiltration.subalgebraMap`. -/
theorem subalgebraMap_def (S : Subalgebra R A) (F : ℕ → Submodule R A) [IsMultiplicative F] :
    subalgebraMap S F = mapAssociatedGraded (isFilteredAlgHom_subalgebraVal S F) := rfl

/-- `subalgebraMap S F` maps the homogeneous symbol of `x : subalgebraRestrict S F n` to the
homogeneous symbol of `(x : A)` in `AssociatedGraded F`. -/
@[simp, grind =]
theorem subalgebraMap_symbol (S : Subalgebra R A) (F : ℕ → Submodule R A) [IsMultiplicative F]
    {n : ℕ} (x : subalgebraRestrict S F n) :
    subalgebraMap S F (symbol (subalgebraRestrict S F) n x) = symbol F n ⟨(x.1 : A), x.2⟩ :=
  mapAssociatedGraded_symbol (isFilteredAlgHom_subalgebraVal S F) x

/-- The induced map `subalgebraMap S F : AssociatedGraded (subalgebraRestrict S F) →ₐ[R]
AssociatedGraded F` is injective for every subalgebra `S : Subalgebra R A`. -/
theorem subalgebraMap_injective (S : Subalgebra R A) (F : ℕ → Submodule R A)
    [IsMultiplicative F] : Function.Injective (subalgebraMap S F) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  ext n
  have hdeg : mapGradedPiece (isFilteredAlgHom_subalgebraVal S F) n (z n) = 0 := by
    rw [← mapAssociatedGraded_apply_deg (isFilteredAlgHom_subalgebraVal S F) z n,
      ← subalgebraMap_def, hz, DirectSum.zero_apply]
  obtain ⟨x, hx⟩ := principalSymbol_surjective (subalgebraRestrict S F) n (z n)
  rw [← hx] at hdeg ⊢
  rw [mapGradedPiece_principalSymbol, principalSymbol_eq_zero_iff] at hdeg
  exact (principalSymbol_eq_zero_iff (subalgebraRestrict S F) x).mpr hdeg

end DescendingFiltration

/-! ### Compiled positive and negative sharpness witnesses -/

section Witnesses

/-- Positive witness: the `(X)`-adic descending filtration on `Polynomial ℚ` is multiplicative. -/
theorem xAdic_isMultiplicative :
    IsMultiplicative (fun n : ℕ ↦
      (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ n}).restrictScalars ℚ) where
  top_zero := by
    ext p
    simp
  antitone m n hmn p hp := by
    change p ∈ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ n} at hp
    change p ∈ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ m}
    rw [Ideal.mem_span_singleton] at hp ⊢
    exact (pow_dvd_pow (Polynomial.X : Polynomial ℚ) hmn).trans hp
  mul_mem i j a b ha hb := by
    change a ∈ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ i} at ha
    change b ∈ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ j} at hb
    change a * b ∈ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ (i + j)}
    rw [Ideal.mem_span_singleton] at ha hb ⊢
    rw [pow_add]
    exact mul_dvd_mul ha hb

/-- Positive witness: in the `(X)`-adic descending filtration on `Polynomial ℚ`, the degree-`1`
symbol of `Polynomial.X` is nonzero, and `AssociatedGraded F` is nontrivial. -/
theorem xAdic_symbol_X_ne_zero_and_nontrivial :
    let F : ℕ → Submodule ℚ (Polynomial ℚ) := fun n ↦
      (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ n}).restrictScalars ℚ
    ∃ hX : Polynomial.X ∈ F 1,
      symbol F 1 ⟨Polynomial.X, hX⟩ ≠ 0 ∧ Nontrivial (AssociatedGraded F) := by
  intro F
  have hX : Polynomial.X ∈ F 1 := by
    change (Polynomial.X : Polynomial ℚ) ∈ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 1}
    rw [pow_one]
    exact Ideal.subset_span rfl
  have hne : symbol F 1 ⟨Polynomial.X, hX⟩ ≠ 0 := by
    rw [ne_eq, symbol_eq_zero_iff]
    change ¬ ((Polynomial.X : Polynomial ℚ) ∈ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2})
    rw [Ideal.mem_span_singleton]
    intro hdvd
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero
    simp at hdeg
  exact ⟨hX, hne, nontrivial_iff.mpr ⟨symbol F 1 ⟨Polynomial.X, hX⟩, 0, hne⟩⟩

/-- Negative sharpness witness: a constant `⊥` filtration on `ℚ` fails `IsMultiplicative` because
`F 0 = ⊥ ≠ ⊤`. -/
theorem not_isMultiplicative_bot_zero :
    ¬ IsMultiplicative (fun _ : ℕ ↦ (⊥ : Submodule ℚ ℚ)) := by
  intro h
  have h0 : (⊥ : Submodule ℚ ℚ) = ⊤ := h.top_zero
  have h1 : (1 : ℚ) ∈ (⊥ : Submodule ℚ ℚ) := h0 ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at h1
  exact one_ne_zero h1

/-- Negative sharpness witness: a sequence on `ℚ` with `F 0 = ⊤`, `F 1 = ⊥`, `F 2 = ⊤` fails
`IsMultiplicative` because it is not antitone. -/
theorem not_isMultiplicative_nonAntitone :
    ¬ IsMultiplicative (fun n : ℕ ↦ if n = 1 then (⊥ : Submodule ℚ ℚ) else ⊤) := by
  intro h
  have hle := h.antitone (show (1 : ℕ) ≤ 2 by omega)
  have h1 : (1 : ℚ) ∈ (⊥ : Submodule ℚ ℚ) := by
    have hmem : (1 : ℚ) ∈ (if (2 : ℕ) = 1 then (⊥ : Submodule ℚ ℚ) else ⊤) := by simp
    simpa using hle hmem
  rw [Submodule.mem_bot] at h1
  exact one_ne_zero h1

end Witnesses

end Algebra.DescendingFiltration
