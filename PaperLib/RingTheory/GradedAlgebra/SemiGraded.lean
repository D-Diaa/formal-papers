module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Semi-Graded Rings, Modules, and Localizable Semi-Graded Modules

Paper-independent, universe-polymorphic theory of $\mathbb{Z}$-semi-graded rings and modules
following Lezama and Latorre (2017):

1. **Semi-graded rings**: `SemiGraded.SemiGradedRing`, `SemiGraded.decomposeR`,
   `SemiGraded.IsPositivelySemiGraded`, and bridges `SemiGraded.ofGradedRing` /
   `SemiGraded.ofNatGradedRing` from Mathlib's `GradedRing`.
2. **Semi-graded modules, submodules, quotients, and generation**: `SemiGraded.SemiGradedModule`,
   `SemiGraded.decomposeM`, `SemiGraded.IsSemiGradedSubmodule`,
   `SemiGraded.isSemiGradedSubmodule_tfae`, `SemiGraded.submoduleSemiGradedModule`,
   `SemiGraded.quotientSemiGradedModule`, lattice closure, `SemiGraded.sgSpan`, and
   `SemiGraded.IsSGFinitelyGenerated`.
3. **Positive truncation ideals, left/bi-homogeneous elements, and LSG modules**:
   `SemiGraded.posTruncIdeal`, `SemiGraded.leftHomogComp`, `SemiGraded.biHomogComp`,
   `SemiGraded.leftHomog`, `SemiGraded.biHomog`, and `SemiGraded.IsLocalizableSemiGraded` with
   closure under submodules, quotients, finite products, and arbitrary direct sums.
4. **Homogeneous morphisms**: `SemiGraded.HomogeneousRingHom`, `SemiGraded.HomogeneousLinearMap`,
   `SemiGraded.HomogeneousLinearEquiv`, and `SemiGraded.bijective_homog_inv_homog`.
-/

public section

open DirectSum

namespace SemiGraded

universe u v w

/-! ### 1. Semi-graded rings -/

/-- A $\mathbb{Z}$-semi-graded ring is a ring `R` with an internal direct sum decomposition
`R = ⨁_{n : ℤ} comp n` into additive subgroups such that `1 ∈ comp 0` and products of elements in
degrees `m` and `n` have zero component in every degree `k > m + n`. -/
class SemiGradedRing (R : Type u) [Ring R] where
  /-- The homogeneous additive subgroup of degree `n : ℤ`. -/
  comp : ℤ → AddSubgroup R
  /-- The internal direct sum decomposition of `R` into its homogeneous components. -/
  decomp : DirectSum.Decomposition comp
  /-- The multiplicative identity lies in degree zero. -/
  one_mem' : (1 : R) ∈ comp 0
  /-- Products of elements of degrees `m` and `n` vanish in degrees strictly above `m + n`. -/
  mul_mem_le' : ∀ {m n : ℤ} {r s : R}, r ∈ comp m → s ∈ comp n → ∀ k : ℤ, m + n < k →
    (@DirectSum.decompose ℤ R (AddSubgroup R) _ _ _ _ comp decomp (r * s) k : R) = 0

/-- Canonical `DirectSum.Decomposition` instance on the components of a semi-graded ring. -/
instance instDecomposition (R : Type u) [Ring R] [SemiGradedRing R] :
    DirectSum.Decomposition (SemiGradedRing.comp (R := R)) :=
  SemiGradedRing.decomp

section RingAPI
variable {R : Type u} [Ring R] [SemiGradedRing R]

/-- The multiplicative identity of a semi-graded ring lies in degree zero. -/
theorem one_mem : (1 : R) ∈ SemiGradedRing.comp (R := R) 0 := SemiGradedRing.one_mem'

/-- The degree-`k` homogeneous component of an element `r` in a semi-graded ring. -/
def decomposeR (r : R) (k : ℤ) : R :=
  (DirectSum.decompose (SemiGradedRing.comp (R := R)) r k : R)

theorem decomposeR_def (r : R) (k : ℤ) :
    decomposeR r k = (DirectSum.decompose (SemiGradedRing.comp (R := R)) r k : R) := by rfl

@[simp] theorem decomposeR_mem (r : R) (k : ℤ) :
    decomposeR r k ∈ SemiGradedRing.comp (R := R) k :=
  (DirectSum.decompose (SemiGradedRing.comp (R := R)) r k).2

theorem decomposeR_of_mem_same {r : R} {k : ℤ}
    (hr : r ∈ SemiGradedRing.comp (R := R) k) : decomposeR r k = r :=
  DirectSum.decompose_of_mem_same (SemiGradedRing.comp (R := R)) hr

theorem decomposeR_of_mem_ne {r : R} {m k : ℤ}
    (hr : r ∈ SemiGradedRing.comp (R := R) m) (hmk : m ≠ k) : decomposeR r k = 0 :=
  DirectSum.decompose_of_mem_ne (SemiGradedRing.comp (R := R)) hr hmk

@[simp] theorem decomposeR_zero (k : ℤ) : decomposeR (0 : R) k = 0 := by
  rw [decomposeR_def, DirectSum.decompose_zero]; rfl

@[simp] theorem decomposeR_add (r s : R) (k : ℤ) :
    decomposeR (r + s) k = decomposeR r k + decomposeR s k := by
  simp only [decomposeR_def, DirectSum.decompose_add, DirectSum.add_apply, AddSubgroup.coe_add]

@[simp] theorem decomposeR_neg (r : R) (k : ℤ) : decomposeR (-r) k = -decomposeR r k := by
  rw [decomposeR_def, DirectSum.decompose_neg,
    show (-(DirectSum.decompose (SemiGradedRing.comp (R := R)) r)) k =
      -(DirectSum.decompose (SemiGradedRing.comp (R := R)) r k) from rfl,
    AddSubgroup.coe_neg, decomposeR_def]

@[simp] theorem decomposeR_sub (r s : R) (k : ℤ) :
    decomposeR (r - s) k = decomposeR r k - decomposeR s k := by
  rw [decomposeR_def, DirectSum.decompose_sub, DirectSum.sub_apply, AddSubgroup.coe_sub,
    decomposeR_def, decomposeR_def]

/-- Every element of a semi-graded ring is the finite sum of its nonzero homogeneous components. -/
theorem sum_support_decomposeR
    [∀ (i : ℤ) (x : SemiGradedRing.comp (R := R) i), Decidable (x ≠ 0)] (r : R) :
    ∑ k ∈ (DirectSum.decompose (SemiGradedRing.comp (R := R)) r).support, decomposeR r k = r :=
  DirectSum.sum_support_decompose (SemiGradedRing.comp (R := R)) r

/-- A nonzero element belonging to two homogeneous components has equal degrees. -/
theorem degree_eq_of_mem_mem {r : R} {m n : ℤ}
    (hm : r ∈ SemiGradedRing.comp (R := R) m) (hn : r ∈ SemiGradedRing.comp (R := R) n)
    (hr : r ≠ 0) : m = n :=
  DirectSum.degree_eq_of_mem_mem (SemiGradedRing.comp (R := R)) hm hn hr

/-- Products of elements in degrees `m` and `n` have zero component in every degree `k > m + n`. -/
theorem mul_mem_le {m n : ℤ} {r s : R}
    (hr : r ∈ SemiGradedRing.comp (R := R) m) (hs : s ∈ SemiGradedRing.comp (R := R) n)
    {k : ℤ} (hk : m + n < k) : decomposeR (r * s) k = 0 :=
  SemiGradedRing.mul_mem_le' hr hs k hk

end RingAPI

/-- A semi-graded ring is positively semi-graded if all negative-degree components vanish. -/
def IsPositivelySemiGraded (R : Type u) [Ring R] [SemiGradedRing R] : Prop :=
  ∀ n : ℤ, n < 0 → SemiGradedRing.comp (R := R) n = ⊥

theorem isPositivelySemiGraded_def (R : Type u) [Ring R] [SemiGradedRing R] :
    IsPositivelySemiGraded R = (∀ n : ℤ, n < 0 → SemiGradedRing.comp (R := R) n = ⊥) := by rfl

section PosRingAPI
variable {R : Type u} [Ring R] [SemiGradedRing R]

@[simp] theorem isPositivelySemiGraded_iff :
    IsPositivelySemiGraded R ↔ ∀ n : ℤ, n < 0 → SemiGradedRing.comp (R := R) n = ⊥ := by rfl

/-- In a positively semi-graded ring, every element of a negative-degree component is zero. -/
theorem eq_zero_of_mem_neg (hpos : IsPositivelySemiGraded R) {n : ℤ} (hn : n < 0)
    {r : R} (hr : r ∈ SemiGradedRing.comp (R := R) n) : r = 0 := by
  rwa [hpos n hn, AddSubgroup.mem_bot] at hr

/-- In a positively semi-graded ring, all negative-degree components of any element vanish. -/
theorem decomposeR_eq_zero_of_neg (hpos : IsPositivelySemiGraded R) (r : R) {n : ℤ} (hn : n < 0) :
    decomposeR r n = 0 :=
  eq_zero_of_mem_neg hpos hn (decomposeR_mem r n)

end PosRingAPI

section GradedBridge
variable {R : Type u} [Ring R]

/-- Every $\mathbb{Z}$-graded ring in Mathlib's `GradedRing` sense is canonically semi-graded. -/
@[instance_reducible]
def ofGradedRing (𝒜 : ℤ → AddSubgroup R) [GradedRing 𝒜] : SemiGradedRing R where
  comp := 𝒜
  decomp := inferInstance
  one_mem' := SetLike.GradedOne.one_mem
  mul_mem_le' hr hs _ hk :=
    DirectSum.decompose_of_mem_ne 𝒜 (SetLike.GradedMul.mul_mem hr hs) (ne_of_lt hk)

@[simp] theorem ofGradedRing_comp (𝒜 : ℤ → AddSubgroup R) [GradedRing 𝒜] (n : ℤ) :
    (ofGradedRing 𝒜).comp n = 𝒜 n := by rfl

private def natExtendComp (𝒜 : ℕ → AddSubgroup R) : ℤ → AddSubgroup R
  | (n : ℕ) => 𝒜 n
  | Int.negSucc _ => ⊥

private def natExtendOf (𝒜 : ℕ → AddSubgroup R) (n : ℕ) :
    𝒜 n →+ ⨁ z : ℤ, natExtendComp 𝒜 z :=
  (DirectSum.of (fun z : ℤ ↦ natExtendComp 𝒜 z) (n : ℤ)).comp
    { toFun := fun a ↦ ⟨a.1, a.2⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

private def natExtendDecompose (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜] :
    R →+ ⨁ z : ℤ, natExtendComp 𝒜 z :=
  (DirectSum.toAddMonoid (natExtendOf 𝒜)).comp (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom

@[instance_reducible]
private def natExtendDecomposition (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜] :
    DirectSum.Decomposition (natExtendComp 𝒜) :=
  DirectSum.Decomposition.ofAddHom (natExtendComp 𝒜) (natExtendDecompose 𝒜)
    (by
      ext x
      have hcomp : (DirectSum.coeAddMonoidHom (natExtendComp 𝒜)).comp
          (DirectSum.toAddMonoid (natExtendOf 𝒜)) = DirectSum.coeAddMonoidHom 𝒜 := by
        apply DirectSum.addHom_ext; intro n a
        simp [natExtendOf]
      exact (DFunLike.congr_fun hcomp (DirectSum.decomposeAddEquiv 𝒜 x)).trans
        ((DirectSum.decompose 𝒜).left_inv x))
    (by
      apply DirectSum.addHom_ext; intro z a
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, DirectSum.coeAddMonoidHom_of]
      cases z with
      | ofNat n =>
        have hdec : DirectSum.decomposeAddEquiv 𝒜 (a : R) =
            DirectSum.of (fun m : ℕ ↦ 𝒜 m) n ⟨a.1, a.2⟩ := DirectSum.decompose_of_mem 𝒜 a.2
        change DirectSum.toAddMonoid (natExtendOf 𝒜) (DirectSum.decomposeAddEquiv 𝒜 (a : R)) = _
        rw [hdec, DirectSum.toAddMonoid_of]; rfl
      | negSucc k =>
        have ha0 : a = 0 := Subtype.ext (AddSubgroup.mem_bot.mp a.2)
        subst ha0; simp)

/-- Every $\mathbb{N}$-graded ring extends by zero in negative degrees to a positively semi-graded
ring. -/
@[instance_reducible]
def ofNatGradedRing (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜] : SemiGradedRing R where
  comp := natExtendComp 𝒜
  decomp := natExtendDecomposition 𝒜
  one_mem' := SetLike.GradedOne.one_mem (A := 𝒜)
  mul_mem_le' {m n r s} hr hs k hk := by
    let _ := natExtendDecomposition 𝒜
    cases m with
    | negSucc _ => rw [AddSubgroup.mem_bot.mp hr, zero_mul, DirectSum.decompose_zero]; rfl
    | ofNat a =>
      cases n with
      | negSucc _ => rw [AddSubgroup.mem_bot.mp hs, mul_zero, DirectSum.decompose_zero]; rfl
      | ofNat b =>
        have hmul : r * s ∈ natExtendComp 𝒜 ((a + b : ℕ) : ℤ) :=
          SetLike.GradedMul.mul_mem (A := 𝒜) hr hs
        have hne : ((a + b : ℕ) : ℤ) ≠ k := by
          rw [Nat.cast_add]; exact ne_of_lt hk
        exact DirectSum.decompose_of_mem_ne (natExtendComp 𝒜) hmul hne

@[simp] theorem ofNatGradedRing_comp_natCast (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜] (n : ℕ) :
    (ofNatGradedRing 𝒜).comp (n : ℤ) = 𝒜 n := by rfl

@[simp] theorem ofNatGradedRing_comp_neg (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜]
    {n : ℤ} (hn : n < 0) : (ofNatGradedRing 𝒜).comp n = ⊥ := by
  cases n with
  | ofNat a => exact absurd hn (Int.not_lt.mpr (Int.natCast_nonneg a))
  | negSucc _ => rfl

/-- The semi-graded ring obtained by extending an $\mathbb{N}$-graded ring is positively
semi-graded. -/
theorem isPositivelySemiGraded_ofNatGradedRing (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜] :
    @IsPositivelySemiGraded R _ (ofNatGradedRing 𝒜) :=
  fun _ hn ↦ ofNatGradedRing_comp_neg 𝒜 hn

end GradedBridge

/-! ### 2. Semi-graded modules, submodules, quotients, and generation -/

/-- A $\mathbb{Z}$-semi-graded left `R`-module is an `R`-module `M` with an internal direct sum
decomposition `M = ⨁_{n : ℤ} comp n` into additive subgroups such that scalar multiplication by
elements of degree `m` on elements of degree `n` has zero component in every degree `k > m + n`. -/
class SemiGradedModule (R : Type u) [Ring R] [SemiGradedRing R]
    (M : Type v) [AddCommGroup M] [Module R M] where
  /-- The homogeneous additive subgroup of degree `n : ℤ`. -/
  comp : ℤ → AddSubgroup M
  /-- The internal direct sum decomposition of `M` into its homogeneous components. -/
  decomp : DirectSum.Decomposition comp
  /-- Scalar multiplication by elements of degree `m` on degree `n` vanishes above `m + n`. -/
  smul_mem_le' : ∀ {m n : ℤ} {r : R} {x : M}, r ∈ SemiGradedRing.comp (R := R) m → x ∈ comp n →
    ∀ k : ℤ, m + n < k →
      (@DirectSum.decompose ℤ M (AddSubgroup M) _ _ _ _ comp decomp (r • x) k : M) = 0

/-- Canonical `DirectSum.Decomposition` instance on the components of a semi-graded module. -/
instance instDecompositionModule (R : Type u) [Ring R] [SemiGradedRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [SemiGradedModule R M] :
    DirectSum.Decomposition (SemiGradedModule.comp (R := R) (M := M)) :=
  SemiGradedModule.decomp

section ModuleAPI
variable {R : Type u} [Ring R] [SemiGradedRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [SemiGradedModule R M]

/-- The degree-`k` homogeneous component of an element `x` in a semi-graded module. -/
def decomposeM (x : M) (k : ℤ) : M :=
  (DirectSum.decompose (SemiGradedModule.comp (R := R) (M := M)) x k : M)

theorem decomposeM_def (x : M) (k : ℤ) :
    decomposeM (R := R) x k =
      (DirectSum.decompose (SemiGradedModule.comp (R := R) (M := M)) x k : M) := by rfl

@[simp] theorem decomposeM_mem (x : M) (k : ℤ) :
    decomposeM (R := R) x k ∈ SemiGradedModule.comp (R := R) (M := M) k :=
  (DirectSum.decompose (SemiGradedModule.comp (R := R) (M := M)) x k).2

theorem decomposeM_of_mem_same {x : M} {k : ℤ}
    (hx : x ∈ SemiGradedModule.comp (R := R) (M := M) k) : decomposeM (R := R) x k = x :=
  DirectSum.decompose_of_mem_same (SemiGradedModule.comp (R := R) (M := M)) hx

theorem decomposeM_of_mem_ne {x : M} {m k : ℤ}
    (hx : x ∈ SemiGradedModule.comp (R := R) (M := M) m) (hmk : m ≠ k) :
    decomposeM (R := R) x k = 0 :=
  DirectSum.decompose_of_mem_ne (SemiGradedModule.comp (R := R) (M := M)) hx hmk

@[simp] theorem decomposeM_zero (k : ℤ) : decomposeM (R := R) (0 : M) k = 0 := by
  rw [decomposeM_def, DirectSum.decompose_zero]; rfl

@[simp] theorem decomposeM_add (x y : M) (k : ℤ) :
    decomposeM (R := R) (x + y) k = decomposeM (R := R) x k + decomposeM (R := R) y k := by
  simp only [decomposeM_def, DirectSum.decompose_add, DirectSum.add_apply, AddSubgroup.coe_add]

@[simp] theorem decomposeM_neg (x : M) (k : ℤ) :
    decomposeM (R := R) (-x) k = -decomposeM (R := R) x k := by
  rw [decomposeM_def, DirectSum.decompose_neg,
    show (-(DirectSum.decompose (SemiGradedModule.comp (R := R) (M := M)) x)) k =
      -(DirectSum.decompose (SemiGradedModule.comp (R := R) (M := M)) x k) from rfl,
    AddSubgroup.coe_neg, decomposeM_def]

@[simp] theorem decomposeM_sub (x y : M) (k : ℤ) :
    decomposeM (R := R) (x - y) k = decomposeM (R := R) x k - decomposeM (R := R) y k := by
  rw [decomposeM_def, DirectSum.decompose_sub, DirectSum.sub_apply, AddSubgroup.coe_sub,
    decomposeM_def, decomposeM_def]

/-- Every element of a semi-graded module is the finite sum of its nonzero homogeneous parts. -/
theorem sum_support_decomposeM
    [∀ (i : ℤ) (x : SemiGradedModule.comp (R := R) (M := M) i), Decidable (x ≠ 0)] (x : M) :
    ∑ k ∈ (DirectSum.decompose (SemiGradedModule.comp (R := R) (M := M)) x).support,
      decomposeM (R := R) x k = x :=
  DirectSum.sum_support_decompose (SemiGradedModule.comp (R := R) (M := M)) x

/-- Scalar multiplication by `r` of degree `m` on `x` of degree `n` vanishes above `m + n`. -/
theorem smul_mem_le {m n : ℤ} {r : R} {x : M}
    (hr : r ∈ SemiGradedRing.comp (R := R) m)
    (hx : x ∈ SemiGradedModule.comp (R := R) (M := M) n)
    {k : ℤ} (hk : m + n < k) : decomposeM (R := R) (r • x) k = 0 :=
  SemiGradedModule.smul_mem_le' hr hx k hk

end ModuleAPI

/-- Every semi-graded ring is a semi-graded left module over itself. -/
instance instSemiGradedModuleSelf (R : Type u) [Ring R] [SemiGradedRing R] :
    SemiGradedModule R R where
  comp := SemiGradedRing.comp
  decomp := SemiGradedRing.decomp
  smul_mem_le' hr hx k hk := SemiGradedRing.mul_mem_le' hr hx k hk

/-- A semi-graded module is positively semi-graded if all negative-degree components vanish. -/
def IsPositivelySemiGradedModule (R : Type u) [Ring R] [SemiGradedRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [SemiGradedModule R M] : Prop :=
  ∀ n : ℤ, n < 0 → SemiGradedModule.comp (R := R) (M := M) n = ⊥

theorem isPositivelySemiGradedModule_def (R : Type u) [Ring R] [SemiGradedRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [SemiGradedModule R M] :
    IsPositivelySemiGradedModule R M =
      (∀ n : ℤ, n < 0 → SemiGradedModule.comp (R := R) (M := M) n = ⊥) := by rfl

section ModuleSubAPI
variable {R : Type u} [Ring R] [SemiGradedRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [SemiGradedModule R M]

@[simp] theorem comp_self (n : ℤ) :
    SemiGradedModule.comp (R := R) (M := R) n = SemiGradedRing.comp (R := R) n := by rfl

@[simp] theorem decomposeM_self (r : R) (k : ℤ) :
    decomposeM (R := R) (M := R) r k = decomposeR r k := by rfl

@[simp] theorem isPositivelySemiGradedModule_iff :
    IsPositivelySemiGradedModule R M ↔
      ∀ n : ℤ, n < 0 → SemiGradedModule.comp (R := R) (M := M) n = ⊥ := by rfl

/-- A submodule of a semi-graded module is semi-graded if it contains all homogeneous components
of each of its elements. -/
def IsSemiGradedSubmodule (N : Submodule R M) : Prop :=
  DirectSum.SetLike.IsHomogeneous (SemiGradedModule.comp (R := R) (M := M)) N

theorem isSemiGradedSubmodule_def (N : Submodule R M) :
    IsSemiGradedSubmodule (R := R) N =
      DirectSum.SetLike.IsHomogeneous (SemiGradedModule.comp (R := R) (M := M)) N := by rfl

@[simp] theorem isSemiGradedSubmodule_iff {N : Submodule R M} :
    IsSemiGradedSubmodule (R := R) N ↔
      ∀ x ∈ N, ∀ n : ℤ, decomposeM (R := R) x n ∈ N :=
  ⟨fun h _ hx n ↦ h n hx, fun h n _ hx ↦ h _ hx n⟩

private def subComp (N : Submodule R M) (n : ℤ) : AddSubgroup N :=
  (SemiGradedModule.comp (R := R) (M := M) n).addSubgroupOf N.toAddSubgroup

private def quotComp (N : Submodule R M) (n : ℤ) : AddSubgroup (M ⧸ N) :=
  (SemiGradedModule.comp (R := R) (M := M) n).map (Submodule.mkQ N).toAddMonoidHom

private def subDecomposeHom (N : Submodule R M) (hN : IsSemiGradedSubmodule (R := R) N) :
    N →+ ⨁ n : ℤ, subComp (R := R) N n where
  toFun x :=
    { toFun := fun n ↦
        ⟨⟨decomposeM (R := R) (x : M) n, hN n x.2⟩, decomposeM_mem (R := R) (x : M) n⟩
      support' :=
        (DirectSum.decompose (SemiGradedModule.comp (R := R) (M := M)) (x : M)).support'.map
          fun l ↦ ⟨l.1, fun n ↦ by
            cases l.2 n with
            | inl h => exact Or.inl h
            | inr h =>
              refine Or.inr (Subtype.ext (Subtype.ext ?_))
              change decomposeM (R := R) (x : M) n = 0
              rw [decomposeM_def]
              exact congrArg Subtype.val h⟩ }
  map_zero' := by ext n; exact decomposeM_zero (R := R) (M := M) n
  map_add' x y := by ext n; exact decomposeM_add (R := R) (x : M) (y : M) n

@[instance_reducible]
private def subDecomp (N : Submodule R M) (hN : IsSemiGradedSubmodule (R := R) N) :
    DirectSum.Decomposition (subComp (R := R) N) :=
  DirectSum.Decomposition.ofAddHom (subComp (R := R) N) (subDecomposeHom (R := R) N hN)
    (by
      ext x
      let inc : ∀ k : ℤ, subComp (R := R) N k →+ SemiGradedModule.comp (R := R) (M := M) k :=
        fun _ ↦ { toFun := fun a ↦ ⟨(a.1 : M), a.2⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      have hmap : N.toAddSubgroup.subtype.comp (DirectSum.coeAddMonoidHom (subComp (R := R) N)) =
          (DirectSum.coeAddMonoidHom (SemiGradedModule.comp (R := R) (M := M))).comp
            (DirectSum.map inc) := by
        apply DirectSum.addHom_ext; intro n a; simp [inc]
      have h1 := DFunLike.congr_fun hmap (subDecomposeHom (R := R) N hN x)
      have h2 : DirectSum.map inc (subDecomposeHom (R := R) N hN x) =
          DirectSum.decompose (SemiGradedModule.comp (R := R) (M := M)) (x : M) := by
        ext n; rfl
      simp only [AddMonoidHom.comp_apply] at h1
      rw [h2] at h1
      exact h1.trans
        ((DirectSum.decompose (SemiGradedModule.comp (R := R) (M := M))).left_inv (x : M)))
    (by
      apply DirectSum.addHom_ext; intro n a
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, DirectSum.coeAddMonoidHom_of]
      ext k
      have ha : ((a : N) : M) ∈ SemiGradedModule.comp (R := R) (M := M) n := a.2
      change decomposeM (R := R) ((a : N) : M) k =
        (((DirectSum.of (fun m : ℤ ↦ subComp (R := R) N m) n a) k : N) : M)
      by_cases hnk : n = k
      · subst hnk; rw [decomposeM_of_mem_same ha, DirectSum.of_eq_same]
      · rw [decomposeM_of_mem_ne ha hnk, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hnk)]; rfl)

/-- A semi-graded submodule inherits a canonical `SemiGradedModule` structure with degree-`n`
component `comp n ∩ N`. -/
@[instance_reducible]
def submoduleSemiGradedModule (N : Submodule R M) (hN : IsSemiGradedSubmodule (R := R) N) :
    SemiGradedModule R N where
  comp := subComp (R := R) N
  decomp := subDecomp (R := R) N hN
  smul_mem_le' hr hx _ hk := Subtype.ext (smul_mem_le hr hx hk)

@[simp] theorem submoduleSemiGradedModule_comp (N : Submodule R M)
    (hN : IsSemiGradedSubmodule (R := R) N) (n : ℤ) :
    (submoduleSemiGradedModule (R := R) N hN).comp n =
      (SemiGradedModule.comp (R := R) (M := M) n).addSubgroupOf N.toAddSubgroup := by rfl

private def toQuotComp (N : Submodule R M) (n : ℤ) :
    SemiGradedModule.comp (R := R) (M := M) n →+ quotComp (R := R) N n where
  toFun a := ⟨Submodule.mkQ N a.1, ⟨a.1, a.2, rfl⟩⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private def mkQuotDecomposePre (N : Submodule R M) : M →+ ⨁ n : ℤ, quotComp (R := R) N n :=
  (DirectSum.map (toQuotComp (R := R) N)).comp
    (DirectSum.decomposeAddEquiv (SemiGradedModule.comp (R := R) (M := M))).toAddMonoidHom

private lemma mkQuotDecomposePre_coe (N : Submodule R M) (x : M) :
    DirectSum.coeAddMonoidHom (quotComp (R := R) N) (mkQuotDecomposePre (R := R) N x) =
      Submodule.mkQ N x := by
  have hcomp : (DirectSum.coeAddMonoidHom (quotComp (R := R) N)).comp
      (DirectSum.map (toQuotComp (R := R) N)) =
      (Submodule.mkQ N).toAddMonoidHom.comp
        (DirectSum.coeAddMonoidHom (SemiGradedModule.comp (R := R) (M := M))) := by
    apply DirectSum.addHom_ext; intro n a; simp [toQuotComp]
  have hx := DFunLike.congr_fun hcomp
    (DirectSum.decomposeAddEquiv (SemiGradedModule.comp (R := R) (M := M)) x)
  simpa [mkQuotDecomposePre] using hx.trans (congrArg (Submodule.mkQ N)
    ((DirectSum.decompose (SemiGradedModule.comp (R := R) (M := M))).left_inv x))

private def quotDecomposeHom (N : Submodule R M) (hN : IsSemiGradedSubmodule (R := R) N) :
    (M ⧸ N) →+ ⨁ n : ℤ, quotComp (R := R) N n :=
  QuotientAddGroup.lift N.toAddSubgroup (mkQuotDecomposePre (R := R) N) fun x hx ↦ by
    ext n; exact (Submodule.Quotient.mk_eq_zero N).mpr (hN n hx)

@[instance_reducible]
private def quotDecomp (N : Submodule R M) (hN : IsSemiGradedSubmodule (R := R) N) :
    DirectSum.Decomposition (quotComp (R := R) N) :=
  DirectSum.Decomposition.ofAddHom (quotComp (R := R) N) (quotDecomposeHom (R := R) N hN)
    (by
      ext q
      induction q using Submodule.Quotient.induction_on with
      | _ x => exact mkQuotDecomposePre_coe (R := R) N x)
    (by
      apply DirectSum.addHom_ext; intro n a
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, DirectSum.coeAddMonoidHom_of]
      rcases a with ⟨q, x, hx, rfl⟩
      ext k
      change Submodule.mkQ N (decomposeM (R := R) x k) =
        ((DirectSum.of (fun m : ℤ ↦ quotComp (R := R) N m) n
          ⟨Submodule.mkQ N x, ⟨x, hx, rfl⟩⟩) k : M ⧸ N)
      by_cases hnk : n = k
      · subst hnk; rw [decomposeM_of_mem_same hx, DirectSum.of_eq_same]
      · rw [decomposeM_of_mem_ne hx hnk, map_zero,
          DirectSum.of_eq_of_ne _ _ _ (Ne.symm hnk)]; rfl)

/-- The quotient `M ⧸ N` by a semi-graded submodule inherits a canonical `SemiGradedModule`
structure whose degree-`n` component is the image of `comp n` under `Submodule.mkQ N`. -/
@[instance_reducible]
def quotientSemiGradedModule (N : Submodule R M) (hN : IsSemiGradedSubmodule (R := R) N) :
    SemiGradedModule R (M ⧸ N) where
  comp := quotComp (R := R) N
  decomp := quotDecomp (R := R) N hN
  smul_mem_le' {m n r q} hr hq k hk := by
    rcases hq with ⟨x, hx, rfl⟩
    change Submodule.mkQ N (decomposeM (R := R) (r • x) k) = 0
    rw [smul_mem_le hr hx hk, map_zero]

@[simp] theorem quotientSemiGradedModule_comp (N : Submodule R M)
    (hN : IsSemiGradedSubmodule (R := R) N) (n : ℤ) :
    (quotientSemiGradedModule (R := R) N hN).comp n =
      (SemiGradedModule.comp (R := R) (M := M) n).map (Submodule.mkQ N).toAddMonoidHom := by rfl

/-- A submodule is semi-graded if and only if it is the internal direct sum of `comp n ∩ N`. -/
theorem isInternal_submodule_iff_isSemiGradedSubmodule (N : Submodule R M) :
    DirectSum.IsInternal
      (fun n : ℤ ↦ (SemiGradedModule.comp (R := R) (M := M) n).addSubgroupOf N.toAddSubgroup) ↔
      IsSemiGradedSubmodule (R := R) N := by
  constructor
  · intro hInt n x hx
    obtain ⟨f, hf⟩ := hInt.2 ⟨x, hx⟩
    let inc : ∀ k : ℤ, subComp (R := R) N k →+ SemiGradedModule.comp (R := R) (M := M) k :=
      fun _ ↦ { toFun := fun a ↦ ⟨(a.1 : M), a.2⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hmap : (DirectSum.coeAddMonoidHom (SemiGradedModule.comp (R := R) (M := M))).comp
        (DirectSum.map inc) =
        N.toAddSubgroup.subtype.comp (DirectSum.coeAddMonoidHom (subComp (R := R) N)) := by
      apply DirectSum.addHom_ext; intro k a; simp [inc]
    have hcoe : DirectSum.coeAddMonoidHom (SemiGradedModule.comp (R := R) (M := M))
        (DirectSum.map inc f) = x := (DFunLike.congr_fun hmap f).trans (congrArg Subtype.val hf)
    have hdec : DirectSum.decompose (SemiGradedModule.comp (R := R) (M := M)) x =
        DirectSum.map inc f := by
      rw [← hcoe]; exact (DirectSum.decompose (SemiGradedModule.comp (R := R) (M := M))).right_inv _
    rw [hdec]; exact (f n).1.2
  · intro hN
    let _ := subDecomp (R := R) N hN
    exact DirectSum.Decomposition.isInternal (subComp (R := R) N)

/-- A submodule is semi-graded if and only if `M ⧸ N` is the internal direct sum of the images
of the homogeneous components of `M`. -/
theorem isInternal_quotient_iff_isSemiGradedSubmodule (N : Submodule R M) :
    DirectSum.IsInternal
      (fun n : ℤ ↦
        (SemiGradedModule.comp (R := R) (M := M) n).map (Submodule.mkQ N).toAddMonoidHom) ↔
      IsSemiGradedSubmodule (R := R) N := by
  constructor
  · intro hInt n x hx
    have hzero : DirectSum.coeAddMonoidHom (quotComp (R := R) N)
        (mkQuotDecomposePre (R := R) N x) = 0 := by
      rw [mkQuotDecomposePre_coe]; exact (Submodule.Quotient.mk_eq_zero N).mpr hx
    have hpre0 : mkQuotDecomposePre (R := R) N x = 0 := hInt.1 (hzero.trans (map_zero _).symm)
    have hn : Submodule.mkQ N (decomposeM (R := R) x n) = 0 := by
      have := congrArg (fun f : ⨁ k : ℤ, quotComp (R := R) N k ↦ (f n : M ⧸ N)) hpre0
      simpa [mkQuotDecomposePre, toQuotComp, decomposeM_def] using this
    exact (Submodule.Quotient.mk_eq_zero N).mp hn
  · intro hN
    let _ := quotDecomp (R := R) N hN
    exact DirectSum.Decomposition.isInternal (quotComp (R := R) N)

/-- If `M ⧸ N` admits a `SemiGradedModule` structure whose components are the quotient images of
the components of `M`, then `N` is a semi-graded submodule. -/
theorem isSemiGradedSubmodule_of_quotientSemiGradedModule (N : Submodule R M)
    (inst : SemiGradedModule R (M ⧸ N))
    (hcomp : ∀ n : ℤ, inst.comp n =
      (SemiGradedModule.comp (R := R) (M := M) n).map (Submodule.mkQ N).toAddMonoidHom) :
    IsSemiGradedSubmodule (R := R) N := by
  have heq : inst.comp = fun n : ℤ ↦
      (SemiGradedModule.comp (R := R) (M := M) n).map (Submodule.mkQ N).toAddMonoidHom :=
    funext hcomp
  let _ := inst.decomp
  have hInt : DirectSum.IsInternal inst.comp := DirectSum.Decomposition.isInternal inst.comp
  rw [heq] at hInt
  exact (isInternal_quotient_iff_isSemiGradedSubmodule (R := R) N).mp hInt

/-- Three-way characterization of semi-graded submodules: internal direct sum on `N`,
componentwise closure of `N`, and internal direct sum on `M ⧸ N`. -/
theorem isSemiGradedSubmodule_tfae (N : Submodule R M) :
    List.TFAE
      [ DirectSum.IsInternal
          (fun n : ℤ ↦
            (SemiGradedModule.comp (R := R) (M := M) n).addSubgroupOf N.toAddSubgroup),
        IsSemiGradedSubmodule (R := R) N,
        DirectSum.IsInternal
          (fun n : ℤ ↦ (SemiGradedModule.comp (R := R) (M := M) n).map
            (Submodule.mkQ N).toAddMonoidHom) ] := by
  tfae_have 1 ↔ 2 := isInternal_submodule_iff_isSemiGradedSubmodule (R := R) N
  tfae_have 3 ↔ 2 := isInternal_quotient_iff_isSemiGradedSubmodule (R := R) N
  tfae_finish

/-- The top submodule `⊤` is semi-graded. -/
theorem isSemiGradedSubmodule_top : IsSemiGradedSubmodule (R := R) (⊤ : Submodule R M) :=
  fun _ _ _ ↦ trivial

/-- The zero submodule `⊥` is semi-graded. -/
theorem isSemiGradedSubmodule_bot : IsSemiGradedSubmodule (R := R) (⊥ : Submodule R M) := by
  intro n x hx; rw [Submodule.mem_bot] at hx ⊢; subst hx; exact decomposeM_zero (R := R) n

/-- The intersection of two semi-graded submodules is semi-graded. -/
theorem isSemiGradedSubmodule_inf {N₁ N₂ : Submodule R M}
    (h₁ : IsSemiGradedSubmodule (R := R) N₁) (h₂ : IsSemiGradedSubmodule (R := R) N₂) :
    IsSemiGradedSubmodule (R := R) (N₁ ⊓ N₂) := fun n _ hx ↦ ⟨h₁ n hx.1, h₂ n hx.2⟩

/-- An arbitrary intersection of semi-graded submodules is semi-graded. -/
theorem isSemiGradedSubmodule_iInf {ι : Type w} {N : ι → Submodule R M}
    (hN : ∀ i, IsSemiGradedSubmodule (R := R) (N i)) :
    IsSemiGradedSubmodule (R := R) (⨅ i, N i) := by
  intro n x hx; rw [Submodule.mem_iInf] at hx ⊢; exact fun i ↦ hN i n (hx i)

/-- The infimum of any set of semi-graded submodules is semi-graded. -/
theorem isSemiGradedSubmodule_sInf {S : Set (Submodule R M)}
    (hS : ∀ N ∈ S, IsSemiGradedSubmodule (R := R) N) :
    IsSemiGradedSubmodule (R := R) (sInf S) := by
  intro n x hx; rw [Submodule.mem_sInf] at hx ⊢; exact fun N hN ↦ hS N hN n (hx N hN)

/-- The sum of two semi-graded submodules is semi-graded. -/
theorem isSemiGradedSubmodule_sup {N₁ N₂ : Submodule R M}
    (h₁ : IsSemiGradedSubmodule (R := R) N₁) (h₂ : IsSemiGradedSubmodule (R := R) N₂) :
    IsSemiGradedSubmodule (R := R) (N₁ ⊔ N₂) := by
  intro n z hz
  rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
  change decomposeM (R := R) (x + y) n ∈ N₁ ⊔ N₂
  rw [decomposeM_add]
  exact Submodule.add_mem_sup (h₁ n hx) (h₂ n hy)

/-- An arbitrary supremum of semi-graded submodules is semi-graded. -/
theorem isSemiGradedSubmodule_iSup {ι : Type w} {N : ι → Submodule R M}
    (hN : ∀ i, IsSemiGradedSubmodule (R := R) (N i)) :
    IsSemiGradedSubmodule (R := R) (⨆ i, N i) := by
  intro n z hz
  exact Submodule.iSup_induction (motive := fun x ↦ decomposeM (R := R) x n ∈ ⨆ i, N i) N hz
    (fun i x hx ↦ Submodule.mem_iSup_of_mem i (hN i n hx)) (by simp)
    (fun x y hx hy ↦ by rw [decomposeM_add]; exact Submodule.add_mem _ hx hy)

/-- A degree-preserving additive homomorphism commutes with homogeneous decomposition. -/
theorem decomposeM_map_of_homog {M' : Type w} [AddCommGroup M'] [Module R M']
    [SemiGradedModule R M'] (f : M →+ M')
    (hf : ∀ (n : ℤ) {x : M}, x ∈ SemiGradedModule.comp (R := R) (M := M) n →
      f x ∈ SemiGradedModule.comp (R := R) (M := M') n)
    (x : M) (k : ℤ) : decomposeM (R := R) (f x) k = f (decomposeM (R := R) x k) := by
  induction x using
      DirectSum.Decomposition.inductionOn (ℳ := SemiGradedModule.comp (R := R) (M := M)) with
  | zero => simp
  | homogeneous a =>
    rename_i m
    by_cases hmk : m = k
    · subst hmk; rw [decomposeM_of_mem_same a.2, decomposeM_of_mem_same (hf m a.2)]
    · rw [decomposeM_of_mem_ne a.2 hmk, decomposeM_of_mem_ne (hf m a.2) hmk, map_zero]
  | add x y hx hy => simp [map_add, hx, hy]

/-- The preimage of a semi-graded submodule under a homogeneous linear map is semi-graded. -/
theorem isSemiGradedSubmodule_comap_homog {M' : Type w} [AddCommGroup M'] [Module R M']
    [SemiGradedModule R M'] (f : M →ₗ[R] M')
    (hf : ∀ (n : ℤ) {x : M}, x ∈ SemiGradedModule.comp (R := R) (M := M) n →
      f x ∈ SemiGradedModule.comp (R := R) (M := M') n)
    {N' : Submodule R M'} (hN' : IsSemiGradedSubmodule (R := R) N') :
    IsSemiGradedSubmodule (R := R) (N'.comap f) := by
  intro n x hx
  have h := decomposeM_map_of_homog f.toAddMonoidHom hf x n
  change f.toAddMonoidHom (decomposeM (R := R) x n) ∈ N'
  rw [← h]; exact hN' n hx

/-- The image of a semi-graded submodule under a homogeneous linear map is semi-graded. -/
theorem isSemiGradedSubmodule_map_homog {M' : Type w} [AddCommGroup M'] [Module R M']
    [SemiGradedModule R M'] (f : M →ₗ[R] M')
    (hf : ∀ (n : ℤ) {x : M}, x ∈ SemiGradedModule.comp (R := R) (M := M) n →
      f x ∈ SemiGradedModule.comp (R := R) (M := M') n)
    {N : Submodule R M} (hN : IsSemiGradedSubmodule (R := R) N) :
    IsSemiGradedSubmodule (R := R) (N.map f) := by
  intro n y hy
  rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
  have h := decomposeM_map_of_homog f.toAddMonoidHom hf x n
  change decomposeM (R := R) (f.toAddMonoidHom x) n ∈ N.map f
  rw [h]; exact Submodule.mem_map_of_mem (hN n hx)

/-- The smallest semi-graded submodule containing a subset `X ⊆ M`. -/
def sgSpan (X : Set M) : Submodule R M :=
  sInf {N : Submodule R M | IsSemiGradedSubmodule (R := R) N ∧ X ⊆ N}

theorem sgSpan_def (X : Set M) :
    sgSpan (R := R) X =
      sInf {N : Submodule R M | IsSemiGradedSubmodule (R := R) N ∧ X ⊆ N} := by rfl

/-- The semi-graded span of any subset is a semi-graded submodule. -/
theorem isSemiGradedSubmodule_sgSpan (X : Set M) :
    IsSemiGradedSubmodule (R := R) (sgSpan (R := R) X) :=
  isSemiGradedSubmodule_sInf fun _ h ↦ h.1

/-- Any subset is contained in its semi-graded span. -/
theorem subset_sgSpan (X : Set M) : X ⊆ (sgSpan (R := R) X : Set M) := by
  intro x hx; rw [SetLike.mem_coe, sgSpan_def, Submodule.mem_sInf]; exact fun _ hN ↦ hN.2 hx

/-- Universal property of `sgSpan` among semi-graded submodules. -/
theorem sgSpan_le_iff {X : Set M} {N : Submodule R M} (hN : IsSemiGradedSubmodule (R := R) N) :
    sgSpan (R := R) X ≤ N ↔ X ⊆ N :=
  ⟨fun h ↦ (subset_sgSpan (R := R) X).trans h, fun h ↦ sInf_le ⟨hN, h⟩⟩

/-- `sgSpan` is monotone with respect to set inclusion. -/
theorem sgSpan_mono {X Y : Set M} (h : X ⊆ Y) : sgSpan (R := R) X ≤ sgSpan (R := R) Y :=
  (sgSpan_le_iff (isSemiGradedSubmodule_sgSpan Y)).mpr (h.trans (subset_sgSpan Y))

end ModuleSubAPI

/-- A semi-graded module is semi-graded finitely generated if it is the semi-graded span of a
finite subset. -/
def IsSGFinitelyGenerated (R : Type u) [Ring R] [SemiGradedRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [SemiGradedModule R M] : Prop :=
  ∃ s : Finset M, sgSpan (R := R) (s : Set M) = ⊤

theorem isSGFinitelyGenerated_def (R : Type u) [Ring R] [SemiGradedRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [SemiGradedModule R M] :
    IsSGFinitelyGenerated R M = (∃ s : Finset M, sgSpan (R := R) (s : Set M) = ⊤) := by rfl

@[simp] theorem isSGFinitelyGenerated_iff {R : Type u} [Ring R] [SemiGradedRing R]
    {M : Type v} [AddCommGroup M] [Module R M] [SemiGradedModule R M] :
    IsSGFinitelyGenerated R M ↔ ∃ s : Finset M, sgSpan (R := R) (s : Set M) = ⊤ := by rfl

/-! ### 3. Positive truncation ideals, left/bi-homogeneous elements, and LSG modules -/

/-- The `t`-th positive truncation ideal $R_{\ge t}$: the smallest semi-graded two-sided ideal
containing all homogeneous components of degree at least `t`. -/
def posTruncIdeal (R : Type u) [Ring R] [SemiGradedRing R] (t : ℕ) : TwoSidedIdeal R :=
  sInf {I : TwoSidedIdeal R |
    IsSemiGradedSubmodule (R := R) I.asIdeal ∧
      ∀ k : ℤ, (t : ℤ) ≤ k → (SemiGradedRing.comp (R := R) k : Set R) ⊆ I.asIdeal}

theorem posTruncIdeal_def (R : Type u) [Ring R] [SemiGradedRing R] (t : ℕ) :
    posTruncIdeal R t = sInf {I : TwoSidedIdeal R |
      IsSemiGradedSubmodule (R := R) I.asIdeal ∧
        ∀ k : ℤ, (t : ℤ) ≤ k → (SemiGradedRing.comp (R := R) k : Set R) ⊆ I.asIdeal} := by rfl

/-- The set $R'_n$ of left-homogeneous elements of degree `n`. -/
def leftHomogComp (R : Type u) [Ring R] [SemiGradedRing R] (n : ℤ) : Set R :=
  {r ∈ SemiGradedRing.comp (R := R) n |
    ∀ (m : ℤ) (h : R), h ∈ SemiGradedRing.comp (R := R) m →
      r * h ∈ SemiGradedRing.comp (R := R) (n + m)}

theorem leftHomogComp_def (R : Type u) [Ring R] [SemiGradedRing R] (n : ℤ) :
    leftHomogComp R n = {r ∈ SemiGradedRing.comp (R := R) n |
      ∀ (m : ℤ) (h : R), h ∈ SemiGradedRing.comp (R := R) m →
        r * h ∈ SemiGradedRing.comp (R := R) (n + m)} := by rfl

/-- The set $R''_n$ of bi-homogeneous elements of degree `n`. -/
def biHomogComp (R : Type u) [Ring R] [SemiGradedRing R] (n : ℤ) : Set R :=
  {r ∈ leftHomogComp R n |
    ∀ (m : ℤ) (h : R), h ∈ SemiGradedRing.comp (R := R) m →
      h * r ∈ SemiGradedRing.comp (R := R) (n + m)}

theorem biHomogComp_def (R : Type u) [Ring R] [SemiGradedRing R] (n : ℤ) :
    biHomogComp R n = {r ∈ leftHomogComp R n |
      ∀ (m : ℤ) (h : R), h ∈ SemiGradedRing.comp (R := R) m →
        h * r ∈ SemiGradedRing.comp (R := R) (n + m)} := by rfl

/-- The set $R' = \bigcup_{n \in \mathbb{Z}} R'_n$ of all left-homogeneous elements. -/
def leftHomog (R : Type u) [Ring R] [SemiGradedRing R] : Set R := ⋃ n : ℤ, leftHomogComp R n

theorem leftHomog_def (R : Type u) [Ring R] [SemiGradedRing R] :
    leftHomog R = ⋃ n : ℤ, leftHomogComp R n := by rfl

/-- The set $R'' = \bigcup_{n \in \mathbb{Z}} R''_n$ of all bi-homogeneous elements. -/
def biHomog (R : Type u) [Ring R] [SemiGradedRing R] : Set R := ⋃ n : ℤ, biHomogComp R n

theorem biHomog_def (R : Type u) [Ring R] [SemiGradedRing R] :
    biHomog R = ⋃ n : ℤ, biHomogComp R n := by rfl

section TruncationAndHomog
variable {R : Type u} [Ring R] [SemiGradedRing R]

/-- The positive truncation ideal `posTruncIdeal R t` is semi-graded as a left ideal. -/
theorem isSemiGradedSubmodule_posTruncIdeal (t : ℕ) :
    IsSemiGradedSubmodule (R := R) (posTruncIdeal R t).asIdeal := by
  intro n x hx
  rw [TwoSidedIdeal.mem_asIdeal, posTruncIdeal_def, TwoSidedIdeal.mem_sInf] at hx ⊢
  exact fun I hI ↦ TwoSidedIdeal.mem_asIdeal.mp (hI.1 n (TwoSidedIdeal.mem_asIdeal.mpr (hx I hI)))

/-- Every homogeneous component of degree `k ≥ t` is contained in `posTruncIdeal R t`. -/
theorem comp_subset_posTruncIdeal {t : ℕ} {k : ℤ} (hk : (t : ℤ) ≤ k) :
    (SemiGradedRing.comp (R := R) k : Set R) ⊆ (posTruncIdeal R t).asIdeal := by
  intro r hr
  rw [SetLike.mem_coe, TwoSidedIdeal.mem_asIdeal, posTruncIdeal_def, TwoSidedIdeal.mem_sInf]
  exact fun I hI ↦ TwoSidedIdeal.mem_asIdeal.mp (hI.2 k hk hr)

/-- Universal property of `posTruncIdeal R t` among semi-graded two-sided ideals. -/
theorem posTruncIdeal_le_iff {t : ℕ} {I : TwoSidedIdeal R}
    (hI : IsSemiGradedSubmodule (R := R) I.asIdeal) :
    posTruncIdeal R t ≤ I ↔
      ∀ k : ℤ, (t : ℤ) ≤ k → (SemiGradedRing.comp (R := R) k : Set R) ⊆ I.asIdeal :=
  ⟨fun h _ hk ↦ (comp_subset_posTruncIdeal (R := R) hk).trans fun _ hr ↦ h hr,
    fun h ↦ sInf_le ⟨hI, h⟩⟩

/-- The positive truncation ideals form an antitone descending chain in `t : ℕ`. -/
theorem antitone_posTruncIdeal : Antitone (posTruncIdeal R) := fun t₁ _ hle ↦
  (posTruncIdeal_le_iff (isSemiGradedSubmodule_posTruncIdeal (R := R) t₁)).mpr fun _ hk ↦
    comp_subset_posTruncIdeal (R := R) (le_trans (Int.ofNat_le.mpr hle) hk)

@[simp] theorem mem_leftHomogComp_iff {n : ℤ} {r : R} :
    r ∈ leftHomogComp R n ↔ r ∈ SemiGradedRing.comp (R := R) n ∧
      ∀ (m : ℤ) (h : R), h ∈ SemiGradedRing.comp (R := R) m →
        r * h ∈ SemiGradedRing.comp (R := R) (n + m) := by rfl

@[simp] theorem mem_biHomogComp_iff {n : ℤ} {r : R} :
    r ∈ biHomogComp R n ↔ r ∈ leftHomogComp R n ∧
      ∀ (m : ℤ) (h : R), h ∈ SemiGradedRing.comp (R := R) m →
        h * r ∈ SemiGradedRing.comp (R := R) (n + m) := by rfl

@[simp] theorem mem_leftHomog_iff {r : R} : r ∈ leftHomog R ↔ ∃ n : ℤ, r ∈ leftHomogComp R n :=
  Set.mem_iUnion

@[simp] theorem mem_biHomog_iff {r : R} : r ∈ biHomog R ↔ ∃ n : ℤ, r ∈ biHomogComp R n :=
  Set.mem_iUnion

/-- The identity `1` is bi-homogeneous of degree `0`. -/
theorem one_mem_biHomogComp : (1 : R) ∈ biHomogComp R 0 := by
  refine ⟨⟨one_mem, fun m h hh ↦ ?_⟩, fun m h hh ↦ ?_⟩ <;> simpa using hh

/-- Zero is bi-homogeneous of every degree `n`. -/
theorem zero_mem_biHomogComp (n : ℤ) : (0 : R) ∈ biHomogComp R n := by
  refine ⟨⟨zero_mem _, fun m h _ ↦ ?_⟩, fun m h _ ↦ ?_⟩ <;> simp

/-- Every bi-homogeneous element of degree `n` is left-homogeneous of degree `n`. -/
theorem biHomogComp_subset_leftHomogComp (n : ℤ) : biHomogComp R n ⊆ leftHomogComp R n :=
  fun _ h ↦ h.1

/-- Products of left-homogeneous elements are left-homogeneous of the summed degree. -/
theorem mul_mem_leftHomogComp {m n : ℤ} {r s : R}
    (hr : r ∈ leftHomogComp R m) (hs : s ∈ leftHomogComp R n) :
    r * s ∈ leftHomogComp R (m + n) := by
  refine ⟨hr.2 n s hs.1, fun k h hh ↦ ?_⟩
  rw [mul_assoc, add_assoc]
  exact hr.2 (n + k) (s * h) (hs.2 k h hh)

/-- Products of bi-homogeneous elements are bi-homogeneous of the summed degree. -/
theorem mul_mem_biHomogComp {m n : ℤ} {r s : R}
    (hr : r ∈ biHomogComp R m) (hs : s ∈ biHomogComp R n) :
    r * s ∈ biHomogComp R (m + n) := by
  refine ⟨mul_mem_leftHomogComp hr.1 hs.1, fun k h hh ↦ ?_⟩
  rw [← mul_assoc]
  have h2 := hs.2 (m + k) (h * r) (hr.2 k h hh)
  rwa [show n + (m + k) = m + n + k by omega] at h2

/-- Natural powers of a left-homogeneous element of degree `n` have degree `t * n`. -/
theorem pow_mem_leftHomogComp {n : ℤ} {r : R} (hr : r ∈ leftHomogComp R n) :
    ∀ t : ℕ, r ^ t ∈ leftHomogComp R (t * n)
  | 0 => by simpa using biHomogComp_subset_leftHomogComp (R := R) 0 one_mem_biHomogComp
  | t + 1 => by
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact mul_mem_leftHomogComp (pow_mem_leftHomogComp hr t) hr

/-- Natural powers of a bi-homogeneous element of degree `n` have degree `t * n`. -/
theorem pow_mem_biHomogComp {n : ℤ} {r : R} (hr : r ∈ biHomogComp R n) :
    ∀ t : ℕ, r ^ t ∈ biHomogComp R (t * n)
  | 0 => by simpa using one_mem_biHomogComp (R := R)
  | t + 1 => by
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact mul_mem_biHomogComp (pow_mem_biHomogComp hr t) hr

/-- If `r` is left-homogeneous of degree `d ≥ 1`, then `r ^ t` lies in `posTruncIdeal R t`. -/
theorem pow_mem_posTruncIdeal {d : ℤ} {r : R} (hr : r ∈ leftHomogComp R d) (hd : 1 ≤ d) (t : ℕ) :
    r ^ t ∈ (posTruncIdeal R t).asIdeal := by
  have hle : (t : ℤ) ≤ (t : ℤ) * d := by
    calc (t : ℤ) = (t : ℤ) * 1 := (mul_one _).symm
    _ ≤ (t : ℤ) * d := mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg t)
  exact comp_subset_posTruncIdeal (R := R) hle (pow_mem_leftHomogComp hr t).1

/-- A central left-homogeneous element of degree `n` is bi-homogeneous of degree `n`. -/
theorem mem_biHomogComp_of_center {n : ℤ} {r : R}
    (hr : r ∈ SemiGradedRing.comp (R := R) n) (hrc : r ∈ Subring.center R)
    (hleft : ∀ (m : ℤ) (h : R), h ∈ SemiGradedRing.comp (R := R) m →
      r * h ∈ SemiGradedRing.comp (R := R) (n + m)) : r ∈ biHomogComp R n := by
  refine ⟨⟨hr, hleft⟩, fun m h hh ↦ ?_⟩
  rw [Subring.mem_center_iff.mp hrc h]; exact hleft m h hh

end TruncationAndHomog

section GradedHomogEq
variable {R : Type u} [Ring R]

/-- In a $\mathbb{Z}$-graded ring, every homogeneous element of degree `n` is left-homogeneous. -/
theorem leftHomogComp_ofGradedRing (𝒜 : ℤ → AddSubgroup R) [GradedRing 𝒜] (n : ℤ) :
    @leftHomogComp R _ (ofGradedRing 𝒜) n = (𝒜 n : Set R) := by
  ext r
  exact ⟨fun h ↦ h.1, fun hr ↦ ⟨hr, fun _ _ hh ↦ SetLike.GradedMul.mul_mem (A := 𝒜) hr hh⟩⟩

/-- In a $\mathbb{Z}$-graded ring, every homogeneous element of degree `n` is bi-homogeneous. -/
theorem biHomogComp_ofGradedRing (𝒜 : ℤ → AddSubgroup R) [GradedRing 𝒜] (n : ℤ) :
    @biHomogComp R _ (ofGradedRing 𝒜) n = (𝒜 n : Set R) := by
  ext r
  refine ⟨fun h ↦ h.1.1, fun hr ↦ ⟨⟨hr, fun _ _ hh ↦ SetLike.GradedMul.mul_mem (A := 𝒜) hr hh⟩,
    fun m h hh ↦ ?_⟩⟩
  rw [add_comm]; exact SetLike.GradedMul.mul_mem (A := 𝒜) hh hr

end GradedHomogEq

/-- A semi-graded module `M` is localizable semi-graded (LSG) if scalar multiplication by any
left-homogeneous element of degree `n` maps `comp m` into `comp (n + m)`. -/
class IsLocalizableSemiGraded (R : Type u) [Ring R] [SemiGradedRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [SemiGradedModule R M] : Prop where
  /-- Left-homogeneous elements shift module components without lower-degree error. -/
  smul_mem_comp' : ∀ {n m : ℤ} {r : R} {x : M},
    r ∈ leftHomogComp R n → x ∈ SemiGradedModule.comp (R := R) (M := M) m →
      r • x ∈ SemiGradedModule.comp (R := R) (M := M) (n + m)

/-- Every semi-graded ring is a localizable semi-graded module over itself. -/
instance instIsLocalizableSemiGradedSelf (R : Type u) [Ring R] [SemiGradedRing R] :
    IsLocalizableSemiGraded R R where
  smul_mem_comp' hr hx := hr.2 _ _ hx

section LSG
variable {R : Type u} [Ring R] [SemiGradedRing R]

/-- Scalar multiplication by a left-homogeneous element on an LSG module shifts degrees cleanly. -/
theorem IsLocalizableSemiGraded.smul_mem_comp {M : Type v} [AddCommGroup M] [Module R M]
    [SemiGradedModule R M] [IsLocalizableSemiGraded R M] {n m : ℤ} {r : R} {x : M}
    (hr : r ∈ leftHomogComp R n) (hx : x ∈ SemiGradedModule.comp (R := R) (M := M) m) :
    r • x ∈ SemiGradedModule.comp (R := R) (M := M) (n + m) :=
  IsLocalizableSemiGraded.smul_mem_comp' hr hx

/-- Every semi-graded submodule of an LSG module is LSG. -/
theorem isLocalizableSemiGraded_submodule {M : Type v} [AddCommGroup M] [Module R M]
    [SemiGradedModule R M] [IsLocalizableSemiGraded R M]
    (N : Submodule R M) (hN : IsSemiGradedSubmodule (R := R) N) :
    @IsLocalizableSemiGraded R _ _ N _ _ (submoduleSemiGradedModule (R := R) N hN) := by
  let _ := submoduleSemiGradedModule (R := R) N hN
  exact ⟨fun hr hx ↦ IsLocalizableSemiGraded.smul_mem_comp (R := R) (M := M) hr hx⟩

/-- Every quotient of an LSG module by a semi-graded submodule is LSG. -/
theorem isLocalizableSemiGraded_quotient {M : Type v} [AddCommGroup M] [Module R M]
    [SemiGradedModule R M] [IsLocalizableSemiGraded R M]
    (N : Submodule R M) (hN : IsSemiGradedSubmodule (R := R) N) :
    @IsLocalizableSemiGraded R _ _ (M ⧸ N) _ _ (quotientSemiGradedModule (R := R) N hN) := by
  let _ := quotientSemiGradedModule (R := R) N hN
  refine ⟨fun {n m r q} hr hq ↦ ?_⟩
  rcases hq with ⟨x, hx, rfl⟩
  exact ⟨r • x, IsLocalizableSemiGraded.smul_mem_comp (R := R) (M := M) hr hx, rfl⟩

section FamilyLSG
variable {ι : Type w} (M : ι → Type v) [∀ i, AddCommGroup (M i)]
  [∀ i, Module R (M i)] [∀ i, SemiGradedModule R (M i)]

private def piComp (n : ℤ) : AddSubgroup (∀ i, M i) :=
  AddSubgroup.pi Set.univ fun i ↦ SemiGradedModule.comp (R := R) (M := M i) n

private noncomputable def piDecomposeHom [Fintype ι] :
    (∀ i, M i) →+ ⨁ n : ℤ, piComp (R := R) M n where
  toFun f := by
    classical
    refine
      { toFun := fun k ↦
          ⟨fun i ↦ decomposeM (R := R) (f i) k, fun i _ ↦ decomposeM_mem (R := R) (f i) k⟩
        support' := Trunc.mk ⟨(Finset.univ.biUnion fun i : ι ↦
          (DirectSum.decompose (SemiGradedModule.comp (R := R) (M := M i)) (f i)).support).val,
          fun k ↦ by
            by_cases hk : k ∈ Finset.univ.biUnion fun i : ι ↦
              (DirectSum.decompose (SemiGradedModule.comp (R := R) (M := M i)) (f i)).support
            · exact Or.inl hk
            · refine Or.inr (Subtype.ext (funext fun i ↦ ?_))
              have hni : k ∉ (DirectSum.decompose
                  (SemiGradedModule.comp (R := R) (M := M i)) (f i)).support :=
                fun h ↦ hk (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
              rw [DFinsupp.notMem_support_iff] at hni
              exact congrArg Subtype.val hni⟩ }
  map_zero' := by ext k i; exact decomposeM_zero (R := R) (M := M i) k
  map_add' f g := by ext k i; exact decomposeM_add (R := R) (f i) (g i) k

/-- A finite product of semi-graded modules carries a canonical componentwise `SemiGradedModule`
structure. -/
@[instance_reducible]
noncomputable def piSemiGradedModule [Fintype ι] : SemiGradedModule R (∀ i, M i) where
  comp := piComp (R := R) M
  decomp := DirectSum.Decomposition.ofAddHom (piComp (R := R) M) (piDecomposeHom (R := R) M)
    (by
      ext f j
      classical
      set d := piDecomposeHom (R := R) M f
      have hcoe : (DirectSum.coeAddMonoidHom (piComp (R := R) M) d) j =
          ∑ k ∈ d.support, decomposeM (R := R) (f j) k := by
        conv_lhs => rw [← DirectSum.sum_support_of d]
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [DirectSum.coeAddMonoidHom_of]; rfl
      have hsub : (DirectSum.decompose (SemiGradedModule.comp (R := R) (M := M j)) (f j)).support
          ⊆ d.support := fun k hk ↦ by
        rw [DFinsupp.mem_support_iff] at hk ⊢
        intro h0; apply hk; apply Subtype.ext
        exact congrFun (congrArg Subtype.val h0) j
      rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, hcoe,
        ← Finset.sum_subset hsub fun k _ hkn ↦ by
          rw [DFinsupp.notMem_support_iff] at hkn; exact congrArg Subtype.val hkn]
      exact sum_support_decomposeM (R := R) (f j))
    (by
      apply DirectSum.addHom_ext; intro n a
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, DirectSum.coeAddMonoidHom_of]
      ext k j
      change decomposeM (R := R) (a.1 j) k =
        (((DirectSum.of (fun m : ℤ ↦ piComp (R := R) M m) n a) k : ∀ i, M i) j)
      by_cases hnk : n = k
      · subst hnk; rw [decomposeM_of_mem_same (a.2 j trivial), DirectSum.of_eq_same]
      · rw [decomposeM_of_mem_ne (a.2 j trivial) hnk,
          DirectSum.of_eq_of_ne _ _ _ (Ne.symm hnk)]; rfl)
  smul_mem_le' {m n r f} hr hf k hk := by ext j; exact smul_mem_le hr (hf j trivial) hk

@[simp] theorem piSemiGradedModule_comp [Fintype ι] (n : ℤ) :
    (piSemiGradedModule (R := R) M).comp n =
      AddSubgroup.pi Set.univ fun i ↦ SemiGradedModule.comp (R := R) (M := M i) n := by rfl

/-- A finite product of LSG modules is LSG. -/
theorem isLocalizableSemiGraded_pi [Fintype ι] [∀ i, IsLocalizableSemiGraded R (M i)] :
    @IsLocalizableSemiGraded R _ _ (∀ i, M i) _ _ (piSemiGradedModule (R := R) M) := by
  let _ := piSemiGradedModule (R := R) M
  exact ⟨fun hr hf i _ ↦
    IsLocalizableSemiGraded.smul_mem_comp (R := R) (M := M i) hr (hf i trivial)⟩

private def directSumComp (n : ℤ) : AddSubgroup (⨁ i, M i) where
  carrier := {x | ∀ i, x i ∈ SemiGradedModule.comp (R := R) (M := M i) n}
  add_mem' hx hy i := add_mem (hx i) (hy i)
  zero_mem' _ := zero_mem _
  neg_mem' hx i := neg_mem (hx i)

private noncomputable def directSumDecomposeHom :
    (⨁ i, M i) →+ ⨁ n : ℤ, directSumComp (R := R) M n where
  toFun x := by
    classical
    refine
      { toFun := fun k ↦
          ⟨x.mapRange (fun i a ↦ decomposeM (R := R) a k) (fun _ ↦ decomposeM_zero (R := R) k),
            fun i ↦ by rw [DFinsupp.mapRange_apply]; exact decomposeM_mem (R := R) (x i) k⟩
        support' := Trunc.mk ⟨(x.support.biUnion fun i ↦
          (DirectSum.decompose (SemiGradedModule.comp (R := R) (M := M i)) (x i)).support).val,
          fun k ↦ by
            by_cases hk : k ∈ x.support.biUnion fun i ↦
              (DirectSum.decompose (SemiGradedModule.comp (R := R) (M := M i)) (x i)).support
            · exact Or.inl hk
            · refine Or.inr (Subtype.ext (DFinsupp.ext fun i ↦ ?_))
              rw [DFinsupp.mapRange_apply]
              change decomposeM (R := R) (x i) k = 0
              by_cases hxi : x i = 0
              · rw [hxi, decomposeM_zero]
              · have hni : k ∉ (DirectSum.decompose
                    (SemiGradedModule.comp (R := R) (M := M i)) (x i)).support :=
                  fun h ↦ hk (Finset.mem_biUnion.mpr ⟨i, DFinsupp.mem_support_iff.mpr hxi, h⟩)
                rw [DFinsupp.notMem_support_iff] at hni
                exact congrArg Subtype.val hni⟩ }
  map_zero' := by ext k i; simp
  map_add' x y := by ext k i; simp

/-- An arbitrary direct sum of semi-graded modules carries a canonical componentwise
`SemiGradedModule` structure. -/
@[instance_reducible]
noncomputable def directSumSemiGradedModule : SemiGradedModule R (⨁ i, M i) where
  comp := directSumComp (R := R) M
  decomp := DirectSum.Decomposition.ofAddHom (directSumComp (R := R) M)
    (directSumDecomposeHom (R := R) M)
    (by
      ext x j
      classical
      set d := directSumDecomposeHom (R := R) M x
      have hsum : ∀ (s : Finset ℤ) (g : ℤ → ⨁ i, M i), (∑ k ∈ s, g k) j = ∑ k ∈ s, g k j := by
        intro s g; induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
      have hcoe : (DirectSum.coeAddMonoidHom (directSumComp (R := R) M) d) j =
          ∑ k ∈ d.support, decomposeM (R := R) (x j) k := by
        conv_lhs => rw [← DirectSum.sum_support_of d]
        rw [map_sum, hsum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [DirectSum.coeAddMonoidHom_of]; rfl
      have hsub : (DirectSum.decompose (SemiGradedModule.comp (R := R) (M := M j)) (x j)).support
          ⊆ d.support := fun k hk ↦ by
        rw [DFinsupp.mem_support_iff] at hk ⊢
        intro h0; apply hk; apply Subtype.ext
        have h0j : decomposeM (R := R) (x j) k = 0 := by
          simpa [d, directSumDecomposeHom, DFinsupp.mapRange_apply] using
            congrArg (fun z : ⨁ i, M i ↦ z j) (congrArg Subtype.val h0)
        exact h0j
      rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, hcoe,
        ← Finset.sum_subset hsub fun k _ hkn ↦ by
          rw [DFinsupp.notMem_support_iff] at hkn; exact congrArg Subtype.val hkn]
      exact sum_support_decomposeM (R := R) (x j))
    (by
      apply DirectSum.addHom_ext; intro n a
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, DirectSum.coeAddMonoidHom_of]
      ext k j
      change decomposeM (R := R) (a.1 j) k =
        (((DirectSum.of (fun m : ℤ ↦ directSumComp (R := R) M m) n a) k : ⨁ i, M i) j)
      by_cases hnk : n = k
      · subst hnk; rw [decomposeM_of_mem_same (a.2 j), DirectSum.of_eq_same]
      · rw [decomposeM_of_mem_ne (a.2 j) hnk,
          DirectSum.of_eq_of_ne _ _ _ (Ne.symm hnk)]; rfl)
  smul_mem_le' {m n r x} hr hx k hk := by
    ext j; change decomposeM (R := R) ((r • x) j) k = 0; exact smul_mem_le hr (hx j) hk

@[simp] theorem mem_directSumSemiGradedModule_comp {n : ℤ} {x : ⨁ i, M i} :
    x ∈ (directSumSemiGradedModule (R := R) M).comp n ↔
      ∀ i, x i ∈ SemiGradedModule.comp (R := R) (M := M i) n := by rfl

/-- An arbitrary direct sum of LSG modules is LSG. -/
theorem isLocalizableSemiGraded_directSum [∀ i, IsLocalizableSemiGraded R (M i)] :
    @IsLocalizableSemiGraded R _ _ (⨁ i, M i) _ _ (directSumSemiGradedModule (R := R) M) := by
  let _ := directSumSemiGradedModule (R := R) M
  exact ⟨fun hr hx i ↦ IsLocalizableSemiGraded.smul_mem_comp (R := R) (M := M i) hr (hx i)⟩

end FamilyLSG
end LSG

/-! ### 4. Homogeneous morphisms -/

section Morphisms

/-- A ring homomorphism between semi-graded rings that preserves each homogeneous component. -/
structure HomogeneousRingHom (R : Type u) (S : Type v) [Ring R] [Ring S]
    [SemiGradedRing R] [SemiGradedRing S] extends R →+* S where
  /-- Every homogeneous component of `R` is mapped into the same-degree component of `S`. -/
  map_comp' : ∀ (n : ℤ) {r : R},
    r ∈ SemiGradedRing.comp (R := R) n → toFun r ∈ SemiGradedRing.comp (R := S) n

namespace HomogeneousRingHom

/-- The identity homogeneous ring homomorphism. -/
def id (R : Type u) [Ring R] [SemiGradedRing R] : HomogeneousRingHom R R where
  __ := RingHom.id R
  map_comp' _ _ hr := hr

variable {R : Type u} {S : Type v} {T : Type w}
variable [Ring R] [Ring S] [Ring T] [SemiGradedRing R] [SemiGradedRing S] [SemiGradedRing T]

instance instFunLike : FunLike (HomogeneousRingHom R S) R S where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

instance instRingHomClass : RingHomClass (HomogeneousRingHom R S) R S where
  map_mul f := f.map_mul'
  map_one f := f.map_one'
  map_add f := f.map_add'
  map_zero f := f.map_zero'

@[ext] theorem ext {f g : HomogeneousRingHom R S} (h : ∀ r, f r = g r) : f = g := DFunLike.ext f g h

/-- A homogeneous ring homomorphism preserves homogeneous components. -/
theorem map_comp (f : HomogeneousRingHom R S) (n : ℤ) {r : R}
    (hr : r ∈ SemiGradedRing.comp (R := R) n) : f r ∈ SemiGradedRing.comp (R := S) n :=
  f.map_comp' n hr

/-- A homogeneous ring homomorphism commutes with homogeneous decomposition. -/
theorem decomposeR_map (f : HomogeneousRingHom R S) (r : R) (k : ℤ) :
    decomposeR (f r) k = f (decomposeR r k) := by
  induction r using
      DirectSum.Decomposition.inductionOn (ℳ := SemiGradedRing.comp (R := R)) with
  | zero => simp
  | homogeneous a =>
    rename_i m
    by_cases hmk : m = k
    · subst hmk; rw [decomposeR_of_mem_same a.2, decomposeR_of_mem_same (f.map_comp m a.2)]
    · rw [decomposeR_of_mem_ne a.2 hmk, decomposeR_of_mem_ne (f.map_comp m a.2) hmk, map_zero]
  | add x y hx hy => simp [map_add, hx, hy]

@[simp] theorem id_apply (r : R) : id R r = r := by rfl

/-- Composition of homogeneous ring homomorphisms. -/
def comp (g : HomogeneousRingHom S T) (f : HomogeneousRingHom R S) : HomogeneousRingHom R T where
  __ := g.toRingHom.comp f.toRingHom
  map_comp' n _ hr := g.map_comp n (f.map_comp n hr)

@[simp] theorem comp_apply (g : HomogeneousRingHom S T) (f : HomogeneousRingHom R S) (r : R) :
    g.comp f r = g (f r) := by rfl

end HomogeneousRingHom

/-- An `R`-linear map between semi-graded `R`-modules preserving each homogeneous component. -/
structure HomogeneousLinearMap (R : Type u) (M : Type v) (N : Type w)
    [Ring R] [SemiGradedRing R]
    [AddCommGroup M] [Module R M] [SemiGradedModule R M]
    [AddCommGroup N] [Module R N] [SemiGradedModule R N] extends M →ₗ[R] N where
  /-- Every homogeneous component of `M` is mapped into the same-degree component of `N`. -/
  map_comp' : ∀ (n : ℤ) {x : M},
    x ∈ SemiGradedModule.comp (R := R) (M := M) n →
      toFun x ∈ SemiGradedModule.comp (R := R) (M := N) n

namespace HomogeneousLinearMap

/-- The identity homogeneous linear map. -/
def id (R : Type u) (M : Type v) [Ring R] [SemiGradedRing R]
    [AddCommGroup M] [Module R M] [SemiGradedModule R M] : HomogeneousLinearMap R M M where
  __ := LinearMap.id
  map_comp' _ _ hx := hx

variable {R : Type u} {M : Type v} {N : Type w} {P : Type*}
variable [Ring R] [SemiGradedRing R]
variable [AddCommGroup M] [Module R M] [SemiGradedModule R M]
variable [AddCommGroup N] [Module R N] [SemiGradedModule R N]
variable [AddCommGroup P] [Module R P] [SemiGradedModule R P]

instance instFunLike : FunLike (HomogeneousLinearMap R M N) M N where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

instance instLinearMapClass : LinearMapClass (HomogeneousLinearMap R M N) R M N where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

@[ext] theorem ext {f g : HomogeneousLinearMap R M N} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- A homogeneous linear map preserves homogeneous components. -/
theorem map_comp (f : HomogeneousLinearMap R M N) (n : ℤ) {x : M}
    (hx : x ∈ SemiGradedModule.comp (R := R) (M := M) n) :
    f x ∈ SemiGradedModule.comp (R := R) (M := N) n :=
  f.map_comp' n hx

/-- A homogeneous linear map commutes with homogeneous decomposition. -/
theorem decomposeM_map (f : HomogeneousLinearMap R M N) (x : M) (k : ℤ) :
    decomposeM (R := R) (f x) k = f (decomposeM (R := R) x k) :=
  decomposeM_map_of_homog f.toLinearMap.toAddMonoidHom (fun n _ hx ↦ f.map_comp n hx) x k

@[simp] theorem id_apply (x : M) : id R M x = x := by rfl

/-- Composition of homogeneous linear maps. -/
def comp (g : HomogeneousLinearMap R N P) (f : HomogeneousLinearMap R M N) :
    HomogeneousLinearMap R M P where
  __ := g.toLinearMap.comp f.toLinearMap
  map_comp' n _ hx := g.map_comp n (f.map_comp n hx)

@[simp] theorem comp_apply (g : HomogeneousLinearMap R N P) (f : HomogeneousLinearMap R M N)
    (x : M) : g.comp f x = g (f x) := by rfl

instance instZero : Zero (HomogeneousLinearMap R M N) where
  zero := ⟨0, fun _ _ _ ↦ zero_mem _⟩

instance instAdd : Add (HomogeneousLinearMap R M N) where
  add f g := ⟨f.toLinearMap + g.toLinearMap,
    fun n _ hx ↦ add_mem (f.map_comp n hx) (g.map_comp n hx)⟩

instance instNeg : Neg (HomogeneousLinearMap R M N) where
  neg f := ⟨-f.toLinearMap, fun n _ hx ↦ neg_mem (f.map_comp n hx)⟩

instance instSub : Sub (HomogeneousLinearMap R M N) where
  sub f g := ⟨f.toLinearMap - g.toLinearMap,
    fun n _ hx ↦ sub_mem (f.map_comp n hx) (g.map_comp n hx)⟩

@[simp] theorem zero_apply (x : M) : (0 : HomogeneousLinearMap R M N) x = 0 := by rfl

@[simp] theorem add_apply (f g : HomogeneousLinearMap R M N) (x : M) :
    (f + g) x = f x + g x := by rfl

@[simp] theorem neg_apply (f : HomogeneousLinearMap R M N) (x : M) : (-f) x = -f x := by rfl

@[simp] theorem sub_apply (f g : HomogeneousLinearMap R M N) (x : M) :
    (f - g) x = f x - g x := by rfl

/-- Pointwise `AddCommGroup` structure on homogeneous linear maps. -/
instance instAddCommGroup : AddCommGroup (HomogeneousLinearMap R M N) where
  add_assoc f g h := by ext x; exact add_assoc (f x) (g x) (h x)
  zero_add f := by ext x; exact zero_add (f x)
  add_zero f := by ext x; exact add_zero (f x)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by ext x; exact neg_add_cancel (f x)
  add_comm f g := by ext x; exact add_comm (f x) (g x)
  sub_eq_add_neg f g := by ext x; exact sub_eq_add_neg (f x) (g x)

/-- The kernel of a homogeneous linear map as a submodule of `M`. -/
def ker (f : HomogeneousLinearMap R M N) : Submodule R M := LinearMap.ker f.toLinearMap

theorem ker_def (f : HomogeneousLinearMap R M N) : f.ker = LinearMap.ker f.toLinearMap := by rfl

@[simp] theorem mem_ker {f : HomogeneousLinearMap R M N} {x : M} : x ∈ f.ker ↔ f x = 0 := by rfl

/-- The kernel of a homogeneous linear map is a semi-graded submodule. -/
theorem isSemiGradedSubmodule_ker (f : HomogeneousLinearMap R M N) :
    IsSemiGradedSubmodule (R := R) f.ker :=
  isSemiGradedSubmodule_comap_homog f.toLinearMap (fun n _ hx ↦ f.map_comp n hx)
    isSemiGradedSubmodule_bot

/-- The range of a homogeneous linear map as a submodule of `N`. -/
def range (f : HomogeneousLinearMap R M N) : Submodule R N := LinearMap.range f.toLinearMap

theorem range_def (f : HomogeneousLinearMap R M N) :
    f.range = LinearMap.range f.toLinearMap := by rfl

@[simp] theorem mem_range {f : HomogeneousLinearMap R M N} {y : N} :
    y ∈ f.range ↔ ∃ x, f x = y := by rfl

/-- The range of a homogeneous linear map is a semi-graded submodule. -/
theorem isSemiGradedSubmodule_range (f : HomogeneousLinearMap R M N) :
    IsSemiGradedSubmodule (R := R) f.range := by
  rw [range_def, LinearMap.range_eq_map]
  exact isSemiGradedSubmodule_map_homog f.toLinearMap (fun n _ hx ↦ f.map_comp n hx)
    isSemiGradedSubmodule_top

end HomogeneousLinearMap

/-- The inverse of a bijective homogeneous linear map is automatically homogeneous. -/
theorem bijective_homog_inv_homog {R : Type u} {M : Type v} {N : Type w}
    [Ring R] [SemiGradedRing R]
    [AddCommGroup M] [Module R M] [SemiGradedModule R M]
    [AddCommGroup N] [Module R N] [SemiGradedModule R N]
    (f : HomogeneousLinearMap R M N) (hf : Function.Bijective f)
    (n : ℤ) {y : N} (hy : y ∈ SemiGradedModule.comp (R := R) (M := N) n) :
    (LinearEquiv.ofBijective f.toLinearMap hf).symm y ∈
      SemiGradedModule.comp (R := R) (M := M) n := by
  set x := (LinearEquiv.ofBijective f.toLinearMap hf).symm y
  have hfx : f x = y := (LinearEquiv.ofBijective f.toLinearMap hf).apply_symm_apply y
  have heq : f (decomposeM (R := R) x n) = f x := by
    rw [← f.decomposeM_map, hfx, decomposeM_of_mem_same hy]
  rw [← hf.1 heq]
  exact decomposeM_mem (R := R) x n

/-- A homogeneous `R`-linear equivalence between semi-graded `R`-modules. -/
structure HomogeneousLinearEquiv (R : Type u) (M : Type v) (N : Type w)
    [Ring R] [SemiGradedRing R]
    [AddCommGroup M] [Module R M] [SemiGradedModule R M]
    [AddCommGroup N] [Module R N] [SemiGradedModule R N] extends M ≃ₗ[R] N where
  /-- Every homogeneous component of `M` is mapped into the same-degree component of `N`. -/
  map_comp' : ∀ (n : ℤ) {x : M},
    x ∈ SemiGradedModule.comp (R := R) (M := M) n →
      toFun x ∈ SemiGradedModule.comp (R := R) (M := N) n
  /-- Every homogeneous component of `N` is mapped into the same-degree component of `M`. -/
  inv_comp' : ∀ (n : ℤ) {y : N},
    y ∈ SemiGradedModule.comp (R := R) (M := N) n →
      invFun y ∈ SemiGradedModule.comp (R := R) (M := M) n

namespace HomogeneousLinearEquiv

/-- The identity homogeneous linear equivalence. -/
def refl (R : Type u) (M : Type v) [Ring R] [SemiGradedRing R]
    [AddCommGroup M] [Module R M] [SemiGradedModule R M] : HomogeneousLinearEquiv R M M where
  __ := LinearEquiv.refl R M
  map_comp' _ _ hx := hx
  inv_comp' _ _ hx := hx

variable {R : Type u} {M : Type v} {N : Type w} {P : Type*}
variable [Ring R] [SemiGradedRing R]
variable [AddCommGroup M] [Module R M] [SemiGradedModule R M]
variable [AddCommGroup N] [Module R N] [SemiGradedModule R N]
variable [AddCommGroup P] [Module R P] [SemiGradedModule R P]

instance instEquivLike : EquivLike (HomogeneousLinearEquiv R M N) M N where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h₁ _ := by cases f; cases g; congr; exact DFunLike.coe_injective h₁

instance instLinearEquivClass : LinearEquivClass (HomogeneousLinearEquiv R M N) R M N where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

/-- Forward homogeneous linear map underlying a homogeneous linear equivalence. -/
def toHomogeneousLinearMap (e : HomogeneousLinearEquiv R M N) : HomogeneousLinearMap R M N where
  __ := e.toLinearEquiv.toLinearMap
  map_comp' := e.map_comp'

/-- The inverse of a homogeneous linear equivalence. -/
def symm (e : HomogeneousLinearEquiv R M N) : HomogeneousLinearEquiv R N M where
  __ := e.toLinearEquiv.symm
  map_comp' := e.inv_comp'
  inv_comp' := e.map_comp'

@[simp] theorem symm_apply_apply (e : HomogeneousLinearEquiv R M N) (x : M) : e.symm (e x) = x :=
  e.left_inv x

@[simp] theorem apply_symm_apply (e : HomogeneousLinearEquiv R M N) (y : N) : e (e.symm y) = y :=
  e.right_inv y

/-- Composition of homogeneous linear equivalences. -/
def trans (e₁ : HomogeneousLinearEquiv R M N) (e₂ : HomogeneousLinearEquiv R N P) :
    HomogeneousLinearEquiv R M P where
  __ := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_comp' n _ hx := e₂.map_comp' n (e₁.map_comp' n hx)
  inv_comp' n _ hz := e₁.inv_comp' n (e₂.inv_comp' n hz)

/-- Promote a bijective homogeneous linear map to a `HomogeneousLinearEquiv`. -/
noncomputable def ofBijective (f : HomogeneousLinearMap R M N) (hf : Function.Bijective f) :
    HomogeneousLinearEquiv R M N where
  __ := LinearEquiv.ofBijective f.toLinearMap hf
  map_comp' := f.map_comp'
  inv_comp' n _ hy := bijective_homog_inv_homog f hf n hy

@[simp] theorem ofBijective_apply (f : HomogeneousLinearMap R M N) (hf : Function.Bijective f)
    (x : M) : ofBijective f hf x = f x := by rfl

end HomogeneousLinearEquiv
end Morphisms
end SemiGraded
