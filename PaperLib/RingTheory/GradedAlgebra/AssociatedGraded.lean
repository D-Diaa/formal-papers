module

public import Mathlib.Algebra.Algebra.Subalgebra.Tower
public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.Abelian
public import TauCeti.Algebra.Category.GradedModuleCat.RestrictScalars
public import TauCeti.Algebra.Module.GradedModule.Generated
public import TauCeti.RingTheory.Ideal.AssociatedGraded

import Mathlib.RingTheory.Ideal.Maps

/-!
# Associated Graded Modules and Adic-Strict Exactness

For a commutative `k`-algebra `R`, an ideal `I : Ideal R`, and an `R`-module `M`, this module
constructs the `I`-adic associated graded module
`gr_I(M) = ⨁ n : ℕ, (I ^ n • ⊤) ⧸ (I ^ (n + 1) • ⊤)` as a nonnegatively `ℤ`-graded module
`PaperLib.Ideal.associatedGradedModuleObj` over the associated graded `k`-algebra
`Ideal.AssociatedGraded I`.

## Main declarations

* `PaperLib.Ideal.associatedGradedAlgebra`, `PaperLib.Ideal.associatedGradedPiece`,
  `PaperLib.Ideal.associatedGradedGradedAlgebra`: nonnegatively `ℤ`-graded `k`-algebra structure on
  `Ideal.AssociatedGraded I`.
* `PaperLib.Ideal.adicSubmodule`, `PaperLib.Ideal.ModuleGradedPiece`,
  `PaperLib.Ideal.AssociatedGradedModule`, `PaperLib.Ideal.AssociatedGradedModule.mk`,
  `PaperLib.Ideal.associatedGradedModuleObj`: the `I`-adic filtration submodules `I ^ n • ⊤`,
  quotient pieces, homogeneous class map, and `GradedModuleCat` object `gr_I(M)`.
* `PaperLib.Ideal.associatedGradedModuleObj_piece_ofNat`,
  `PaperLib.Ideal.associatedGradedModuleObj_piece_eq_bot_of_neg`,
  `PaperLib.Ideal.associatedGradedModuleObj_isGeneratedInDegree_zero`: homogeneous piece
  characterizations and generation of `gr_I(M)` over `gr_I(R)` in internal degree `0`.
* `PaperLib.Ideal.AssociatedGraded.mapAlgHom`, `PaperLib.Ideal.AssociatedGraded.mapAlgEquiv`:
  induced graded `k`-algebra homomorphisms and equivalences on `gr_I(R)`.
* `PaperLib.Ideal.AssociatedGradedModule.map`, `PaperLib.Ideal.AssociatedGradedModule.mapIso`,
  `PaperLib.Ideal.AssociatedGradedModule.regularIso`,
  `PaperLib.Ideal.AssociatedGradedModule.shiftObjIso`,
  `PaperLib.Ideal.AssociatedGradedModule.directSumIso`,
  `PaperLib.Ideal.AssociatedGradedModule.restrictScalarsIso`: functoriality, isomorphism
  invariance, regular module identification, shift invariance, arbitrary direct-sum commutation,
  and scalar restriction along `k`-algebra homomorphisms.
* `PaperLib.Ideal.AssociatedGradedModule.exact_of_strict`,
  `PaperLib.Ideal.AssociatedGradedModule.shortExact_of_strict`,
  `PaperLib.Ideal.AssociatedGradedModule.not_injective_mul_two_int`: exactness of `gr_I(-)` on
  `I`-adic strict short exact sequences and sharpness counterexample on `ℤ` at `(2)`.

## References

* [D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*][Eisenbud1995] (1995),
  Graduate Texts in Mathematics **150**, Springer-Verlag, New York, doi:10.1007/978-1-4612-5350-1,
  ISBN 978-0-387-94268-1.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge Studies in Advanced
  Mathematics **8**, Cambridge University Press, doi:10.1017/cbo9781139171762,
  ISBN 978-0-521-36764-6.
* [W. Bruns and J. Herzog, *Cohen-Macaulay Rings*][brunsHerzog1998] (1998), Revised ed., Cambridge
  Studies in Advanced Mathematics **39**, Cambridge University Press,
  doi:10.1017/cbo9780511608681, ISBN 0-521-56674-6.
* J. D. Sally, "On the associated graded ring of a local Cohen-Macaulay ring", *Journal of
  Mathematics of Kyoto University* **17** (1977), no. 1, 19–21, doi:10.1215/kjm/1250522807.
* J. Herzog and S. B. Iyengar, "Koszul modules", *Journal of Pure and Applied Algebra* **201**
  (2005), no. 1-3, 154–188, doi:10.1016/j.jpaa.2004.12.037.
-/

public section

noncomputable section

open CategoryTheory
open scoped DirectSum

universe uk uk₀ uR uM uN uP uS uA w

namespace PaperLib.Ideal

/-! ### 1. Nonnegatively `ℤ`-Graded `k`-Algebra Structure on `Ideal.AssociatedGraded I` -/

section GradedRing

variable (k : Type uk) [CommRing k] {R : Type uR} [CommRing R] [Algebra k R] (I : _root_.Ideal R)

/-- The canonical `k`-algebra structure on `Ideal.AssociatedGraded I` induced by `k → R → gr_I R`,
with scalar multiplication definitionally equal to the componentwise `DirectSum` `k`-action. -/
@[expose, instance_reducible]
def associatedGradedAlgebra : Algebra k I.AssociatedGraded where
  algebraMap := (algebraMap R I.AssociatedGraded).comp (algebraMap k R)
  commutes' _ _ := mul_comm _ _
  smul_def' c x := by
    rw [RingHom.comp_apply, ← Algebra.smul_def (algebraMap k R c) x, algebraMap_smul]

scoped[PaperLib.Ideal.AssociatedGraded] attribute [instance] associatedGradedAlgebra

open scoped PaperLib.Ideal.AssociatedGraded

/-- The algebra map `k →+* I.AssociatedGraded` factors through `R`. -/
theorem associatedGradedAlgebra_algebraMap (c : k) :
    (associatedGradedAlgebra k I).algebraMap c =
      algebraMap R I.AssociatedGraded (algebraMap k R c) :=
  rfl

/-- The `i`-th homogeneous `k`-submodule of `Ideal.AssociatedGraded I` for `i : ℤ`: the `n`-th
summand `I ^ n ⧸ I ^ (n + 1)` when `i = n ≥ 0`, and `⊥` when `i < 0`. -/
def associatedGradedPiece (i : ℤ) : Submodule k I.AssociatedGraded :=
  if 0 ≤ i then (DirectSum.lof k ℕ I.GradedPiece i.toNat).range else ⊥

/-- For `n : ℕ`, the degree-`n` piece of `gr_I R` is the range of the `n`-th summand inclusion. -/
@[simp]
theorem associatedGradedPiece_ofNat (n : ℕ) :
    associatedGradedPiece k I (n : ℤ) = (DirectSum.lof k ℕ I.GradedPiece n).range := by
  simp [associatedGradedPiece]

/-- All negative-degree pieces of `gr_I R` vanish. -/
theorem associatedGradedPiece_of_neg {i : ℤ} (hi : i < 0) :
    associatedGradedPiece k I i = ⊥ := by
  simp [associatedGradedPiece, not_le.mpr hi]

/-- Membership in `associatedGradedPiece k I (n : ℤ)` for `n : ℕ`. -/
theorem mem_associatedGradedPiece_ofNat_iff (n : ℕ) (x : I.AssociatedGraded) :
    x ∈ associatedGradedPiece k I (n : ℤ) ↔
      ∃ y : I.GradedPiece n, DirectSum.of I.GradedPiece n y = x := by
  rw [associatedGradedPiece_ofNat]; rfl

/-- Every homogeneous class `AssociatedGraded.mk I n x` lies in degree `n`. -/
theorem AssociatedGraded.mk_mem_associatedGradedPiece {n : ℕ} (x : ↥(I ^ n)) :
    _root_.Ideal.AssociatedGraded.mk I n x ∈ associatedGradedPiece k I (n : ℤ) :=
  (mem_associatedGradedPiece_ofNat_iff k I n _).mpr
    ⟨Submodule.Quotient.mk x, (_root_.Ideal.AssociatedGraded.mk_apply n x).symm⟩

/-- The nonnegatively `ℤ`-graded `k`-algebra structure on `Ideal.AssociatedGraded I`. -/
@[expose, instance_reducible]
def associatedGradedGradedAlgebra : GradedAlgebra (associatedGradedPiece k I) :=
  let dec : I.AssociatedGraded →+ ⨁ i : ℤ, associatedGradedPiece k I i :=
    DirectSum.toAddMonoid fun n ↦
      (DirectSum.of (fun i ↦ ↥(associatedGradedPiece k I i)) (n : ℤ)).comp
        { toFun := fun y ↦ ⟨DirectSum.of I.GradedPiece n y,
            (mem_associatedGradedPiece_ofNat_iff k I n _).mpr ⟨y, rfl⟩⟩
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  { toDecomposition := DirectSum.Decomposition.ofAddHom (associatedGradedPiece k I) dec
      (DirectSum.addHom_ext fun n y ↦ by
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
        change DirectSum.coeAddMonoidHom _ (dec (DirectSum.of I.GradedPiece n y)) = _
        dsimp only [dec]; rw [DirectSum.toAddMonoid_of]; simp)
      (DirectSum.addHom_ext fun i x ↦ by
        simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
        by_cases hi : 0 ≤ i
        · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
          obtain ⟨y, hy⟩ := (mem_associatedGradedPiece_ofNat_iff k I n x.1).mp x.2
          have hx : x = ⟨DirectSum.of I.GradedPiece n y,
              (mem_associatedGradedPiece_ofNat_iff k I n _).mpr ⟨y, rfl⟩⟩ := Subtype.ext hy.symm
          rw [hx]; dsimp only [dec]; exact DirectSum.toAddMonoid_of _ n y
        · have hbot := associatedGradedPiece_of_neg k I (not_le.mp hi)
          have hx0 : x = 0 := Subtype.ext <| by
            simpa only [hbot, Submodule.mem_bot, ZeroMemClass.coe_zero] using x.2
          simp [hx0])
    one_mem := by
      change (1 : I.AssociatedGraded) ∈ associatedGradedPiece k I ((0 : ℕ) : ℤ)
      rw [← _root_.Ideal.AssociatedGraded.mk_zero_one (I := I)]
      exact AssociatedGraded.mk_mem_associatedGradedPiece k I _
    mul_mem := fun {i j a b} ha hb ↦ by
      by_cases hi : 0 ≤ i
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hi
        by_cases hj : 0 ≤ j
        · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
          obtain ⟨x, rfl⟩ := (mem_associatedGradedPiece_ofNat_iff k I m a).mp ha
          obtain ⟨y, rfl⟩ := (mem_associatedGradedPiece_ofNat_iff k I n b).mp hb
          rw [← Nat.cast_add, mem_associatedGradedPiece_ofNat_iff, DirectSum.of_mul_of]
          exact ⟨GradedMonoid.GMul.mul x y, rfl⟩
        · rw [associatedGradedPiece_of_neg k I (not_le.mp hj), Submodule.mem_bot] at hb; simp [hb]
      · rw [associatedGradedPiece_of_neg k I (not_le.mp hi), Submodule.mem_bot] at ha; simp [ha] }

scoped[PaperLib.Ideal.AssociatedGraded] attribute [instance] associatedGradedGradedAlgebra

end GradedRing

open scoped PaperLib.Ideal.AssociatedGraded

/-! ### 2. The `I`-Adic Associated Graded Module `gr_I(M)` -/

section AssociatedGradedModuleDef

variable {R : Type uR} [CommRing R] (I : _root_.Ideal R)
variable (M : Type uM) [AddCommGroup M] [Module R M]

/-- The `n`-th `I`-adic filtration submodule `I ^ n • ⊤` of an `R`-module `M`. -/
def adicSubmodule (n : ℕ) : Submodule R M :=
  I ^ n • (⊤ : Submodule R M)

/-- The `0`-th `I`-adic filtration submodule of `M` is `⊤`. -/
@[simp]
theorem adicSubmodule_zero : adicSubmodule I M 0 = ⊤ := by simp [adicSubmodule]

/-- The `I`-adic filtration of `R` as a module over itself is `I ^ n`. -/
theorem adicSubmodule_self (n : ℕ) : adicSubmodule I R n = I ^ n := by
  rw [adicSubmodule, ← _root_.Ideal.one_eq_top, smul_eq_mul, mul_one]

/-- The `I`-adic filtration is descending: `I ^ (n + 1) M ≤ I ^ n M`. -/
theorem adicSubmodule_succ_le (n : ℕ) : adicSubmodule I M (n + 1) ≤ adicSubmodule I M n :=
  Submodule.smul_mono_left (_root_.Ideal.pow_le_pow_right (Nat.le_succ n))

/-- Scalar multiplication maps `I ^ i × (I ^ j M)` into `I ^ (i + j) M`. -/
theorem smul_mem_adicSubmodule_add {i j : ℕ} {r : R} (hr : r ∈ I ^ i) {m : M}
    (hm : m ∈ adicSubmodule I M j) : r • m ∈ adicSubmodule I M (i + j) := by
  rw [adicSubmodule, pow_add, mul_smul]
  exact Submodule.smul_mem_smul hr hm

/-- Every `R`-linear map preserves the `I`-adic filtration. -/
theorem map_adicSubmodule_le {N : Type uN} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (n : ℕ) :
    (adicSubmodule I M n).map f ≤ adicSubmodule I N n := by
  rw [adicSubmodule, adicSubmodule, Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl le_top

section
variable {M}

/-- An `R`-linear map sends elements of `I ^ n M` into `I ^ n N`. -/
theorem map_mem_adicSubmodule {N : Type uN} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) {n : ℕ} {x : M} (hx : x ∈ adicSubmodule I M n) :
    f x ∈ adicSubmodule I N n :=
  map_adicSubmodule_le I M f n (Submodule.mem_map_of_mem hx)

/-- A surjective `R`-linear map maps `I ^ n M` onto `I ^ n N`. -/
theorem map_adicSubmodule_eq {N : Type uN} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) (n : ℕ) :
    (adicSubmodule I M n).map f = adicSubmodule I N n := by
  rw [adicSubmodule, adicSubmodule, Submodule.map_smul'', Submodule.map_top,
    LinearMap.range_eq_top.mpr hf]

end

/-- The degree-`n` quotient piece `(I ^ n • ⊤) ⧸ (I ^ (n + 1) • ⊤)` of `gr_I(M)`. -/
abbrev ModuleGradedPiece (n : ℕ) : Type uM :=
  ↥(adicSubmodule I M n) ⧸ Submodule.comap (adicSubmodule I M n).subtype (adicSubmodule I M (n + 1))

/-- The `I`-adic associated graded module `gr_I(M) = ⨁ n : ℕ, (I ^ n • ⊤) ⧸ (I ^ (n + 1) • ⊤)`. -/
abbrev AssociatedGradedModule : Type uM :=
  ⨁ n : ℕ, ModuleGradedPiece I M n

section
variable {I M}

/-- The class of `x ∈ I ^ n M` in `ModuleGradedPiece I M n` vanishes iff `x ∈ I ^ (n + 1) M`. -/
theorem moduleGradedPiece_mk_eq_zero_iff {n : ℕ} (x : ↥(adicSubmodule I M n)) :
    (Submodule.Quotient.mk x : ModuleGradedPiece I M n) = 0 ↔
      (x : M) ∈ adicSubmodule I M (n + 1) := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]

end

private def preModuleAction (i j : ℕ) :
    ↥(I ^ i) →ₗ[R] ↥(adicSubmodule I M j) →ₗ[R] ModuleGradedPiece I M (i + j) :=
  (LinearMap.mk₂ R
    (fun (r : ↥(I ^ i)) (x : ↥(adicSubmodule I M j)) ↦
      (⟨(r : R) • (x : M), smul_mem_adicSubmodule_add I M r.2 x.2⟩ :
        ↥(adicSubmodule I M (i + j))))
    (fun _ _ _ ↦ Subtype.ext (add_smul _ _ _))
    (fun _ _ _ ↦ Subtype.ext (smul_assoc _ _ _))
    (fun _ _ _ ↦ Subtype.ext (smul_add _ _ _))
    (fun _ _ _ ↦ Subtype.ext (smul_comm _ _ _))).compr₂ (Submodule.mkQ _)

private theorem preModuleAction_ker_left (i j : ℕ) :
    Submodule.comap (I ^ i).subtype (I ^ (i + 1)) ≤ (preModuleAction I M i j).ker := by
  intro r hr
  rw [Submodule.mem_comap, Submodule.subtype_apply] at hr
  rw [LinearMap.mem_ker]; ext x
  change (Submodule.Quotient.mk
    (⟨(r : R) • (x : M), smul_mem_adicSubmodule_add I M r.2 x.2⟩ :
      ↥(adicSubmodule I M (i + j))) : ModuleGradedPiece I M (i + j)) = 0
  rw [moduleGradedPiece_mk_eq_zero_iff]
  have h := smul_mem_adicSubmodule_add I M hr x.2
  rwa [Nat.add_right_comm] at h

private theorem preModuleAction_ker_right (i j : ℕ) :
    Submodule.comap (adicSubmodule I M j).subtype (adicSubmodule I M (j + 1)) ≤
      (preModuleAction I M i j).flip.ker := by
  intro x hx
  rw [Submodule.mem_comap, Submodule.subtype_apply] at hx
  rw [LinearMap.mem_ker]; ext r
  change (Submodule.Quotient.mk
    (⟨(r : R) • (x : M), smul_mem_adicSubmodule_add I M r.2 x.2⟩ :
      ↥(adicSubmodule I M (i + j))) : ModuleGradedPiece I M (i + j)) = 0
  rw [moduleGradedPiece_mk_eq_zero_iff]
  exact smul_mem_adicSubmodule_add I M (i := i) (j := j + 1) r.2 hx

/-- Homogeneous scalar pairing
`I.GradedPiece i →ₗ[R] ModuleGradedPiece I M j →ₗ[R] ModuleGradedPiece I M (i + j)`. -/
def moduleGradedSMul (i j : ℕ) :
    I.GradedPiece i →ₗ[R] ModuleGradedPiece I M j →ₗ[R] ModuleGradedPiece I M (i + j) :=
  (preModuleAction I M i j).liftQ₂ _ _
    (preModuleAction_ker_left I M i j) (preModuleAction_ker_right I M i j)

/-- On quotient classes, `moduleGradedSMul` multiplies representatives in `R` and `M`. -/
@[simp]
theorem moduleGradedSMul_mk (i j : ℕ) (r : ↥(I ^ i)) (x : ↥(adicSubmodule I M j)) :
    moduleGradedSMul I M i j (Submodule.Quotient.mk r) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        (⟨(r : R) • (x : M), smul_mem_adicSubmodule_add I M r.2 x.2⟩ :
          ↥(adicSubmodule I M (i + j))) := by
  rw [moduleGradedSMul, LinearMap.liftQ₂_mk]; rfl

private theorem moduleGradedSMul_mk_eq_cast {i j m : ℕ} (h : i + j = m)
    (r : ↥(I ^ i)) (x : ↥(adicSubmodule I M j)) (z : ↥(adicSubmodule I M m))
    (hz : (r : R) • (x : M) = z) :
    cast (congrArg (ModuleGradedPiece I M) h)
        (moduleGradedSMul I M i j (Submodule.Quotient.mk r) (Submodule.Quotient.mk x)) =
      Submodule.Quotient.mk z := by
  subst h; rw [moduleGradedSMul_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hz)

/-- The `GradedMonoid.GSMul` structure of `I.GradedPiece` on `ModuleGradedPiece I M`. -/
instance instGradedMonoidGSMul : GradedMonoid.GSMul I.GradedPiece (ModuleGradedPiece I M) where
  smul {i j} a x := moduleGradedSMul I M i j a x

/-- The `DirectSum.Gmodule` structure of `I.GradedPiece` on `ModuleGradedPiece I M`. -/
instance instDirectSumGmodule : DirectSum.Gmodule I.GradedPiece (ModuleGradedPiece I M) where
  add_smul a b x := (moduleGradedSMul I M _ _).map_add₂ a b x
  zero_smul x := LinearMap.map_zero₂ (moduleGradedSMul I M _ _) x
  smul_add a x y := (moduleGradedSMul I M _ _ a).map_add x y
  smul_zero a := (moduleGradedSMul I M _ _ a).map_zero
  one_smul := fun ⟨j, x⟩ ↦ by
    apply Sigma.ext (Nat.zero_add j)
    apply heq_of_cast_eq (congrArg (ModuleGradedPiece I M) (Nat.zero_add j))
    induction x using Submodule.Quotient.induction_on with | _ x =>
    change cast _ (moduleGradedSMul I M 0 j (_root_.Ideal.gradedOne I)
      (Submodule.Quotient.mk x)) = _
    rw [← _root_.Ideal.gradedAlgebraMap₀_one, _root_.Ideal.gradedAlgebraMap₀_apply]
    exact moduleGradedSMul_mk_eq_cast I M (Nat.zero_add j) ⟨1, I.mem_pow_zero 1⟩ x x
      (one_smul R (x : M))
  mul_smul := fun ⟨i, a⟩ ⟨j, b⟩ ⟨m, x⟩ ↦ by
    apply Sigma.ext (Nat.add_assoc i j m)
    apply heq_of_cast_eq (congrArg (ModuleGradedPiece I M) (Nat.add_assoc i j m))
    induction a using Submodule.Quotient.induction_on with | _ a =>
    induction b using Submodule.Quotient.induction_on with | _ b =>
    induction x using Submodule.Quotient.induction_on with | _ x =>
    change cast _ (moduleGradedSMul I M (i + j) m (_root_.Ideal.gradedMul I i j _ _) _) =
      moduleGradedSMul I M i (j + m) _ (moduleGradedSMul I M j m _ _)
    rw [_root_.Ideal.gradedMul_mk, moduleGradedSMul_mk I M j m b x]
    conv_rhs => rw [moduleGradedSMul_mk]
    exact moduleGradedSMul_mk_eq_cast I M (Nat.add_assoc i j m) _ x _
      (mul_smul (a : R) (b : R) (x : M))

/-- The `Ideal.AssociatedGraded I`-module structure on `AssociatedGradedModule I M`. -/
instance instModuleAssociatedGraded :
    Module I.AssociatedGraded (AssociatedGradedModule I M) :=
  DirectSum.Gmodule.module I.GradedPiece (ModuleGradedPiece I M)

/-- Scalar multiplication of homogeneous summands in `gr_I(R)` and `gr_I(M)`. -/
theorem of_smul_of {i j : ℕ} (a : I.GradedPiece i) (x : ModuleGradedPiece I M j) :
    (DirectSum.of I.GradedPiece i a : I.AssociatedGraded) •
      (DirectSum.of (ModuleGradedPiece I M) j x : AssociatedGradedModule I M) =
      DirectSum.of (ModuleGradedPiece I M) (i + j) (moduleGradedSMul I M i j a x) :=
  DirectSum.Gmodule.of_smul_of I.GradedPiece (ModuleGradedPiece I M) a x

/-- Acting on `gr_I(M)` via `algebraMap R (gr_I R)` agrees with the componentwise `R`-action. -/
theorem algebraMap_smul_associatedGradedModule (r : R) (x : AssociatedGradedModule I M) :
    algebraMap R I.AssociatedGraded r • x = r • x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j y =>
    induction y using Submodule.Quotient.induction_on with | _ y =>
    rw [← _root_.Ideal.AssociatedGraded.mk_zero ⟨r, I.mem_pow_zero r⟩,
      _root_.Ideal.AssociatedGraded.mk_apply, of_smul_of]
    rw [← DirectSum.of_smul]
    apply DirectSum.of_eq_of_gradedMonoid_eq
    apply Sigma.ext (Nat.zero_add j)
    apply heq_of_cast_eq (congrArg (ModuleGradedPiece I M) (Nat.zero_add j))
    exact moduleGradedSMul_mk_eq_cast I M (Nat.zero_add j) ⟨r, I.mem_pow_zero r⟩ y (r • y) rfl
  | add _ _ ih₁ ih₂ => rw [smul_add, smul_add, ih₁, ih₂]

namespace AssociatedGradedModule

/-- The class in degree `n` of an element `x ∈ I ^ n M` inside `gr_I(M)`. -/
def mk (n : ℕ) : ↥(adicSubmodule I M n) →ₗ[R] AssociatedGradedModule I M :=
  DirectSum.lof R ℕ (ModuleGradedPiece I M) n ∘ₗ Submodule.mkQ _

/-- The class in degree `n` is the summand inclusion of the quotient class. -/
theorem mk_apply (n : ℕ) (x : ↥(adicSubmodule I M n)) :
    mk I M n x = DirectSum.of (ModuleGradedPiece I M) n (Submodule.Quotient.mk x) :=
  (rfl)

variable {I M}

/-- The class of `x ∈ I ^ n M` in degree `n` vanishes iff `x ∈ I ^ (n + 1) M`. -/
@[simp]
theorem mk_eq_zero_iff {n : ℕ} (x : ↥(adicSubmodule I M n)) :
    mk I M n x = 0 ↔ (x : M) ∈ adicSubmodule I M (n + 1) := by
  rw [mk_apply, map_eq_zero_iff _ (DirectSum.of_injective n), moduleGradedPiece_mk_eq_zero_iff]

/-- Two elements of `I ^ n M` have the same class in degree `n` iff they agree modulo
`I ^ (n + 1) M`. -/
theorem mk_eq_mk_iff {n : ℕ} (x y : ↥(adicSubmodule I M n)) :
    mk I M n x = mk I M n y ↔ (x : M) - y ∈ adicSubmodule I M (n + 1) := by
  rw [← Submodule.coe_sub, ← mk_eq_zero_iff, map_sub, sub_eq_zero]

/-- The class of an element does not depend on how its degree is written. -/
theorem mk_congr {m n : ℕ} (h : m = n) (x : ↥(adicSubmodule I M m)) :
    mk I M m x = mk I M n ⟨(x : M), h ▸ x.2⟩ := by
  subst n; rfl

/-- Homogeneous scalar multiplication rule on classes in `gr_I(R)` and `gr_I(M)`. -/
theorem mk_smul_mk {i j : ℕ} (r : ↥(I ^ i)) (x : ↥(adicSubmodule I M j)) :
    _root_.Ideal.AssociatedGraded.mk I i r • mk I M j x =
      mk I M (i + j) ⟨(r : R) • (x : M), smul_mem_adicSubmodule_add I M r.2 x.2⟩ := by
  rw [_root_.Ideal.AssociatedGraded.mk_apply, mk_apply, of_smul_of, moduleGradedSMul_mk, mk_apply]

/-- Two additive homomorphisms out of `gr_I(M)` agree once they agree on all classes
`mk I M n x`. -/
theorem addMonoidHom_ext {G : Type w} [AddCommMonoid G] {φ ψ : AssociatedGradedModule I M →+ G}
    (h : ∀ n (x : ↥(adicSubmodule I M n)), φ (mk I M n x) = ψ (mk I M n x)) : φ = ψ :=
  DirectSum.addHom_ext fun n y ↦ by
    induction y using Submodule.Quotient.induction_on with | _ x => exact h n x

/-- Two `gr_I(R)`-linear maps out of `gr_I(M)` agree once they agree on all classes
`mk I M n x`. -/
theorem linearMap_ext {N : Type w} [AddCommGroup N] [Module I.AssociatedGraded N]
    {φ ψ : AssociatedGradedModule I M →ₗ[I.AssociatedGraded] N}
    (h : ∀ n (x : ↥(adicSubmodule I M n)), φ (mk I M n x) = ψ (mk I M n x)) : φ = ψ :=
  LinearMap.toAddMonoidHom_injective (addMonoidHom_ext h)

private theorem smul_compat_of_mk {N : Type w} [AddCommGroup N] [Module I.AssociatedGraded N]
    (φ : AssociatedGradedModule I M →+ N)
    (h : ∀ i j (r : ↥(I ^ i)) (m : ↥(adicSubmodule I M j)),
      φ (mk I M (i + j) ⟨(r : R) • (m : M), smul_mem_adicSubmodule_add I M r.2 m.2⟩) =
        _root_.Ideal.AssociatedGraded.mk I i r • φ (mk I M j m))
    (a : I.AssociatedGraded) (x : AssociatedGradedModule I M) :
    φ (a • x) = a • φ x := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of i a' =>
    induction a' using Submodule.Quotient.induction_on with | _ r =>
    induction x using DirectSum.induction_on with
    | zero => simp
    | of j y =>
      induction y using Submodule.Quotient.induction_on with | _ m =>
      rw [← _root_.Ideal.AssociatedGraded.mk_apply, ← mk_apply, mk_smul_mk]
      exact h i j r m
    | add _ _ ih₁ ih₂ => rw [smul_add, map_add, ih₁, ih₂, map_add, smul_add]
  | add _ _ ih₁ ih₂ => rw [add_smul, map_add, ih₁, ih₂, add_smul]

end AssociatedGradedModule

end AssociatedGradedModuleDef

/-! ### 3. `GradedModuleCat` Object `PaperLib.Ideal.associatedGradedModuleObj` -/

section GradedModuleCatObj

variable (k : Type uk) [CommRing k] {R : Type uR} [CommRing R] [Algebra k R] (I : _root_.Ideal R)
variable (M : Type uM) [AddCommGroup M] [Module R M]

/-- The `k`-module structure on `AssociatedGradedModule I M` obtained by restricting scalars along
`algebraMap k I.AssociatedGraded`. -/
@[expose, instance_reducible]
def associatedGradedModuleBaseModule : Module k (AssociatedGradedModule I M) :=
  Module.compHom (AssociatedGradedModule I M) (algebraMap k I.AssociatedGraded)

scoped[PaperLib.Ideal.AssociatedGraded] attribute [instance] associatedGradedModuleBaseModule

open scoped PaperLib.Ideal.AssociatedGraded

/-- The `i`-th homogeneous `k`-submodule of `AssociatedGradedModule I M` for `i : ℤ`: the `n`-th
summand `(I ^ n M) ⧸ (I ^ (n + 1) M)` when `i = n ≥ 0`, and `⊥` when `i < 0`. -/
def associatedGradedModulePiece (i : ℤ) : Submodule k (AssociatedGradedModule I M) :=
  if 0 ≤ i then
    { carrier := {x | ∃ y : ModuleGradedPiece I M i.toNat,
        (DirectSum.of (ModuleGradedPiece I M) i.toNat y : AssociatedGradedModule I M) = x}
      add_mem' := by rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ + y₂, map_add _ y₁ y₂⟩
      zero_mem' := ⟨0, map_zero _⟩
      smul_mem' := by
        rintro c _ ⟨y, rfl⟩
        refine ⟨algebraMap k R c • y, ?_⟩
        change (DirectSum.of _ _ _ : AssociatedGradedModule I M) =
          (associatedGradedAlgebra k I).algebraMap c • _
        rw [associatedGradedAlgebra_algebraMap, algebraMap_smul_associatedGradedModule]
        exact DirectSum.of_smul R i.toNat (algebraMap k R c) y }
  else
    ⊥

/-- Membership in `associatedGradedModulePiece k I M (n : ℤ)` for `n : ℕ`. -/
theorem mem_associatedGradedModulePiece_ofNat_iff (n : ℕ) (x : AssociatedGradedModule I M) :
    x ∈ associatedGradedModulePiece k I M (n : ℤ) ↔
      ∃ y : ModuleGradedPiece I M n,
        (DirectSum.of (ModuleGradedPiece I M) n y : AssociatedGradedModule I M) = x := by
  simp [associatedGradedModulePiece]

/-- Negative-degree homogeneous pieces of `AssociatedGradedModule I M` vanish. -/
theorem associatedGradedModulePiece_of_neg {i : ℤ} (hi : i < 0) :
    associatedGradedModulePiece k I M i = ⊥ := by
  simp [associatedGradedModulePiece, not_le.mpr hi]

/-- The internal `ℤ`-grading on `AssociatedGradedModule I M`. -/
@[expose]
def associatedGradedModuleGrading : TauCeti.InternalGrading k (AssociatedGradedModule I M) ℤ :=
  let dec : AssociatedGradedModule I M →+ ⨁ i : ℤ, associatedGradedModulePiece k I M i :=
    DirectSum.toAddMonoid fun n ↦
      (DirectSum.of (fun i ↦ ↥(associatedGradedModulePiece k I M i)) (n : ℤ)).comp
        { toFun := fun y ↦ ⟨DirectSum.of (ModuleGradedPiece I M) n y,
            (mem_associatedGradedModulePiece_ofNat_iff k I M n _).mpr ⟨y, rfl⟩⟩
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  let _ : DirectSum.Decomposition (associatedGradedModulePiece k I M) :=
    DirectSum.Decomposition.ofAddHom (associatedGradedModulePiece k I M) dec
      (DirectSum.addHom_ext fun n y ↦ by
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
        change DirectSum.coeAddMonoidHom _ (dec (DirectSum.of (ModuleGradedPiece I M) n y)) = _
        dsimp only [dec]; rw [DirectSum.toAddMonoid_of]; simp)
      (DirectSum.addHom_ext fun i x ↦ by
        simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
        by_cases hi : 0 ≤ i
        · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
          obtain ⟨y, hy⟩ := (mem_associatedGradedModulePiece_ofNat_iff k I M n x.1).mp x.2
          have hx : x = ⟨DirectSum.of (ModuleGradedPiece I M) n y,
              (mem_associatedGradedModulePiece_ofNat_iff k I M n _).mpr ⟨y, rfl⟩⟩ :=
            Subtype.ext hy.symm
          rw [hx]; dsimp only [dec]; exact DirectSum.toAddMonoid_of _ n y
        · have hbot := associatedGradedModulePiece_of_neg k I M (not_le.mp hi)
          have hx0 : x = 0 := Subtype.ext <| by
            simpa only [hbot, Submodule.mem_bot, ZeroMemClass.coe_zero] using x.2
          simp [hx0])
  ⟨associatedGradedModulePiece k I M,
    DirectSum.Decomposition.isInternal (associatedGradedModulePiece k I M)⟩

/-- The `I`-adic associated graded module `gr_I(M)` bundled as an object of
`TauCeti.GradedModuleCat (associatedGradedPiece k I)`. -/
abbrev associatedGradedModuleObj :
    TauCeti.GradedModuleCat.{uM} (associatedGradedPiece k I) where
  carrier := AssociatedGradedModule I M
  isModuleBase := associatedGradedModuleBaseModule k I M
  isScalarTower := ⟨fun c a x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  grading := associatedGradedModuleGrading k I M
  gradedSMul := ⟨fun {i j} a x ha hx ↦ by
    by_cases hi : 0 ≤ i
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      by_cases hj : 0 ≤ j
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
        obtain ⟨a', rfl⟩ := (mem_associatedGradedPiece_ofNat_iff k I m a).mp ha
        obtain ⟨x', rfl⟩ := (mem_associatedGradedModulePiece_ofNat_iff k I M n x).mp hx
        change _ ∈ associatedGradedModulePiece k I M ((m : ℤ) + (n : ℤ))
        rw [← Nat.cast_add, of_smul_of]
        exact (mem_associatedGradedModulePiece_ofNat_iff k I M (m + n) _).mpr
          ⟨moduleGradedSMul I M m n a' x', rfl⟩
      · have hbot := associatedGradedModulePiece_of_neg k I M (not_le.mp hj)
        have hx0 : x = 0 := by
          simpa only [associatedGradedModuleGrading, hbot, Submodule.mem_bot] using hx
        simp [hx0]
    · rw [associatedGradedPiece_of_neg k I (not_le.mp hi), Submodule.mem_bot] at ha; simp [ha]⟩

/-- Membership in the degree-`n` piece of `associatedGradedModuleObj k I M` for `n : ℕ`. -/
theorem mem_associatedGradedModuleObj_piece_ofNat_iff (n : ℕ)
    (x : AssociatedGradedModule I M) :
    x ∈ (associatedGradedModuleObj k I M).grading.piece (n : ℤ) ↔
      ∃ y : ModuleGradedPiece I M n,
        (DirectSum.of (ModuleGradedPiece I M) n y : AssociatedGradedModule I M) = x :=
  mem_associatedGradedModulePiece_ofNat_iff k I M n x

/-- Membership in the degree-`n` piece of `associatedGradedModuleObj k I M` via `mk`. -/
theorem mem_associatedGradedModuleObj_piece_ofNat_iff_mk (n : ℕ)
    (x : AssociatedGradedModule I M) :
    x ∈ (associatedGradedModuleObj k I M).grading.piece (n : ℤ) ↔
      ∃ m : ↥(adicSubmodule I M n), AssociatedGradedModule.mk I M n m = x := by
  rw [mem_associatedGradedModuleObj_piece_ofNat_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ by obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y; exact ⟨m, hy⟩,
    fun ⟨m, hm⟩ ↦ ⟨Submodule.Quotient.mk m, hm⟩⟩

/-- The underlying set of the degree-`n` piece of `associatedGradedModuleObj k I M` is the range
of the `n`-th summand inclusion. -/
theorem associatedGradedModuleObj_piece_ofNat (n : ℕ) :
    ((associatedGradedModuleObj k I M).grading.piece (n : ℤ) :
      Set (AssociatedGradedModule I M)) =
      Set.range (fun y : ModuleGradedPiece I M n ↦
        (DirectSum.of (ModuleGradedPiece I M) n y : AssociatedGradedModule I M)) := by
  ext x; exact mem_associatedGradedModuleObj_piece_ofNat_iff k I M n x

/-- All negative-degree pieces of `associatedGradedModuleObj k I M` vanish. -/
theorem associatedGradedModuleObj_piece_eq_bot_of_neg {i : ℤ} (hi : i < 0) :
    (associatedGradedModuleObj k I M).grading.piece i = ⊥ :=
  associatedGradedModulePiece_of_neg k I M hi

/-- Every homogeneous class `AssociatedGradedModule.mk I M n x` lies in degree `n`. -/
theorem AssociatedGradedModule.mk_mem_piece {n : ℕ} (x : ↥(adicSubmodule I M n)) :
    AssociatedGradedModule.mk I M n x ∈ (associatedGradedModuleObj k I M).grading.piece (n : ℤ) :=
  (mem_associatedGradedModuleObj_piece_ofNat_iff_mk k I M n _).mpr ⟨x, rfl⟩

/-- `gr_I(M)` is generated as a `gr_I(R)`-module in internal degree `0`. -/
theorem associatedGradedModuleObj_isGeneratedInDegree_zero :
    (associatedGradedModuleObj k I M).grading.IsGeneratedInDegree I.AssociatedGraded 0 := by
  rw [TauCeti.InternalGrading.isGeneratedInDegree_iff]
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | of n y =>
    induction y using Submodule.Quotient.induction_on with | _ y =>
    obtain ⟨m, hm⟩ := y
    change AssociatedGradedModule.mk I M n ⟨m, hm⟩ ∈
      Submodule.span I.AssociatedGraded
        ((associatedGradedModuleObj k I M).grading.piece 0 : Set (AssociatedGradedModule I M))
    refine Submodule.smul_induction_on'
      (p := fun m hm ↦ AssociatedGradedModule.mk I M n ⟨m, hm⟩ ∈
        Submodule.span I.AssociatedGraded
          ((associatedGradedModuleObj k I M).grading.piece 0 : Set (AssociatedGradedModule I M)))
      hm ?_ ?_
    · intro r hr m' _
      have h0 : AssociatedGradedModule.mk I M 0 ⟨m', by simp⟩ ∈
          (associatedGradedModuleObj k I M).grading.piece 0 :=
        AssociatedGradedModule.mk_mem_piece k I M ⟨m', by simp⟩
      have hspan := Submodule.smul_mem
        (Submodule.span I.AssociatedGraded
          ((associatedGradedModuleObj k I M).grading.piece 0 : Set (AssociatedGradedModule I M)))
        (_root_.Ideal.AssociatedGraded.mk I n ⟨r, hr⟩) (Submodule.subset_span h0)
      rw [AssociatedGradedModule.mk_smul_mk, AssociatedGradedModule.mk_congr (add_zero n)] at hspan
      exact hspan
    · intro x₁ hx₁ x₂ hx₂ ih₁ ih₂
      have hadd : (⟨x₁ + x₂, Submodule.add_mem _ hx₁ hx₂⟩ : ↥(adicSubmodule I M n)) =
          ⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩ := rfl
      rw [hadd, map_add]
      exact Submodule.add_mem _ ih₁ ih₂
  | add _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂

end GradedModuleCatObj

open scoped PaperLib.Ideal.AssociatedGraded

/-! ### 4. Functoriality and Structural Isomorphisms -/

section GradedRingMaps

variable (k : Type uk) [CommRing k] {R : Type uR} [CommRing R] [Algebra k R]
variable {S : Type uS} [CommRing S] [Algebra k S] {I : _root_.Ideal R} {J : _root_.Ideal S}

namespace AssociatedGraded

/-- A `k`-algebra map `f : R →ₐ[k] S` with `I ≤ J.comap f` induces `gr_I(R) →ₐ[k] gr_J(S)`. -/
def mapAlgHom (f : R →ₐ[k] S) (h : I ≤ J.comap f.toRingHom) :
    I.AssociatedGraded →ₐ[k] J.AssociatedGraded :=
  { _root_.Ideal.AssociatedGraded.map f.toRingHom h with
    commutes' := fun c ↦ by
      change _root_.Ideal.AssociatedGraded.map f.toRingHom h
          (algebraMap R I.AssociatedGraded (algebraMap k R c)) =
        algebraMap S J.AssociatedGraded (algebraMap k S c)
      rw [_root_.Ideal.AssociatedGraded.map_algebraMap]
      exact congrArg (algebraMap S J.AssociatedGraded) (f.commutes c) }

/-- The underlying ring homomorphism of `mapAlgHom` is `AssociatedGraded.map`. -/
theorem mapAlgHom_toRingHom (f : R →ₐ[k] S) (h : I ≤ J.comap f.toRingHom) :
    (mapAlgHom k f h).toRingHom = _root_.Ideal.AssociatedGraded.map f.toRingHom h := by
  ext; rfl

/-- `mapAlgHom` acts as `AssociatedGraded.map`. -/
@[simp]
theorem mapAlgHom_apply (f : R →ₐ[k] S) (h : I ≤ J.comap f.toRingHom) (a : I.AssociatedGraded) :
    mapAlgHom k f h a = _root_.Ideal.AssociatedGraded.map f.toRingHom h a := by
  rfl

/-- Evaluation of `mapAlgHom` on homogeneous classes `AssociatedGraded.mk`. -/
theorem mapAlgHom_mk (f : R →ₐ[k] S) (h : I ≤ J.comap f.toRingHom) {n : ℕ} (x : ↥(I ^ n)) :
    mapAlgHom k f h (_root_.Ideal.AssociatedGraded.mk I n x) =
      _root_.Ideal.AssociatedGraded.mk J n
        ⟨f x, _root_.Ideal.map_mem_pow_of_le_comap f.toRingHom h x.2⟩ :=
  _root_.Ideal.AssociatedGraded.map_mk f.toRingHom h x

/-- `mapAlgHom` preserves homogeneous pieces in every degree `i : ℤ`. -/
theorem mapAlgHom_mem_piece (f : R →ₐ[k] S) (h : I ≤ J.comap f.toRingHom) ⦃i : ℤ⦄
    ⦃a : I.AssociatedGraded⦄ (ha : a ∈ associatedGradedPiece k I i) :
    mapAlgHom k f h a ∈ associatedGradedPiece k J i := by
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    obtain ⟨y, rfl⟩ := (mem_associatedGradedPiece_ofNat_iff k I n a).mp ha
    induction y using Submodule.Quotient.induction_on with | _ x =>
    rw [← _root_.Ideal.AssociatedGraded.mk_apply, mapAlgHom_mk]
    exact mk_mem_associatedGradedPiece k J _
  · rw [associatedGradedPiece_of_neg k I (not_le.mp hi), Submodule.mem_bot] at ha
    rw [ha, map_zero]; exact Submodule.zero_mem _

/-- If `e : R ≃ₐ[k] S` maps `I` onto `J`, then `J ≤ I.comap e.symm.toRingHom`. -/
theorem symm_le_comap_of_map_eq (e : R ≃ₐ[k] S) (h : I.map e.toRingHom = J) :
    J ≤ I.comap e.symm.toRingHom := by
  have hinv : J.map e.symm.toRingHom = I := by
    rw [← h, _root_.Ideal.map_map]
    have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id R :=
      RingHom.ext fun x ↦ e.symm_apply_apply x
    rw [hcomp, _root_.Ideal.map_id]
  exact hinv ▸ _root_.Ideal.le_comap_map

/-- A `k`-algebra equivalence `e : R ≃ₐ[k] S` carrying `I` onto `J` induces
`gr_I(R) ≃ₐ[k] gr_J(S)`. -/
def mapAlgEquiv (e : R ≃ₐ[k] S) (h : I.map e.toRingHom = J) :
    I.AssociatedGraded ≃ₐ[k] J.AssociatedGraded :=
  have hle : I ≤ J.comap e.toRingHom := h ▸ _root_.Ideal.le_comap_map
  have hsymm : J ≤ I.comap e.symm.toRingHom := symm_le_comap_of_map_eq k e h
  AlgEquiv.ofAlgHom (mapAlgHom k e.toAlgHom hle) (mapAlgHom k e.symm.toAlgHom hsymm)
    (AlgHom.toRingHom_injective <| _root_.Ideal.AssociatedGraded.ringHom_ext fun n x ↦ by
      simp only [AlgHom.coe_toRingHom, AlgHom.comp_apply, AlgHom.id_apply]
      erw [_root_.Ideal.AssociatedGraded.map_mk, _root_.Ideal.AssociatedGraded.map_mk]
      exact congrArg (_root_.Ideal.AssociatedGraded.mk J n) (Subtype.ext (e.apply_symm_apply x)))
    (AlgHom.toRingHom_injective <| _root_.Ideal.AssociatedGraded.ringHom_ext fun n x ↦ by
      simp only [AlgHom.coe_toRingHom, AlgHom.comp_apply, AlgHom.id_apply]
      erw [_root_.Ideal.AssociatedGraded.map_mk, _root_.Ideal.AssociatedGraded.map_mk]
      exact congrArg (_root_.Ideal.AssociatedGraded.mk I n) (Subtype.ext (e.symm_apply_apply x)))

/-- Forward action of `mapAlgEquiv`. -/
@[simp]
theorem mapAlgEquiv_apply (e : R ≃ₐ[k] S) (h : I.map e.toRingHom = J) (a : I.AssociatedGraded) :
    mapAlgEquiv k e h a = mapAlgHom k e.toAlgHom (h ▸ _root_.Ideal.le_comap_map) a := by
  rfl

/-- Inverse action of `mapAlgEquiv`. -/
@[simp]
theorem mapAlgEquiv_symm_apply (e : R ≃ₐ[k] S) (h : I.map e.toRingHom = J)
    (b : J.AssociatedGraded) :
    (mapAlgEquiv k e h).symm b =
      mapAlgHom k e.symm.toAlgHom (symm_le_comap_of_map_eq k e h) b := by
  rfl

/-- `mapAlgEquiv` preserves and reflects homogeneous pieces in every degree `i : ℤ`. -/
theorem mapAlgEquiv_mem_piece_iff (e : R ≃ₐ[k] S) (h : I.map e.toRingHom = J) (i : ℤ)
    (a : I.AssociatedGraded) :
    mapAlgEquiv k e h a ∈ associatedGradedPiece k J i ↔ a ∈ associatedGradedPiece k I i :=
  ⟨fun ha ↦ by
    have := mapAlgHom_mem_piece k e.symm.toAlgHom (symm_le_comap_of_map_eq k e h) ha
    rwa [← mapAlgEquiv_symm_apply, AlgEquiv.symm_apply_apply] at this,
   fun ha ↦ mapAlgHom_mem_piece k e.toAlgHom (h ▸ _root_.Ideal.le_comap_map) ha⟩

end AssociatedGraded

end GradedRingMaps

namespace AssociatedGradedModule

section Functoriality

variable {R : Type uR} [CommRing R] (I : _root_.Ideal R)
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {N : Type uN} [AddCommGroup N] [Module R N]
variable {P : Type uP} [AddCommGroup P] [Module R P]

private def mapPiece (f : M →ₗ[R] N) (n : ℕ) :
    ModuleGradedPiece I M n →ₗ[R] ModuleGradedPiece I N n :=
  Submodule.liftQ _
    ((Submodule.mkQ _).comp (f.restrict (p := adicSubmodule I M n) (q := adicSubmodule I N n)
      fun _ hx ↦ map_mem_adicSubmodule I f hx))
    (fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        moduleGradedPiece_mk_eq_zero_iff]
      rw [Submodule.mem_comap, Submodule.subtype_apply] at hx
      exact map_mem_adicSubmodule I f hx)

private theorem mapPiece_mk (f : M →ₗ[R] N) (n : ℕ) (x : ↥(adicSubmodule I M n)) :
    mapPiece I f n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨f x, map_mem_adicSubmodule I f x.2⟩ :=
  rfl

/-- The `gr_I(R)`-linear map `gr_I(M) →ₗ[gr_I(R)] gr_I(N)` induced by `f : M →ₗ[R] N`. -/
def mapLinearMap (f : M →ₗ[R] N) :
    AssociatedGradedModule I M →ₗ[I.AssociatedGraded] AssociatedGradedModule I N :=
  let φ : AssociatedGradedModule I M →+ AssociatedGradedModule I N :=
    DirectSum.toAddMonoid fun n ↦
      (DirectSum.of (ModuleGradedPiece I N) n).comp (mapPiece I f n).toAddMonoidHom
  { toFun := φ
    map_add' := φ.map_add
    map_smul' := smul_compat_of_mk φ fun i j r m ↦ by
      rw [mk_apply, mk_apply]
      dsimp only [φ]
      rw [DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of]
      change mk I N (i + j) _ = _root_.Ideal.AssociatedGraded.mk I i r • mk I N j _
      rw [mk_smul_mk]
      exact congrArg (mk I N (i + j)) (Subtype.ext (f.map_smul (r : R) (m : M))) }

/-- Evaluation of `mapLinearMap I f` on homogeneous classes `mk`. -/
@[simp]
theorem mapLinearMap_mk (f : M →ₗ[R] N) {n : ℕ} (x : ↥(adicSubmodule I M n)) :
    mapLinearMap I f (mk I M n x) = mk I N n ⟨f x, map_mem_adicSubmodule I f x.2⟩ := by
  rw [mk_apply, mapLinearMap]; exact DirectSum.toAddMonoid_of _ n _

private theorem mapLinearMap_apply_degree (f : M →ₗ[R] N) (x : AssociatedGradedModule I M)
    (n : ℕ) : mapLinearMap I f x n = mapPiece I f n (x n) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m y =>
    have hof : mapLinearMap I f (DirectSum.of (ModuleGradedPiece I M) m y) =
        DirectSum.of (ModuleGradedPiece I N) m (mapPiece I f m y) :=
      DirectSum.toAddMonoid_of _ m y
    rw [hof]
    by_cases h : m = n
    · subst h; simp
    · rw [DirectSum.of_eq_of_ne m n _ (Ne.symm h), DirectSum.of_eq_of_ne m n _ (Ne.symm h),
        map_zero]
  | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

/-- `mapLinearMap` sends the identity linear map to the identity. -/
theorem mapLinearMap_id : mapLinearMap I (LinearMap.id : M →ₗ[R] M) = LinearMap.id :=
  linearMap_ext fun _ _ ↦ by simp

/-- `mapLinearMap` sends the zero linear map to zero. -/
theorem mapLinearMap_zero : mapLinearMap I (0 : M →ₗ[R] N) = 0 :=
  linearMap_ext fun _ _ ↦ by rw [mapLinearMap_mk]; simp [mk_eq_zero_iff]

/-- `mapLinearMap` preserves composition. -/
theorem mapLinearMap_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    mapLinearMap I (g ∘ₗ f) = mapLinearMap I g ∘ₗ mapLinearMap I f :=
  linearMap_ext fun _ _ ↦ by simp

end Functoriality

section GradedMap

variable (k : Type uk) [CommRing k] {R : Type uR} [CommRing R] [Algebra k R] (I : _root_.Ideal R)
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {N : Type uM} [AddCommGroup N] [Module R N]
variable {P : Type uM} [AddCommGroup P] [Module R P]

/-- The graded morphism `gr_I(M) ⟶ gr_I(N)` in `GradedModuleCat` induced by `f : M →ₗ[R] N`. -/
def map (f : M →ₗ[R] N) :
    associatedGradedModuleObj k I M ⟶ associatedGradedModuleObj k I N :=
  TauCeti.GradedModuleCat.ofHom (mapLinearMap I f) <|
    TauCeti.LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
      rw [add_zero]
      by_cases hp : 0 ≤ p
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
        obtain ⟨m, rfl⟩ := (mem_associatedGradedModuleObj_piece_ofNat_iff_mk k I M n x).mp hx
        rw [mapLinearMap_mk]; exact mk_mem_piece k I N _
      · rw [associatedGradedModuleObj_piece_eq_bot_of_neg k I M (not_le.mp hp),
          Submodule.mem_bot] at hx
        rw [hx, map_zero]; exact Submodule.zero_mem _

/-- The underlying `gr_I(R)`-linear map of `map k I f` is `mapLinearMap I f`. -/
@[simp]
theorem map_hom (f : M →ₗ[R] N) : (map k I f).hom = mapLinearMap I f := by rfl

/-- Evaluation of `(map k I f).hom` on homogeneous classes `mk`. -/
theorem map_mk (f : M →ₗ[R] N) {n : ℕ} (x : ↥(adicSubmodule I M n)) :
    (map k I f).hom (mk I M n x) = mk I N n ⟨f x, map_mem_adicSubmodule I f x.2⟩ :=
  mapLinearMap_mk I f x

/-- `map` preserves identity morphisms. -/
@[simp]
theorem map_id :
    map k I (LinearMap.id : M →ₗ[R] M) = 𝟙 (associatedGradedModuleObj k I M) :=
  TauCeti.GradedModuleCat.hom_ext (mapLinearMap_id I)

/-- `map` preserves zero morphisms. -/
@[simp]
theorem map_zero_linearMap : map k I (0 : M →ₗ[R] N) = 0 :=
  TauCeti.GradedModuleCat.hom_ext (mapLinearMap_zero I)

/-- `map` preserves composition of `R`-linear maps. -/
theorem map_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    map k I (g ∘ₗ f) = map k I f ≫ map k I g :=
  TauCeti.GradedModuleCat.hom_ext (mapLinearMap_comp I g f)

/-- An `R`-linear equivalence `M ≃ₗ[R] N` induces a graded isomorphism `gr_I(M) ≅ gr_I(N)`. -/
def mapIso (e : M ≃ₗ[R] N) :
    associatedGradedModuleObj k I M ≅ associatedGradedModuleObj k I N where
  hom := map k I e.toLinearMap
  inv := map k I e.symm.toLinearMap
  hom_inv_id := by rw [← map_comp]; simp
  inv_hom_id := by rw [← map_comp]; simp

/-- Forward morphism of `mapIso`. -/
@[simp]
theorem mapIso_hom (e : M ≃ₗ[R] N) : (mapIso k I e).hom = map k I e.toLinearMap := by rfl

/-- Inverse morphism of `mapIso`. -/
@[simp]
theorem mapIso_inv (e : M ≃ₗ[R] N) : (mapIso k I e).inv = map k I e.symm.toLinearMap := by rfl

end GradedMap

section RegularIso

variable (k : Type uk) [CommRing k] {R : Type uR} [CommRing R] [Algebra k R] (I : _root_.Ideal R)

private def regularLinearEquiv (I : _root_.Ideal R) :
    AssociatedGradedModule I R ≃ₗ[I.AssociatedGraded] I.AssociatedGraded :=
  let pf (n : ℕ) : ModuleGradedPiece I R n →ₗ[R] I.GradedPiece n :=
    Submodule.liftQ _
      ((Submodule.mkQ _).comp (LinearEquiv.ofEq _ _ (adicSubmodule_self I n)).toLinearMap)
      (fun x hx ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          _root_.Ideal.gradedPiece_mk_eq_zero_iff]
        rw [Submodule.mem_comap, Submodule.subtype_apply, adicSubmodule_self] at hx
        exact hx)
  let pi (n : ℕ) : I.GradedPiece n →ₗ[R] ModuleGradedPiece I R n :=
    Submodule.liftQ _
      ((Submodule.mkQ _).comp (LinearEquiv.ofEq _ _ (adicSubmodule_self I n)).symm.toLinearMap)
      (fun x hx ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          moduleGradedPiece_mk_eq_zero_iff, adicSubmodule_self]
        rw [Submodule.mem_comap, Submodule.subtype_apply] at hx
        exact hx)
  let fwd : AssociatedGradedModule I R →+ I.AssociatedGraded :=
    DirectSum.toAddMonoid fun n ↦ (DirectSum.of I.GradedPiece n).comp (pf n).toAddMonoidHom
  let inv : I.AssociatedGraded →+ AssociatedGradedModule I R :=
    DirectSum.toAddMonoid fun n ↦
      (DirectSum.of (ModuleGradedPiece I R) n).comp (pi n).toAddMonoidHom
  have hfwd : ∀ n (x : ↥(adicSubmodule I R n)),
      fwd (mk I R n x) =
        _root_.Ideal.AssociatedGraded.mk I n ⟨(x : R), (adicSubmodule_self I n) ▸ x.2⟩ :=
    fun n x ↦ by
      rw [mk_apply, _root_.Ideal.AssociatedGraded.mk_apply]; exact DirectSum.toAddMonoid_of _ n _
  have hinv : ∀ n (x : ↥(I ^ n)),
      inv (_root_.Ideal.AssociatedGraded.mk I n x) =
        mk I R n ⟨(x : R), (adicSubmodule_self I n).symm ▸ x.2⟩ :=
    fun n x ↦ by
      rw [_root_.Ideal.AssociatedGraded.mk_apply, mk_apply]; exact DirectSum.toAddMonoid_of _ n _
  have hli : inv.comp fwd = AddMonoidHom.id _ :=
    addMonoidHom_ext fun n x ↦ by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, hfwd, hinv]
  have hri : fwd.comp inv = AddMonoidHom.id _ :=
    DirectSum.addHom_ext fun n y ↦ by
      induction y using Submodule.Quotient.induction_on with | _ x =>
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
      rw [← _root_.Ideal.AssociatedGraded.mk_apply, hinv, hfwd]
  { toFun := fwd
    invFun := inv
    left_inv := fun x ↦ DFunLike.congr_fun hli x
    right_inv := fun x ↦ DFunLike.congr_fun hri x
    map_add' := fwd.map_add
    map_smul' := smul_compat_of_mk fwd fun i j r m ↦ by
      rw [hfwd, hfwd]
      change _root_.Ideal.AssociatedGraded.mk I (i + j) _ =
        _root_.Ideal.AssociatedGraded.mk I i r * _root_.Ideal.AssociatedGraded.mk I j _
      rw [_root_.Ideal.AssociatedGraded.mk_mul_mk]
      exact congrArg (_root_.Ideal.AssociatedGraded.mk I (i + j)) (Subtype.ext rfl) }

private theorem regularLinearEquiv_mk (I : _root_.Ideal R) {n : ℕ}
    (x : ↥(adicSubmodule I R n)) :
    regularLinearEquiv I (mk I R n x) =
      _root_.Ideal.AssociatedGraded.mk I n ⟨(x : R), (adicSubmodule_self I n) ▸ x.2⟩ := by
  rw [mk_apply, _root_.Ideal.AssociatedGraded.mk_apply, regularLinearEquiv]
  exact DirectSum.toAddMonoid_of _ n _

private theorem regularLinearEquiv_symm_mk (I : _root_.Ideal R) {n : ℕ} (x : ↥(I ^ n)) :
    (regularLinearEquiv I).symm (_root_.Ideal.AssociatedGraded.mk I n x) =
      mk I R n ⟨(x : R), (adicSubmodule_self I n).symm ▸ x.2⟩ := by
  rw [_root_.Ideal.AssociatedGraded.mk_apply, mk_apply, regularLinearEquiv]
  exact DirectSum.toAddMonoid_of _ n _

/-- Canonical graded isomorphism `gr_I(R) ≅ gr_I(R)` identifying the associated graded module of
`R` over itself with the regular graded module of `Ideal.AssociatedGraded I`. -/
def regularIso :
    associatedGradedModuleObj k I R ≅
      TauCeti.GradedModuleCat.regular (𝒜 := associatedGradedPiece k I) :=
  TauCeti.GradedModuleCat.isoMk (regularLinearEquiv I) fun p x ↦ by
    have hreg : (TauCeti.GradedModuleCat.regular
        (𝒜 := associatedGradedPiece k I)).grading.piece p = associatedGradedPiece k I p :=
      congrFun (TauCeti.InternalGrading.ofDecomposition_piece (associatedGradedPiece k I)) p
    rw [hreg]
    by_cases hp : 0 ≤ p
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
      rw [mem_associatedGradedModuleObj_piece_ofNat_iff_mk, mem_associatedGradedPiece_ofNat_iff]
      constructor
      · rintro ⟨m, rfl⟩
        exact ⟨Submodule.Quotient.mk ⟨(m : R), (adicSubmodule_self I n) ▸ m.2⟩, by
          rw [← _root_.Ideal.AssociatedGraded.mk_apply, regularLinearEquiv_mk]⟩
      · rintro ⟨y, hy⟩
        induction y using Submodule.Quotient.induction_on with | _ r =>
        refine ⟨⟨(r : R), (adicSubmodule_self I n).symm ▸ r.2⟩,
          (regularLinearEquiv I).injective ?_⟩
        rw [regularLinearEquiv_mk, _root_.Ideal.AssociatedGraded.mk_apply, hy]
    · have h1 := associatedGradedModuleObj_piece_eq_bot_of_neg k I R (not_le.mp hp)
      have h2 := associatedGradedPiece_of_neg k I (not_le.mp hp)
      rw [h1, h2, Submodule.mem_bot, Submodule.mem_bot,
        map_eq_zero_iff _ (regularLinearEquiv I).injective]

/-- Action of `regularIso` on homogeneous classes `mk`. -/
@[simp]
theorem regularIso_hom_mk {n : ℕ} (x : ↥(adicSubmodule I R n)) :
    (regularIso k I).hom.hom (mk I R n x) =
      _root_.Ideal.AssociatedGraded.mk I n ⟨(x : R), (adicSubmodule_self I n) ▸ x.2⟩ :=
  regularLinearEquiv_mk I x

/-- Action of `(regularIso k I).inv` on homogeneous classes `AssociatedGraded.mk`. -/
@[simp]
theorem regularIso_inv_mk {n : ℕ} (x : ↥(I ^ n)) :
    (regularIso k I).inv.hom (_root_.Ideal.AssociatedGraded.mk I n x) =
      mk I R n ⟨(x : R), (adicSubmodule_self I n).symm ▸ x.2⟩ :=
  regularLinearEquiv_symm_mk I x

end RegularIso

section ShiftObjIso

variable (k : Type uk) [CommRing k] {R : Type uR} [CommRing R] [Algebra k R] (I : _root_.Ideal R)

/-- Shifting an already-graded `R`-module does not alter its underlying `R`-module and hence
induces a canonical graded isomorphism `gr_I(M{d}) ≅ gr_I(M)`. -/
@[expose]
def shiftObjIso {k₀ : Type uk₀} [CommRing k₀] [Algebra k₀ R] {ℛ : ℤ → Submodule k₀ R}
    (M : TauCeti.GradedModuleCat.{uM} ℛ) (d : ℤ) :
    associatedGradedModuleObj k I (M.shiftObj d) ≅ associatedGradedModuleObj k I M :=
  Iso.refl _

/-- Forward morphism of `shiftObjIso` is the identity. -/
@[simp]
theorem shiftObjIso_hom {k₀ : Type uk₀} [CommRing k₀] [Algebra k₀ R] {ℛ : ℤ → Submodule k₀ R}
    (M : TauCeti.GradedModuleCat.{uM} ℛ) (d : ℤ) : (shiftObjIso k I M d).hom = 𝟙 _ := rfl

/-- Inverse morphism of `shiftObjIso` is the identity. -/
@[simp]
theorem shiftObjIso_inv {k₀ : Type uk₀} [CommRing k₀] [Algebra k₀ R] {ℛ : ℤ → Submodule k₀ R}
    (M : TauCeti.GradedModuleCat.{uM} ℛ) (d : ℤ) : (shiftObjIso k I M d).inv = 𝟙 _ := rfl

end ShiftObjIso

section DirectSumIso

variable {R : Type uR} [CommRing R] (I : _root_.Ideal R)
variable {α : Type w} (M : α → Type uM) [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)]

/-- An element of a direct sum lies in `I ^ n • ⊤` iff each coordinate lies in `I ^ n • ⊤`. -/
theorem mem_adicSubmodule_directSum_iff (n : ℕ) (x : ⨁ a, M a) :
    x ∈ adicSubmodule I (⨁ a, M a) n ↔ ∀ a, x a ∈ adicSubmodule I (M a) n := by
  classical
  constructor
  · intro hx a; exact map_mem_adicSubmodule I (DirectSum.component R α M a) hx
  · intro hx
    rw [← DirectSum.sum_support_of x]
    exact Submodule.sum_mem _ fun a _ ↦ map_mem_adicSubmodule I (DirectSum.lof R α M a) (hx a)

private def directSumPreFwdFun [DecidableEq α] (n : ℕ)
    (y : ↥(adicSubmodule I (⨁ a, M a) n)) : ⨁ a, AssociatedGradedModule I (M a) :=
  let _ : ∀ a, DecidableEq (M a) := fun _ ↦ Classical.decEq _
  ∑ a ∈ y.1.support, DirectSum.of (fun a ↦ AssociatedGradedModule I (M a)) a
    (mk I (M a) n ⟨y.1 a, (mem_adicSubmodule_directSum_iff I M n y.1).mp y.2 a⟩)

private theorem directSumPreFwdFun_apply [DecidableEq α] (n : ℕ)
    (y : ↥(adicSubmodule I (⨁ a, M a) n)) (a : α) :
    directSumPreFwdFun I M n y a =
      mk I (M a) n ⟨y.1 a, (mem_adicSubmodule_directSum_iff I M n y.1).mp y.2 a⟩ := by
  let _ : ∀ a, DecidableEq (M a) := fun _ ↦ Classical.decEq _
  dsimp only [directSumPreFwdFun]; rw [DirectSum.sum_apply]
  by_cases ha : a ∈ y.1.support
  · rw [Finset.sum_eq_single a]
    · exact DirectSum.of_eq_same _ _
    · intro b _ hba; exact DirectSum.of_eq_of_ne b a _ (Ne.symm hba)
    · intro h; exact (h ha).elim
  · have h0 : y.1 a = 0 := DFinsupp.notMem_support_iff.mp ha
    rw [Finset.sum_eq_zero fun b hb ↦
      DirectSum.of_eq_of_ne b a _ (ne_of_mem_of_not_mem hb ha).symm]
    symm; exact (mk_eq_zero_iff _).mpr (by simp [h0])

private def directSumFwdAdd [DecidableEq α] :
    AssociatedGradedModule I (⨁ a, M a) →+ ⨁ a, AssociatedGradedModule I (M a) :=
  DirectSum.toAddMonoid fun n ↦
    QuotientAddGroup.lift _
      ({ toFun := directSumPreFwdFun I M n
         map_zero' := DFinsupp.ext fun a ↦ by
           rw [directSumPreFwdFun_apply, DirectSum.zero_apply, mk_eq_zero_iff]; simp
         map_add' := fun x y ↦ DFinsupp.ext fun a ↦ by
           rw [DirectSum.add_apply, directSumPreFwdFun_apply, directSumPreFwdFun_apply,
             directSumPreFwdFun_apply, ← map_add]; rfl } :
        ↥(adicSubmodule I (⨁ a, M a) n) →+ ⨁ a, AssociatedGradedModule I (M a))
      (fun y hy ↦ DFinsupp.ext fun a ↦ by
        rw [AddMonoidHom.coe_mk, ZeroHom.coe_mk, directSumPreFwdFun_apply, DirectSum.zero_apply,
          mk_eq_zero_iff]
        exact (mem_adicSubmodule_directSum_iff I M (n + 1) y.1).mp hy a)

private theorem directSumFwdAdd_apply [DecidableEq α] (x : AssociatedGradedModule I (⨁ a, M a))
    (a : α) :
    directSumFwdAdd I M x a = mapLinearMap I (DirectSum.component R α M a) x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n y =>
    induction y using Submodule.Quotient.induction_on with | _ m =>
    rw [← mk_apply, mapLinearMap_mk]
    have hof : directSumFwdAdd I M (mk I (⨁ b, M b) n m) = directSumPreFwdFun I M n m := by
      rw [mk_apply, directSumFwdAdd]; exact DirectSum.toAddMonoid_of _ n _
    rw [hof]; exact directSumPreFwdFun_apply I M n m a
  | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

private def directSumLinearEquiv [DecidableEq α] :
    AssociatedGradedModule I (⨁ a, M a) ≃ₗ[I.AssociatedGraded]
      ⨁ a, AssociatedGradedModule I (M a) :=
  let fwd : AssociatedGradedModule I (⨁ a, M a) →ₗ[I.AssociatedGraded]
      ⨁ a, AssociatedGradedModule I (M a) :=
    { toFun := directSumFwdAdd I M
      map_add' := (directSumFwdAdd I M).map_add
      map_smul' := fun r x ↦ DFinsupp.ext fun a ↦ by
        rw [RingHom.id_apply, DirectSum.smul_apply, directSumFwdAdd_apply, directSumFwdAdd_apply,
          map_smul] }
  let inv : (⨁ a, AssociatedGradedModule I (M a)) →ₗ[I.AssociatedGraded]
      AssociatedGradedModule I (⨁ a, M a) :=
    DirectSum.toModule I.AssociatedGraded α (AssociatedGradedModule I (⨁ a, M a))
      fun a ↦ mapLinearMap I (DirectSum.lof R α M a)
  have hli : inv.comp fwd = LinearMap.id :=
    linearMap_ext fun n y ↦ by
      classical
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      have hy : y = ∑ a ∈ y.1.support, (⟨DirectSum.lof R α M a (y.1 a),
          map_mem_adicSubmodule I (DirectSum.lof R α M a)
            ((mem_adicSubmodule_directSum_iff I M n y.1).mp y.2 a)⟩ :
          ↥(adicSubmodule I (⨁ b, M b) n)) :=
        Subtype.ext (by simp [DirectSum.lof_eq_of, DirectSum.sum_support_of])
      conv_rhs => rw [hy]
      rw [map_sum]
      have hof : fwd (mk I (⨁ b, M b) n y) = directSumPreFwdFun I M n y := by
        change directSumFwdAdd I M (mk I (⨁ b, M b) n y) = _
        rw [mk_apply, directSumFwdAdd]; exact DirectSum.toAddMonoid_of _ n _
      rw [hof]; dsimp only [directSumPreFwdFun]; rw [map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change inv (DirectSum.of (fun b ↦ AssociatedGradedModule I (M b)) a _) = _
      dsimp only [inv]
      rw [← DirectSum.lof_eq_of I.AssociatedGraded, DirectSum.toModule_lof, mapLinearMap_mk]
  have hri : fwd.comp inv = LinearMap.id :=
    DirectSum.linearMap_ext I.AssociatedGraded fun b ↦ linearMap_ext fun n m ↦
      DFinsupp.ext fun a ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lof_eq_of]
        change directSumFwdAdd I M (inv (DirectSum.of _ b (mk I (M b) n m))) a = _
        rw [directSumFwdAdd_apply]; dsimp only [inv]
        rw [← DirectSum.lof_eq_of I.AssociatedGraded, DirectSum.toModule_lof,
          ← LinearMap.comp_apply, ← mapLinearMap_comp, mapLinearMap_mk]
        by_cases h : b = a
        · subst h; simp [DirectSum.lof_eq_of]
        · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne b a _ (Ne.symm h), mk_eq_zero_iff]
          change (DirectSum.of M b (m : M b)) a ∈ adicSubmodule I (M a) (n + 1)
          rw [DirectSum.of_eq_of_ne b a _ (Ne.symm h)]
          exact Submodule.zero_mem _
  LinearEquiv.ofLinearMap fwd inv hri hli

/-- `gr_I(-)` commutes with arbitrary direct sums in `GradedModuleCat`. -/
def directSumIso (k : Type uk) [CommRing k] [Algebra k R] :
    associatedGradedModuleObj k I (⨁ a, M a) ≅
      TauCeti.GradedModuleCat.directSumObj (fun a ↦ associatedGradedModuleObj k I (M a)) := by
  classical
  refine TauCeti.GradedModuleCat.isoMk (directSumLinearEquiv I M) fun p x ↦ ?_
  change x ∈ (associatedGradedModuleObj k I (⨁ a, M a)).grading.piece p ↔
    directSumLinearEquiv I M x ∈
      (TauCeti.GradedModuleCat.directSumObj
        (fun a ↦ associatedGradedModuleObj k I (M a))).grading.piece p
  rw [TauCeti.InternalGrading.directSum_piece, TauCeti.InternalGrading.mem_directSumPiece_iff]
  by_cases hp : 0 ≤ p
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    constructor
    · intro hx a
      obtain ⟨y, rfl⟩ := (mem_associatedGradedModuleObj_piece_ofNat_iff_mk k I _ n x).mp hx
      change directSumFwdAdd I M (mk I _ n y) a ∈ _
      rw [directSumFwdAdd_apply, mapLinearMap_mk]; exact mk_mem_piece k I (M a) _
    · intro hx
      set z := directSumLinearEquiv I M x
      have hx_eq : x = (directSumLinearEquiv I M).symm z :=
        ((directSumLinearEquiv I M).symm_apply_apply x).symm
      rw [hx_eq, ← DirectSum.sum_support_of z, map_sum]
      refine Submodule.sum_mem _ fun a _ ↦ ?_
      obtain ⟨m, hm⟩ := (mem_associatedGradedModuleObj_piece_ofNat_iff_mk k I (M a) n (z a)).mp
        (hx a)
      rw [← hm]
      change DirectSum.toModule I.AssociatedGraded α _ _ (DirectSum.of _ a _) ∈ _
      rw [← DirectSum.lof_eq_of I.AssociatedGraded, DirectSum.toModule_lof, mapLinearMap_mk]
      exact mk_mem_piece k I _ _
  · have h1 := associatedGradedModuleObj_piece_eq_bot_of_neg k I (⨁ a, M a) (not_le.mp hp)
    rw [h1, Submodule.mem_bot]
    constructor
    · rintro rfl a; rw [map_zero, DirectSum.zero_apply]; exact Submodule.zero_mem _
    · intro hx
      refine (directSumLinearEquiv I M).injective ?_
      rw [map_zero]
      exact DFinsupp.ext fun a ↦ by
        have hbot := associatedGradedModuleObj_piece_eq_bot_of_neg k I (M a) (not_le.mp hp)
        have hxa := hx a; rw [hbot, Submodule.mem_bot] at hxa; exact hxa

/-- Coordinatewise action of `directSumIso` on homogeneous classes `mk`. -/
@[simp]
theorem directSumIso_hom_mk_apply (k : Type uk) [CommRing k] [Algebra k R]
    {n : ℕ} (y : ↥(adicSubmodule I (⨁ a, M a) n)) (a : α) :
    (directSumIso I M k).hom.hom (mk I (⨁ b, M b) n y) a =
      mk I (M a) n ⟨y.1 a, (mem_adicSubmodule_directSum_iff I M n y.1).mp y.2 a⟩ := by
  classical
  change directSumFwdAdd I M (mk I (⨁ b, M b) n y) a = _
  rw [directSumFwdAdd_apply, mapLinearMap_mk]; rfl

/-- Action of `(directSumIso I M k).inv` on summands `DirectSum.of`. -/
@[simp]
theorem directSumIso_inv_of (k : Type uk) [CommRing k] [Algebra k R] [inst : DecidableEq α]
    (a : α) (x : AssociatedGradedModule I (M a)) :
    (directSumIso I M k).inv.hom
        (DirectSum.of (fun b ↦ AssociatedGradedModule I (M b)) a x) =
      mapLinearMap I (DirectSum.lof R α M a) x := by
  have hdec : inst = Classical.decEq α := Subsingleton.elim _ _
  subst hdec
  let _ : DecidableEq α := Classical.decEq α
  change DirectSum.toModule I.AssociatedGraded α (AssociatedGradedModule I (⨁ b, M b))
      (fun b ↦ mapLinearMap I (DirectSum.lof R α M b))
      (DirectSum.of (fun b ↦ AssociatedGradedModule I (M b)) a x) = _
  rw [← DirectSum.lof_eq_of I.AssociatedGraded, DirectSum.toModule_lof]

end DirectSumIso

section RestrictScalarsIso

variable (k : Type uk) [CommRing k] {S : Type uS} [CommRing S] [Algebra k S]
variable {A : Type uA} [CommRing A] [Algebra k A] {I : _root_.Ideal S} {J : _root_.Ideal A}

/-- When `I.map f = J`, the `I`-adic and `J`-adic filtrations on an `A`-module `C` coincide as
sets under scalar restriction along `f : S →ₐ[k] A`. -/
theorem mem_adicSubmodule_compHom_iff (f : S →ₐ[k] A) (h : I.map f.toRingHom = J)
    (C : Type uM) [AddCommGroup C] [Module A C] (n : ℕ) (c : C) :
    let _ : Module S C := Module.compHom C f.toRingHom
    c ∈ adicSubmodule I C n ↔ c ∈ adicSubmodule J C n := by
  let _ : Module S C := Module.compHom C f.toRingHom
  have hpow : (I ^ n).map f.toRingHom = J ^ n := by rw [_root_.Ideal.map_pow, h]
  constructor
  · intro hc
    refine Submodule.smul_induction_on hc ?_ fun _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂
    intro s hs m _
    exact Submodule.smul_mem_smul (hpow ▸ _root_.Ideal.mem_map_of_mem f.toRingHom hs) trivial
  · intro hc
    refine Submodule.smul_induction_on hc ?_ fun _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂
    intro r hr m _
    rw [← hpow, _root_.Ideal.map] at hr
    suffices ∀ m : C, r • m ∈ adicSubmodule I C n from this m
    refine Submodule.span_induction (p := fun r _ ↦ ∀ m : C, r • m ∈ adicSubmodule I C n) ?_ ?_ ?_
      ?_ hr
    · rintro _ ⟨s, hs, rfl⟩ m
      exact Submodule.smul_mem_smul (M := C) hs (Submodule.mem_top (x := m))
    · intro m; simp
    · intro r₁ r₂ _ _ ih₁ ih₂ m; rw [add_smul]; exact Submodule.add_mem _ (ih₁ m) (ih₂ m)
    · intro a r _ ih m; rw [smul_eq_mul, mul_comm, mul_smul]; exact ih (a • m)

/-- For `f : S →ₐ[k] A` with `I.map f = J` and an `A`-module `C`, restricting scalars commutes
with taking associated graded modules:
`gr_I(C_S) ≅ (restrictScalars (gr(f))).obj (gr_J(C))`. -/
def restrictScalarsIso (f : S →ₐ[k] A) (h : I.map f.toRingHom = J)
    (C : Type uM) [AddCommGroup C] [Module A C] :
    let _ : Module S C := Module.compHom C f.toRingHom
    associatedGradedModuleObj k I C ≅
      (TauCeti.GradedModuleCat.restrictScalars
        (AssociatedGraded.mapAlgHom k f (h ▸ _root_.Ideal.le_comap_map))
        (AssociatedGraded.mapAlgHom_mem_piece k f (h ▸ _root_.Ideal.le_comap_map))).obj
        (associatedGradedModuleObj k J C) := by
  let _ : Module S C := Module.compHom C f.toRingHom
  have hle : I ≤ J.comap f.toRingHom := h ▸ _root_.Ideal.le_comap_map
  have hiff : ∀ n c, c ∈ adicSubmodule I C n ↔ c ∈ adicSubmodule J C n :=
    mem_adicSubmodule_compHom_iff k f h C
  let pieceFwd (n : ℕ) : ModuleGradedPiece I C n →+ ModuleGradedPiece J C n :=
    QuotientAddGroup.lift _
      ((Submodule.mkQ _).toAddMonoidHom.comp
        { toFun := fun x ↦ ⟨x.1, (hiff n x.1).mp x.2⟩
          map_zero' := rfl, map_add' := fun _ _ ↦ rfl })
      (fun x hx ↦ by
        change (Submodule.Quotient.mk ⟨x.1, (hiff n x.1).mp x.2⟩ : ModuleGradedPiece J C n) = 0
        rw [moduleGradedPiece_mk_eq_zero_iff]; exact (hiff (n + 1) x.1).mp hx)
  let pieceInv (n : ℕ) : ModuleGradedPiece J C n →+ ModuleGradedPiece I C n :=
    QuotientAddGroup.lift _
      ((Submodule.mkQ _).toAddMonoidHom.comp
        { toFun := fun x ↦ ⟨x.1, (hiff n x.1).mpr x.2⟩
          map_zero' := rfl, map_add' := fun _ _ ↦ rfl })
      (fun x hx ↦ by
        change (Submodule.Quotient.mk ⟨x.1, (hiff n x.1).mpr x.2⟩ : ModuleGradedPiece I C n) = 0
        rw [moduleGradedPiece_mk_eq_zero_iff]; exact (hiff (n + 1) x.1).mpr hx)
  let fwd : AssociatedGradedModule I C →+ AssociatedGradedModule J C :=
    DirectSum.toAddMonoid fun n ↦ (DirectSum.of (ModuleGradedPiece J C) n).comp (pieceFwd n)
  let inv : AssociatedGradedModule J C →+ AssociatedGradedModule I C :=
    DirectSum.toAddMonoid fun n ↦ (DirectSum.of (ModuleGradedPiece I C) n).comp (pieceInv n)
  have hfwd : ∀ n (x : ↥(adicSubmodule I C n)),
      fwd (mk I C n x) = mk J C n ⟨x.1, (hiff n x.1).mp x.2⟩ := fun n x ↦ by
    rw [mk_apply]; exact DirectSum.toAddMonoid_of _ n _
  have hinv : ∀ n (x : ↥(adicSubmodule J C n)),
      inv (mk J C n x) = mk I C n ⟨x.1, (hiff n x.1).mpr x.2⟩ := fun n x ↦ by
    rw [mk_apply]; exact DirectSum.toAddMonoid_of _ n _
  have hli : inv.comp fwd = AddMonoidHom.id _ :=
    addMonoidHom_ext fun n x ↦ by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, hfwd, hinv]
  have hri : fwd.comp inv = AddMonoidHom.id _ :=
    addMonoidHom_ext fun n x ↦ by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, hinv, hfwd]
  let _ : Module I.AssociatedGraded (AssociatedGradedModule J C) :=
    Module.compHom (AssociatedGradedModule J C) (AssociatedGraded.mapAlgHom k f hle).toRingHom
  let e : AssociatedGradedModule I C ≃ₗ[I.AssociatedGraded] AssociatedGradedModule J C :=
    { toFun := fwd
      invFun := inv
      left_inv := fun x ↦ DFunLike.congr_fun hli x
      right_inv := fun x ↦ DFunLike.congr_fun hri x
      map_add' := fwd.map_add
      map_smul' := smul_compat_of_mk fwd fun i j r m ↦ by
        rw [hfwd, hfwd]
        change mk J C (i + j) _ =
          AssociatedGraded.mapAlgHom k f hle (_root_.Ideal.AssociatedGraded.mk I i r) • mk J C j _
        rw [AssociatedGraded.mapAlgHom_mk, mk_smul_mk]; rfl }
  refine TauCeti.GradedModuleCat.isoMk
    (N := TauCeti.GradedModuleCat.restrictScalarsObj
      (AssociatedGraded.mapAlgHom k f hle)
      (AssociatedGraded.mapAlgHom_mem_piece k f hle)
      (associatedGradedModuleObj k J C)) e fun p x ↦ ?_
  by_cases hp : 0 ≤ p
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    change x ∈ (associatedGradedModuleObj k I C).grading.piece (n : ℤ) ↔
      fwd x ∈ (associatedGradedModuleObj k J C).grading.piece (n : ℤ)
    rw [mem_associatedGradedModuleObj_piece_ofNat_iff_mk,
      mem_associatedGradedModuleObj_piece_ofNat_iff_mk]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨⟨m.1, (hiff n m.1).mp m.2⟩, by rw [← hm, hfwd]⟩,
      fun ⟨m, hm⟩ ↦ ⟨⟨m.1, (hiff n m.1).mpr m.2⟩,
        e.injective (by
          change (fwd (mk I C n ⟨m.1, (hiff n m.1).mpr m.2⟩) : AssociatedGradedModule J C) = fwd x
          rw [hfwd, hm])⟩⟩
  · have h1 := associatedGradedModuleObj_piece_eq_bot_of_neg k I C (not_le.mp hp)
    have h2 := associatedGradedModuleObj_piece_eq_bot_of_neg k J C (not_le.mp hp)
    change x ∈ (associatedGradedModuleObj k I C).grading.piece p ↔
      fwd x ∈ (associatedGradedModuleObj k J C).grading.piece p
    rw [h1, h2, Submodule.mem_bot, Submodule.mem_bot]
    exact (map_eq_zero_iff e e.injective).symm

/-- Action of `restrictScalarsIso` on homogeneous classes `mk`. -/
@[simp]
theorem restrictScalarsIso_hom_mk (f : S →ₐ[k] A) (h : I.map f.toRingHom = J)
    (C : Type uM) [AddCommGroup C] [Module A C] {n : ℕ} :
    let _ : Module S C := Module.compHom C f.toRingHom
    ∀ x : ↥(adicSubmodule I C n),
      ((restrictScalarsIso k f h C).hom.hom (mk I C n x) : AssociatedGradedModule J C) =
        mk J C n ⟨x.1, (mem_adicSubmodule_compHom_iff k f h C n x.1).mp x.2⟩ := by
  intro _ x
  rw [mk_apply, mk_apply, restrictScalarsIso]
  exact DirectSum.toAddMonoid_of _ n _

/-- Action of `(restrictScalarsIso k f h C).inv` on homogeneous classes `mk`. -/
@[simp]
theorem restrictScalarsIso_inv_mk (f : S →ₐ[k] A) (h : I.map f.toRingHom = J)
    (C : Type uM) [AddCommGroup C] [Module A C] {n : ℕ} (x : ↥(adicSubmodule J C n)) :
    let _ : Module S C := Module.compHom C f.toRingHom
    (restrictScalarsIso k f h C).inv.hom (mk J C n x) =
      mk I C n ⟨x.1, (mem_adicSubmodule_compHom_iff k f h C n x.1).mpr x.2⟩ := by
  intro _
  rw [mk_apply, mk_apply, restrictScalarsIso]
  exact DirectSum.toAddMonoid_of _ n _

end RestrictScalarsIso

/-! ### 5. Adic-Strict Short Exact Sequences and Sharpness Counterexample -/

section StrictExactness

variable (k : Type uk) [CommRing k] {R : Type uR} [CommRing R] [Algebra k R] (I : _root_.Ideal R)
variable {M₁ : Type uM} [AddCommGroup M₁] [Module R M₁]
variable {M₂ : Type uM} [AddCommGroup M₂] [Module R M₂]
variable {M₃ : Type uM} [AddCommGroup M₃] [Module R M₃]

/-- If `f : M₁ →ₗ[R] M₂` is `I`-adic strict (`(I ^ n M₂).comap f = I ^ n M₁` for all `n`), then
`gr_I(f)` is injective. -/
theorem injective_map_of_strict {f : M₁ →ₗ[R] M₂}
    (hstrict : ∀ n : ℕ, (adicSubmodule I M₂ n).comap f = adicSubmodule I M₁ n) :
    Function.Injective (map k I f).hom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine DFinsupp.ext fun n ↦ ?_
  have hxn : mapPiece I f n (x n) = 0 := by
    rw [← mapLinearMap_apply_degree I f x n]
    exact congrArg (fun z : AssociatedGradedModule I M₂ ↦ z n) hx
  induction hq : x n using Submodule.Quotient.induction_on with | _ m =>
  rw [hq, mapPiece_mk, moduleGradedPiece_mk_eq_zero_iff] at hxn
  rw [DirectSum.zero_apply, moduleGradedPiece_mk_eq_zero_iff, ← hstrict (n + 1)]
  exact hxn

/-- If `g : M₂ →ₗ[R] M₃` is surjective, then `gr_I(g)` is surjective. -/
theorem surjective_map_of_surjective {g : M₂ →ₗ[R] M₃} (hg : Function.Surjective g) :
    Function.Surjective (map k I g).hom := by
  intro z
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of n y =>
    induction y using Submodule.Quotient.induction_on with | _ m =>
    have hm : (m : M₃) ∈ (adicSubmodule I M₂ n).map g :=
      (map_adicSubmodule_eq I g hg n).symm ▸ m.2
    obtain ⟨b, hb, hgb⟩ := hm
    refine ⟨mk I M₂ n ⟨b, hb⟩, ?_⟩
    rw [map_mk, ← mk_apply]
    exact congrArg (mk I M₃ n) (Subtype.ext hgb)
  | add _ _ ih₁ ih₂ =>
    obtain ⟨x₁, rfl⟩ := ih₁; obtain ⟨x₂, rfl⟩ := ih₂
    exact ⟨x₁ + x₂, map_add _ x₁ x₂⟩

/-- If `M₁ →[f] M₂ →[g] M₃` is exact with `g` surjective and `f` `I`-adic strict, then
`gr_I(f)` and `gr_I(g)` form an exact pair. -/
theorem exact_map_of_strict {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hstrict : ∀ n : ℕ, (adicSubmodule I M₂ n).comap f = adicSubmodule I M₁ n) :
    Function.Exact (map k I f).hom (map k I g).hom := by
  intro y; constructor
  · intro hy
    have hdeg : ∀ n : ℕ, ∃ a : ModuleGradedPiece I M₁ n, mapPiece I f n a = y n := fun n ↦ by
      have hyn : mapPiece I g n (y n) = 0 := by
        rw [← mapLinearMap_apply_degree I g y n]
        exact congrArg (fun z : AssociatedGradedModule I M₃ ↦ z n) hy
      induction hq : y n using Submodule.Quotient.induction_on with | _ b =>
      rw [hq, mapPiece_mk, moduleGradedPiece_mk_eq_zero_iff] at hyn
      obtain ⟨b', hb', hgb'⟩ := (map_adicSubmodule_eq I g hg (n + 1)).symm ▸ hyn
      have hker : g (b - b') = 0 := by rw [map_sub, hgb', sub_self]
      obtain ⟨a, ha⟩ := (hfg (b - b')).mp hker
      have hab : (b : M₂) - b' ∈ adicSubmodule I M₂ n :=
        Submodule.sub_mem _ b.2 (adicSubmodule_succ_le I M₂ n hb')
      have ha_mem : a ∈ adicSubmodule I M₁ n := by
        rw [← hstrict n, Submodule.mem_comap, ha]; exact hab
      refine ⟨Submodule.Quotient.mk ⟨a, ha_mem⟩, ?_⟩
      rw [mapPiece_mk, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
        moduleGradedPiece_mk_eq_zero_iff]
      change f a - (b : M₂) ∈ adicSubmodule I M₂ (n + 1)
      have hsub : f a - (b : M₂) = -b' := by rw [ha]; abel
      rw [hsub]; exact Submodule.neg_mem _ hb'
    choose a ha using hdeg
    classical
    refine ⟨∑ n ∈ y.support, DirectSum.of (ModuleGradedPiece I M₁) n (a n), ?_⟩
    rw [map_sum]
    conv_rhs => rw [← DirectSum.sum_support_of y]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hof : (map k I f).hom (DirectSum.of (ModuleGradedPiece I M₁) n (a n)) =
        DirectSum.of (ModuleGradedPiece I M₂) n (mapPiece I f n (a n)) :=
      DirectSum.toAddMonoid_of _ n (a n)
    rw [hof, ha n]
  · rintro ⟨x, rfl⟩
    have hcomp : g ∘ₗ f = 0 := LinearMap.ext fun m ↦ hfg.apply_apply_eq_zero m
    have hzero : map k I f ≫ map k I g = 0 := by rw [← map_comp, hcomp, map_zero_linearMap]
    exact LinearMap.congr_fun (congrArg TauCeti.GradedModuleCat.Hom.hom hzero) x

/-- The composition `map k I f ≫ map k I g` vanishes whenever `Function.Exact f g`. -/
theorem map_comp_eq_zero_of_exact {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hfg : Function.Exact f g) : map k I f ≫ map k I g = 0 := by
  have hcomp : g ∘ₗ f = 0 := LinearMap.ext fun m ↦ hfg.apply_apply_eq_zero m
  rw [← map_comp, hcomp, map_zero_linearMap]

/-- Categorical exactness of the short complex `gr_I(M₁) ⟶ gr_I(M₂) ⟶ gr_I(M₃)` for an
`I`-adic strict exact pair with `g` surjective. -/
theorem exact_of_strict {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hstrict : ∀ n : ℕ, (adicSubmodule I M₂ n).comap f = adicSubmodule I M₁ n) :
    (ShortComplex.mk (map k I f) (map k I g) (map_comp_eq_zero_of_exact k I hfg)).Exact :=
  TauCeti.GradedModuleCat.exact_iff.mpr (exact_map_of_strict k I hfg hg hstrict)

/-- A short exact sequence `0 → M₁ →[f] M₂ →[g] M₃ → 0` that is `I`-adic strict induces a short
exact sequence `0 → gr_I(M₁) → gr_I(M₂) → gr_I(M₃) → 0` in `GradedModuleCat`. -/
theorem shortExact_of_strict {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hstrict : ∀ n : ℕ, (adicSubmodule I M₂ n).comap f = adicSubmodule I M₁ n) :
    (ShortComplex.mk (map k I f) (map k I g) (map_comp_eq_zero_of_exact k I hfg)).ShortExact := by
  have _ : Mono (map k I f) :=
    (TauCeti.GradedModuleCat.mono_iff_injective _).mpr (injective_map_of_strict k I hstrict)
  have _ : Epi (map k I g) :=
    (TauCeti.GradedModuleCat.epi_iff_surjective _).mpr (surjective_map_of_surjective k I hg)
  exact ShortComplex.ShortExact.mk (exact_of_strict k I hfg hg hstrict)

/-- Multiplication by `2` on `ℤ` is injective. -/
theorem injective_mul_two_int :
    Function.Injective ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := by
  intro x y hxy; dsimp at hxy; omega

/-- Sharpness counterexample: although `2 • id : ℤ →ₗ[ℤ] ℤ` is injective, the induced map on
`(2)`-adic associated graded modules `gr_(2)(ℤ) → gr_(2)(ℤ)` fails to be injective because `2 • id`
is not `(2)`-adic strict. -/
theorem not_injective_mul_two_int :
    ¬ Function.Injective
      (map ℤ (_root_.Ideal.span {(2 : ℤ)}) ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))).hom := by
  intro hinj
  let I : _root_.Ideal ℤ := _root_.Ideal.span {(2 : ℤ)}
  let f : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id
  let x : AssociatedGradedModule I ℤ := mk I ℤ 0 ⟨1, by simp⟩
  have hx0 : x ≠ 0 := by
    intro h
    have h1 : (1 : ℤ) ∈ adicSubmodule I ℤ 1 := (mk_eq_zero_iff _).mp h
    rw [adicSubmodule_self, pow_one, _root_.Ideal.mem_span_singleton] at h1
    omega
  have hfx : (map ℤ I f).hom x = 0 := by
    rw [map_mk, mk_eq_zero_iff, adicSubmodule_self, pow_one]
    exact _root_.Ideal.subset_span (Set.mem_singleton (2 : ℤ))
  exact hx0 (hinj (hfx.trans (map_zero _).symm))

end StrictExactness

end AssociatedGradedModule

end PaperLib.Ideal
