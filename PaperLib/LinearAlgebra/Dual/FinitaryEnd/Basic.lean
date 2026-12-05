module

public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic

import PaperLib.LinearAlgebra.End.RankOne
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basis

/-!
# Finitary Linear Maps, Division-Ring Transvections, and Dual-Tensor Rings

This module develops finitary (finitely generated range / finite-rank) linear maps over rings and
division rings, right transvections and balanced dual-tensor rings over division rings, dual-tensor
non-unital algebras over fields, and separation witnesses on $\mathbb{Q}^{(\mathbb{N})}$.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.LinearMap.IsFinitary`: predicate that a linear map has finitely generated range.
- `PaperLib.Module.End.rightTransvection`: rank-one right transvection $u \mapsto v \cdot f(u)$
  over a division ring (or ring).
- `PaperLib.Module.End.finitarySubring`, `PaperLib.Module.End.subspaceFinitarySubring`:
  non-unital subrings of finitary and $\Phi$-generated endomorphisms over a division ring.
- `PaperLib.Module.End.DualTensorRing`, `PaperLib.Module.End.DualTensorRing.equivBalanced`,
  `PaperLib.Module.End.DualTensorRing.tmul`, `PaperLib.Module.End.DualTensorRing.toEnd`,
  `PaperLib.Module.End.DualTensorRing.toSubspaceFinitary`,
  `PaperLib.Module.End.dualTensorRingEquivSubspaceFinitary`,
  `PaperLib.Module.End.dualTensorRingEquivFinitary`: the balanced dual-tensor non-unital ring
  and its canonical isomorphisms onto finitary endomorphism subrings.
- `PaperLib.Module.End.finitarySubalgebra`, `PaperLib.Module.End.subspaceFinitarySubalgebra`:
  non-unital subalgebras of finitary and $\Phi$-generated endomorphisms over a field.
- `PaperLib.Module.End.DualTensorAlgebra`, `PaperLib.Module.End.DualTensorAlgebra.equivTensor`,
  `PaperLib.Module.End.DualTensorAlgebra.tmul`, `PaperLib.Module.End.DualTensorAlgebra.toEnd`,
  `PaperLib.Module.End.DualTensorAlgebra.toSubspaceFinitary`,
  `PaperLib.Module.End.dualTensorAlgebraEquivFinitary`,
  `PaperLib.Module.End.dualTensorAlgebraEquivFullFinitary`: the dual-tensor non-unital algebra
  over a field and its canonical algebra isomorphisms onto finitary endomorphism subalgebras.

## Main results

- `PaperLib.LinearMap.isFinitary_zero`, `PaperLib.LinearMap.IsFinitary.add`,
  `PaperLib.LinearMap.IsFinitary.neg`, `PaperLib.LinearMap.IsFinitary.sub`,
  `PaperLib.LinearMap.IsFinitary.comp_left`, `PaperLib.LinearMap.IsFinitary.comp_right`,
  `PaperLib.LinearMap.IsFinitary.smul`, `PaperLib.LinearMap.isFinitary_iff_finite_quotientKer`,
  `PaperLib.LinearMap.isFinitary_smulRight`: closure and quotient characterization of finitary
  linear maps.
- `PaperLib.Module.End.rightTransvection_mul_rightTransvection`,
  `PaperLib.Module.End.rightTransvection_eq_zero_iff`,
  `PaperLib.Module.End.finrank_range_rightTransvection_le_one`,
  `PaperLib.Module.End.finrank_range_eq_one_iff_exists_rightTransvection`: calculus and rank-one
  characterization of right transvections over division rings.
- `PaperLib.Module.End.subspaceFinitarySubring_eq_addSubgroupClosure`,
  `PaperLib.Module.End.subspaceFinitarySubring_le_finitarySubring`,
  `PaperLib.Module.End.subspaceFinitarySubring_top_eq_finitarySubring`,
  `PaperLib.Module.End.DualTensorRing.toSubspaceFinitary_bijective`: additive closure and
  ring-isomorphism structure theorems over division rings.
- `PaperLib.Module.End.subspaceFinitarySubalgebra_eq_span`,
  `PaperLib.Module.End.subspaceFinitarySubalgebra_le_finitarySubalgebra`,
  `PaperLib.Module.End.subspaceFinitarySubalgebra_top_eq_finitarySubalgebra`,
  `PaperLib.Module.End.exists_apply_eq_one_of_ne_bot`,
  `PaperLib.Module.End.DualTensorAlgebra.toSubspaceFinitary_bijective`: linear-span
  characterization and non-unital algebra isomorphism over fields.
- `PaperLib.Module.End.not_isFinitary_id_finsupp_nat_rat`,
  `PaperLib.Module.End.finitarySubalgebra_finsupp_nat_rat_ne_top`,
  `PaperLib.Module.End.subspaceFinitarySubalgebra_lt_finitarySubalgebra_finsupp`: properness and
  separation witnesses on $\mathbb{N} \to_0 \mathbb{Q}$.

## References

- N. Jacobson, *Structure of Rings*, American Mathematical Society, Providence, RI, 1956,
  DOI `10.1090/coll/037`.
- N. Bourbaki, *Algebra. I. Chapters 1–3*, Springer-Verlag, Berlin, 1998, ISBN `3-540-64243-9`.

## Tags

finitary endomorphism, finite-rank operator, right transvection, dual-tensor ring,
dual-tensor algebra, division ring
-/

public section

open MulOpposite
open scoped TensorProduct NonUnitalAlgEquiv

/-! ### Finitary linear maps -/

namespace PaperLib.LinearMap

section Ring

variable {R M N P : Type*} [Ring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- A linear map $f : M \to_R N$ is *finitary* if `_root_.LinearMap.range f` is finitely
generated as an $R$-module (`Module.Finite R (_root_.LinearMap.range f)`). -/
@[expose] def IsFinitary (f : M →ₗ[R] N) : Prop :=
  Module.Finite R (_root_.LinearMap.range f)

/-- Definitional unfolding of `PaperLib.LinearMap.IsFinitary`. -/
theorem isFinitary_def (f : M →ₗ[R] N) :
    IsFinitary f = Module.Finite R (_root_.LinearMap.range f) := rfl

/-- A linear map is finitary if and only if its range is a finitely generated $R$-module. -/
@[grind =] theorem isFinitary_iff {f : M →ₗ[R] N} :
    IsFinitary f ↔ Module.Finite R (_root_.LinearMap.range f) := Iff.rfl

/-- The zero linear map is finitary. -/
@[simp] theorem isFinitary_zero : IsFinitary (0 : M →ₗ[R] N) := by
  rw [isFinitary_iff, _root_.LinearMap.range_zero]; exact Module.Finite.bot R N

/-- Post-composing a finitary linear map with any $R$-linear map yields a finitary linear map. -/
theorem IsFinitary.comp_left {f : M →ₗ[R] N} (hf : IsFinitary f) (g : N →ₗ[R] P) :
    IsFinitary (g ∘ₗ f) := by
  have : Module.Finite R (_root_.LinearMap.range f) := hf
  rw [isFinitary_iff, _root_.LinearMap.range_comp]; exact Module.Finite.map _ _

/-- Scaling a finitary linear map by a commuting scalar action preserves finitariness. -/
theorem IsFinitary.smul {S : Type*} [Monoid S] [DistribMulAction S N] [SMulCommClass R S N]
    {f : M →ₗ[R] N} (hf : IsFinitary f) (c : S) : IsFinitary (c • f) := by
  have : SMulCommClass S R N := SMulCommClass.symm R S N
  exact hf.comp_left (DistribSMul.toLinearMap R N c)

end Ring

section AddCommGroup

variable {R M M' N : Type*} [Ring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M'] [AddCommGroup N] [Module R N]

/-- Negation preserves finitariness of linear maps. -/
theorem IsFinitary.neg {f : M →ₗ[R] N} (hf : IsFinitary f) : IsFinitary (-f) := by
  rwa [isFinitary_iff, _root_.LinearMap.range_neg]

/-- Over a left Noetherian ring $R$, the sum of two finitary linear maps is finitary. -/
theorem IsFinitary.add [IsNoetherianRing R] {f g : M →ₗ[R] N}
    (hf : IsFinitary f) (hg : IsFinitary g) : IsFinitary (f + g) := by
  have : Module.Finite R (_root_.LinearMap.range f) := hf
  have : Module.Finite R (_root_.LinearMap.range g) := hg
  have hsup : Module.Finite R
      (_root_.LinearMap.range f ⊔ _root_.LinearMap.range g : Submodule R N) :=
    Submodule.finite_sup _ _
  rw [isFinitary_iff, Module.Finite.iff_fg]
  exact Submodule.FG.of_le (Module.Finite.iff_fg.mp hsup)
    (_root_.LinearMap.range_add_le f g)

/-- Over a left Noetherian ring $R$, the difference of two finitary linear maps is finitary. -/
theorem IsFinitary.sub [IsNoetherianRing R] {f g : M →ₗ[R] N}
    (hf : IsFinitary f) (hg : IsFinitary g) : IsFinitary (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Over a left Noetherian ring $R$, pre-composing a finitary linear map yields a finitary map. -/
theorem IsFinitary.comp_right [IsNoetherianRing R] {f : M →ₗ[R] N}
    (hf : IsFinitary f) (g : M' →ₗ[R] M) : IsFinitary (f ∘ₗ g) := by
  rw [isFinitary_iff, Module.Finite.iff_fg] at hf ⊢
  exact Submodule.FG.of_le hf (_root_.LinearMap.range_comp_le_range g f)

/-- Over a left Noetherian ring $R$ (in particular, over any division ring), every rank-one map
$\varphi.\mathrm{smulRight}\, v : x \mapsto \varphi(x) \cdot v$ is finitary. -/
theorem isFinitary_smulRight [IsNoetherianRing R] (φ : M →ₗ[R] R) (v : N) :
    IsFinitary (φ.smulRight v) := by
  rw [isFinitary_iff, Module.Finite.iff_fg]
  exact Submodule.FG.of_le (Module.Finite.iff_fg.mp (Module.Finite.span_singleton R v))
    (_root_.LinearMap.range_smulRight_le φ v)

end AddCommGroup

section QuotientKer

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A linear map $f : M \to_R N$ is finitary if and only if $M / \ker(f)$ is finitely generated as
an $R$-module. -/
theorem isFinitary_iff_finite_quotientKer (f : M →ₗ[R] N) :
    IsFinitary f ↔ Module.Finite R (M ⧸ _root_.LinearMap.ker f) :=
  (Module.Finite.equiv_iff f.quotKerEquivRange).symm

end QuotientKer

end PaperLib.LinearMap

/-! ### Division-ring right transvections, finitary subrings, and balanced dual-tensor rings -/

namespace PaperLib.Module.End

open PaperLib.LinearMap (IsFinitary)
open _root_.Module.End

section RightTransvection

variable {D V : Type*} [Ring D] [AddCommGroup V] [Module Dᵐᵒᵖ V]

/-- Given a vector $v \in V$ in a right $D$-module $V$ and a right $D$-linear functional
$f : V \to_{D^{\mathrm{op}}} D$, the right transvection $u \mapsto v \cdot f(u)$. -/
def rightTransvection (v : V) (f : V →ₗ[Dᵐᵒᵖ] D) : _root_.Module.End Dᵐᵒᵖ V where
  toFun u := MulOpposite.op (f u) • v
  map_add' _ _ := by simp [map_add, add_smul]
  map_smul' _ _ := by
    simp only [RingHom.id_apply, map_smul, MulOpposite.smul_eq_mul_unop, op_mul, op_unop, mul_smul]

/-- Definitional unfolding of `PaperLib.Module.End.rightTransvection`. -/
theorem rightTransvection_def (v : V) (f : V →ₗ[Dᵐᵒᵖ] D) :
    rightTransvection v f =
      { toFun := fun u ↦ MulOpposite.op (f u) • v
        map_add' := fun _ _ ↦ by simp [map_add, add_smul]
        map_smul' := fun _ _ ↦ by
          simp only [RingHom.id_apply, map_smul, MulOpposite.smul_eq_mul_unop, op_mul, op_unop,
            mul_smul] } := by rfl

/-- Pointwise evaluation of `PaperLib.Module.End.rightTransvection`. -/
@[simp, grind =] theorem rightTransvection_apply (v : V) (f : V →ₗ[Dᵐᵒᵖ] D) (u : V) :
    rightTransvection v f u = MulOpposite.op (f u) • v := by rfl

/-- A right transvection with zero vector is zero. -/
@[simp] theorem rightTransvection_zero_left (f : V →ₗ[Dᵐᵒᵖ] D) :
    rightTransvection (0 : V) f = 0 := by ext u; simp

/-- A right transvection with zero functional is zero. -/
@[simp] theorem rightTransvection_zero_right (v : V) :
    rightTransvection v (0 : V →ₗ[Dᵐᵒᵖ] D) = 0 := by ext u; simp

/-- Composition of two right transvections satisfies
$(v_1 \otimes f_1) \cdot (v_2 \otimes f_2) = (v_1 \cdot f_1(v_2)) \otimes f_2$. -/
@[simp] theorem rightTransvection_mul_rightTransvection (v₁ v₂ : V) (f₁ f₂ : V →ₗ[Dᵐᵒᵖ] D) :
    rightTransvection v₁ f₁ * rightTransvection v₂ f₂ =
      rightTransvection (MulOpposite.op (f₁ v₂) • v₁) f₂ := by
  rw [mul_eq_comp]; ext u
  rw [_root_.LinearMap.comp_apply, rightTransvection_apply, rightTransvection_apply,
    rightTransvection_apply, map_smul, MulOpposite.smul_eq_mul_unop, op_mul, op_unop, mul_smul]

/-- Left additivity of `PaperLib.Module.End.rightTransvection`. -/
theorem rightTransvection_add_left (v₁ v₂ : V) (f : V →ₗ[Dᵐᵒᵖ] D) :
    rightTransvection (v₁ + v₂) f = rightTransvection v₁ f + rightTransvection v₂ f := by
  ext u; simp [smul_add]

/-- Right additivity of `PaperLib.Module.End.rightTransvection`. -/
theorem rightTransvection_add_right (v : V) (f₁ f₂ : V →ₗ[Dᵐᵒᵖ] D) :
    rightTransvection v (f₁ + f₂) = rightTransvection v f₁ + rightTransvection v f₂ := by
  ext u; simp [add_smul]

/-- Scalar balancing across `PaperLib.Module.End.rightTransvection`:
$(v \cdot d) \otimes f = v \otimes (d \cdot f)$. -/
theorem rightTransvection_smul_balance (d : D) (v : V) (f : V →ₗ[Dᵐᵒᵖ] D) :
    rightTransvection (MulOpposite.op d • v) f = rightTransvection v (d • f) := by
  ext u; rw [rightTransvection_apply, rightTransvection_apply, _root_.LinearMap.smul_apply,
    smul_eq_mul, ← mul_smul, ← op_mul]

private noncomputable def rangeCoordOp {ι : Type*} (T : _root_.Module.End Dᵐᵒᵖ V)
    (b : _root_.Module.Basis ι Dᵐᵒᵖ (_root_.LinearMap.range T)) (i : ι) : V →ₗ[Dᵐᵒᵖ] D where
  toFun u := MulOpposite.unop ((b.coord i) (T.rangeRestrict u))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [MulOpposite.smul_eq_mul_unop]

end RightTransvection

section DivisionRingTransvection

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]

/-- Over a division ring $D$, `rightTransvection v f = 0` if and only if `v = 0` or `f = 0`. -/
theorem rightTransvection_eq_zero_iff {v : V} {f : V →ₗ[Dᵐᵒᵖ] D} :
    rightTransvection v f = 0 ↔ v = 0 ∨ f = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hf : f = 0
    · exact Or.inr hf
    · refine Or.inl ?_
      have hex : ∃ u : V, f u ≠ 0 := by
        by_contra hzero; push Not at hzero; exact hf (_root_.LinearMap.ext hzero)
      obtain ⟨u, hu⟩ := hex
      have hfu := _root_.LinearMap.congr_fun h u
      simp only [rightTransvection_apply, _root_.LinearMap.zero_apply, smul_eq_zero] at hfu
      exact hfu.resolve_left fun h0 ↦ hu (congrArg MulOpposite.unop h0)
  · rintro (rfl | rfl) <;> simp

private lemma range_rightTransvection_le (v : V) (f : V →ₗ[Dᵐᵒᵖ] D) :
    _root_.LinearMap.range (rightTransvection v f) ≤ Dᵐᵒᵖ ∙ v := by
  rintro _ ⟨u, rfl⟩; exact Submodule.mem_span_singleton.mpr ⟨MulOpposite.op (f u), rfl⟩

private lemma isFinitary_rightTransvection (v : V) (f : V →ₗ[Dᵐᵒᵖ] D) :
    IsFinitary (rightTransvection v f) := by
  rw [PaperLib.LinearMap.isFinitary_iff, _root_.Module.Finite.iff_fg]
  exact Submodule.FG.of_le
    (_root_.Module.Finite.iff_fg.mp (_root_.Module.Finite.span_singleton Dᵐᵒᵖ v))
    (range_rightTransvection_le v f)

/-- Over a division ring $D$, the range of any right transvection has dimension at most $1$. -/
theorem finrank_range_rightTransvection_le_one (v : V) (f : V →ₗ[Dᵐᵒᵖ] D) :
    _root_.Module.finrank Dᵐᵒᵖ (_root_.LinearMap.range (rightTransvection v f)) ≤ 1 := by
  have hle := Submodule.finrank_mono (range_rightTransvection_le v f)
  by_cases hv : v = 0
  · subst hv; rw [Submodule.span_zero_singleton, finrank_bot] at hle; exact hle.trans zero_le_one
  · rwa [finrank_span_singleton hv] at hle

/-- Over a division ring $D$, an endomorphism $T \in \mathrm{End}_{D^{\mathrm{op}}}(V)$ has
rank $1$ if and only if $T = \mathrm{rightTransvection}\, v\, f$ for some $v \neq 0$ and
$f \neq 0$. -/
theorem finrank_range_eq_one_iff_exists_rightTransvection (T : _root_.Module.End Dᵐᵒᵖ V) :
    _root_.Module.finrank Dᵐᵒᵖ (_root_.LinearMap.range T) = 1 ↔
      ∃ (v : V) (f : V →ₗ[Dᵐᵒᵖ] D), v ≠ 0 ∧ f ≠ 0 ∧ T = rightTransvection v f := by
  constructor
  · intro hrank
    have hfin : _root_.Module.Finite Dᵐᵒᵖ (_root_.LinearMap.range T) :=
      _root_.Module.finite_of_finrank_pos (hrank ▸ Nat.zero_lt_one)
    let b := _root_.Module.finBasisOfFinrankEq Dᵐᵒᵖ (_root_.LinearMap.range T) hrank
    have hT : T = rightTransvection (b 0 : V) (rangeCoordOp T b 0) := by
      ext u
      have hrepr := (congrArg Subtype.val (b.sum_repr (T.rangeRestrict u))).symm
      change T u = ↑(∑ i : Fin 1, (b.coord i (T.rangeRestrict u)) • b i) at hrepr
      rw [hrepr, Fin.sum_univ_one]; rfl
    have hTne : T ≠ 0 := fun h0 ↦
      zero_ne_one (by rwa [h0, _root_.LinearMap.range_zero, finrank_bot] at hrank)
    have hvf : (b 0 : V) ≠ 0 ∧ rangeCoordOp T b 0 ≠ 0 := by
      by_contra hneg; rw [not_and_or, not_not, not_not] at hneg
      exact hTne (hT.trans (rightTransvection_eq_zero_iff.mpr hneg))
    exact ⟨b 0, rangeCoordOp T b 0, hvf.1, hvf.2, hT⟩
  · rintro ⟨v, f, hv, hf, rfl⟩
    have hex : ∃ u : V, f u ≠ 0 := by
      by_contra hzero; push Not at hzero; exact hf (_root_.LinearMap.ext hzero)
    obtain ⟨u, hu⟩ := hex
    have hrange : _root_.LinearMap.range (rightTransvection v f) = Dᵐᵒᵖ ∙ v := by
      refine le_antisymm (range_rightTransvection_le v f) ?_
      rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨MulOpposite.op (f u)⁻¹ • u, ?_⟩
      rw [map_smul, rightTransvection_apply, smul_smul, ← op_mul, mul_inv_cancel₀ hu, op_one,
        one_smul]
    rw [hrange, finrank_span_singleton hv]

end DivisionRingTransvection

section Subrings

variable (D V : Type*) [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]

/-- The non-unital subring of finitary right-$D$-linear endomorphisms of $V$. -/
def finitarySubring : NonUnitalSubring (_root_.Module.End Dᵐᵒᵖ V) where
  carrier := {T | IsFinitary T}
  zero_mem' := PaperLib.LinearMap.isFinitary_zero
  add_mem' h₁ h₂ := h₁.add h₂
  neg_mem' h := h.neg
  mul_mem' {_ T₂} h₁ _ := by
    rw [mul_eq_comp]; exact PaperLib.LinearMap.IsFinitary.comp_right h₁ T₂

/-- Definitional unfolding of `PaperLib.Module.End.finitarySubring` as a set of endomorphisms. -/
theorem finitarySubring_def :
    (finitarySubring D V : Set (_root_.Module.End Dᵐᵒᵖ V)) = {T | IsFinitary T} := by rfl

variable {D V}

/-- Membership in `PaperLib.Module.End.finitarySubring D V` is finitariness of the
endomorphism. -/
@[simp, grind =] theorem mem_finitarySubring_iff {T : _root_.Module.End Dᵐᵒᵖ V} :
    T ∈ finitarySubring D V ↔ IsFinitary T := by rfl

/-- Every right transvection belongs to `PaperLib.Module.End.finitarySubring D V`. -/
theorem rightTransvection_mem_finitarySubring (v : V) (f : V →ₗ[Dᵐᵒᵖ] D) :
    rightTransvection v f ∈ finitarySubring D V := by exact isFinitary_rightTransvection v f

variable (D V)

/-- Given a left $D$-subspace $\Phi \le \mathrm{Hom}_{D^{\mathrm{op}}}(V, D)$, the non-unital
subring generated by right transvections $v \otimes f$ with $f \in \Phi$. -/
def subspaceFinitarySubring (Φ : Submodule D (V →ₗ[Dᵐᵒᵖ] D)) :
    NonUnitalSubring (_root_.Module.End Dᵐᵒᵖ V) :=
  NonUnitalSubring.closure
    {T | ∃ (v : V) (f : V →ₗ[Dᵐᵒᵖ] D), f ∈ Φ ∧ T = rightTransvection v f}

variable {D V}

/-- Definitional unfolding of `PaperLib.Module.End.subspaceFinitarySubring`. -/
theorem subspaceFinitarySubring_def (Φ : Submodule D (V →ₗ[Dᵐᵒᵖ] D)) :
    subspaceFinitarySubring D V Φ =
      NonUnitalSubring.closure
        {T | ∃ (v : V) (f : V →ₗ[Dᵐᵒᵖ] D), f ∈ Φ ∧ T = rightTransvection v f} := by rfl

/-- Every right transvection with functional in $\Phi$ belongs to
`PaperLib.Module.End.subspaceFinitarySubring D V Φ`. -/
theorem rightTransvection_mem_subspaceFinitarySubring (Φ : Submodule D (V →ₗ[Dᵐᵒᵖ] D))
    (v : V) {f : V →ₗ[Dᵐᵒᵖ] D} (hf : f ∈ Φ) :
    rightTransvection v f ∈ subspaceFinitarySubring D V Φ :=
  NonUnitalSubring.subset_closure ⟨v, f, hf, rfl⟩

/-- The underlying additive subgroup of `subspaceFinitarySubring D V Φ` coincides with the
additive subgroup closure of the generating right transvections. -/
theorem subspaceFinitarySubring_eq_addSubgroupClosure (Φ : Submodule D (V →ₗ[Dᵐᵒᵖ] D)) :
    (subspaceFinitarySubring D V Φ).toAddSubgroup =
      AddSubgroup.closure
        {T | ∃ (v : V) (f : V →ₗ[Dᵐᵒᵖ] D), f ∈ Φ ∧ T = rightTransvection v f} := by
  let S := {T | ∃ (v : V) (f : V →ₗ[Dᵐᵒᵖ] D), f ∈ Φ ∧ T = rightTransvection v f}
  have hS_mul : ∀ {x y : _root_.Module.End Dᵐᵒᵖ V}, x ∈ S → y ∈ S → x * y ∈ S := by
    rintro _ _ ⟨v₁, f₁, _, rfl⟩ ⟨v₂, f₂, hf₂, rfl⟩
    exact ⟨MulOpposite.op (f₁ v₂) • v₁, f₂, hf₂, rightTransvection_mul_rightTransvection _ _ _ _⟩
  let Sring : NonUnitalSubring (_root_.Module.End Dᵐᵒᵖ V) :=
    { carrier := AddSubgroup.closure S, zero_mem' := zero_mem _, add_mem' := add_mem,
      neg_mem' := neg_mem,
      mul_mem' := fun hx hy ↦ by
        induction hx using AddSubgroup.closure_induction with
        | mem _ hxS =>
          induction hy using AddSubgroup.closure_induction with
          | mem _ hyS => exact AddSubgroup.subset_closure (hS_mul hxS hyS)
          | zero => simp
          | add _ _ _ _ ha hb => rw [mul_add]; exact add_mem ha hb
          | neg _ _ ha => rw [mul_neg]; exact neg_mem ha
        | zero => simp
        | add _ _ _ _ ha hb => rw [add_mul]; exact add_mem ha hb
        | neg _ _ ha => rw [neg_mul]; exact neg_mem ha }
  refine le_antisymm ?_
    (by rw [AddSubgroup.closure_le]; exact fun _ hT ↦ NonUnitalSubring.subset_closure hT)
  change subspaceFinitarySubring D V Φ ≤ Sring
  rw [subspaceFinitarySubring_def, NonUnitalSubring.closure_le]
  exact fun _ hT ↦ AddSubgroup.subset_closure hT

/-- Every subspace-generated finitary subring is contained in
`PaperLib.Module.End.finitarySubring D V`. -/
theorem subspaceFinitarySubring_le_finitarySubring (Φ : Submodule D (V →ₗ[Dᵐᵒᵖ] D)) :
    subspaceFinitarySubring D V Φ ≤ finitarySubring D V := by
  rw [subspaceFinitarySubring_def, NonUnitalSubring.closure_le]
  rintro _ ⟨v, f, _, rfl⟩; exact rightTransvection_mem_finitarySubring v f

/-- Taking $\Phi = \top$ recovers the full finitary subring
`PaperLib.Module.End.finitarySubring D V`. -/
theorem subspaceFinitarySubring_top_eq_finitarySubring :
    subspaceFinitarySubring D V ⊤ = finitarySubring D V := by
  refine le_antisymm (subspaceFinitarySubring_le_finitarySubring ⊤) fun T hT ↦ ?_
  have : _root_.Module.Finite Dᵐᵒᵖ (_root_.LinearMap.range T) := mem_finitarySubring_iff.mp hT
  let b := _root_.Module.finBasis Dᵐᵒᵖ (_root_.LinearMap.range T)
  have hsum : T = ∑ i, rightTransvection (b i : V) (rangeCoordOp T b i) := by
    ext u
    have hrepr := (congrArg Subtype.val (b.sum_repr (T.rangeRestrict u))).symm
    change T u = ↑(∑ i, (b.coord i (T.rangeRestrict u)) • b i) at hrepr
    rw [hrepr, Submodule.coe_sum]; simp [rangeCoordOp]
  rw [hsum]
  exact NonUnitalSubring.sum_mem _ fun i _ ↦
    rightTransvection_mem_subspaceFinitarySubring ⊤ (b i : V) trivial

end Subrings

/-! ### Balanced dual-tensor rings over division rings -/

/-- The dual-tensor ring $V \otimes_D \Phi$ of a right $D$-vector space $V$ and a left
$D$-subspace $\Phi \le \mathrm{Hom}_{D^{\mathrm{op}}}(V, D)$, carried by
`TauCeti.BalancedTensorProduct ℤ D V Φ`. -/
@[ext]
structure DualTensorRing (D V : Type*) [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    (Φ : Submodule D (V →ₗ[Dᵐᵒᵖ] D)) where
  /-- The underlying balanced tensor in `TauCeti.BalancedTensorProduct ℤ D V Φ`. -/
  toBalanced : TauCeti.BalancedTensorProduct ℤ D V Φ

namespace DualTensorRing

section

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
  {Φ : Submodule D (V →ₗ[Dᵐᵒᵖ] D)}

/-- Additive group structure on `DualTensorRing D V Φ` induced by `toBalanced`. -/
instance instAddCommGroup : AddCommGroup (DualTensorRing D V Φ) where
  add x y := ⟨x.1 + y.1⟩
  add_assoc _ _ _ := DualTensorRing.ext <| add_assoc _ _ _
  zero := ⟨0⟩
  zero_add _ := DualTensorRing.ext <| zero_add _
  add_zero _ := DualTensorRing.ext <| add_zero _
  nsmul n x := ⟨n • x.1⟩
  nsmul_zero _ := DualTensorRing.ext <| zero_nsmul _
  nsmul_succ _ _ := DualTensorRing.ext <| succ_nsmul _ _
  neg x := ⟨-x.1⟩
  sub x y := ⟨x.1 - y.1⟩
  sub_eq_add_neg _ _ := DualTensorRing.ext <| sub_eq_add_neg _ _
  zsmul n x := ⟨n • x.1⟩
  zsmul_zero' _ := DualTensorRing.ext <| zero_zsmul _
  zsmul_succ' n x := DualTensorRing.ext <| by
    change ((n : ℤ) + 1) • x.1 = (n : ℤ) • x.1 + x.1; rw [add_zsmul, one_zsmul]
  zsmul_neg' n x := DualTensorRing.ext <| by
    change Int.negSucc n • x.1 = -(((n : ℤ) + 1) • x.1); rw [Int.negSucc_eq, neg_zsmul, add_comm]
  neg_add_cancel _ := DualTensorRing.ext <| neg_add_cancel _
  add_comm _ _ := DualTensorRing.ext <| add_comm _ _

instance instInhabited : Inhabited (DualTensorRing D V Φ) := ⟨0⟩

/-- A pure dual tensor $v \otimes f$ in `PaperLib.Module.End.DualTensorRing D V Φ`. -/
def tmul (v : V) (f : Φ) : DualTensorRing D V Φ := ⟨TauCeti.BalancedTensorProduct.tmul ℤ D v f⟩

/-- Definitional unfolding of `DualTensorRing.tmul`. -/
theorem tmul_def (v : V) (f : Φ) :
    tmul v f = ⟨TauCeti.BalancedTensorProduct.tmul ℤ D v f⟩ := by rfl

@[simp] theorem toBalanced_zero : (0 : DualTensorRing D V Φ).toBalanced = 0 := by rfl

@[simp] theorem toBalanced_add (x y : DualTensorRing D V Φ) :
    (x + y).toBalanced = x.toBalanced + y.toBalanced := by rfl

@[simp] theorem toBalanced_neg (x : DualTensorRing D V Φ) :
    (-x).toBalanced = -x.toBalanced := by rfl

@[simp] theorem toBalanced_sub (x y : DualTensorRing D V Φ) :
    (x - y).toBalanced = x.toBalanced - y.toBalanced := by rfl

@[simp] theorem toBalanced_tmul (v : V) (f : Φ) :
    (tmul v f).toBalanced = TauCeti.BalancedTensorProduct.tmul ℤ D v f := by rfl

/-- The canonical additive equivalence `DualTensorRing D V Φ ≃+ BalancedTensorProduct ℤ D V Φ`. -/
@[expose] def equivBalanced : DualTensorRing D V Φ ≃+ TauCeti.BalancedTensorProduct ℤ D V Φ :=
  ⟨⟨toBalanced, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Pointwise evaluation of `DualTensorRing.equivBalanced`. -/
theorem equivBalanced_apply (x : DualTensorRing D V Φ) : equivBalanced x = x.toBalanced := by rfl

/-- Inverse evaluation of `DualTensorRing.equivBalanced`. -/
theorem equivBalanced_symm_apply (z : TauCeti.BalancedTensorProduct ℤ D V Φ) :
    equivBalanced.symm z = ⟨z⟩ := by rfl

/-- `DualTensorRing.equivBalanced` sends `tmul v f` to `BalancedTensorProduct.tmul ℤ D v f`. -/
@[simp] theorem equivBalanced_tmul (v : V) (f : Φ) :
    equivBalanced (tmul v f) = TauCeti.BalancedTensorProduct.tmul ℤ D v f := by rfl

/-- Evaluating `equivBalanced.symm` on a pure balanced tensor gives `DualTensorRing.tmul`. -/
@[simp] theorem equivBalanced_symm_tmul (v : V) (f : Φ) :
    equivBalanced.symm (TauCeti.BalancedTensorProduct.tmul ℤ D v f) = tmul v f := by rfl

/-- `0 ⊗ f = 0` in `DualTensorRing`. -/
@[simp] theorem zero_tmul (f : Φ) : tmul (0 : V) f = 0 := by
  exact DualTensorRing.ext <| by
    simp [toBalanced_tmul]

/-- `v ⊗ 0 = 0` in `DualTensorRing`. -/
@[simp] theorem tmul_zero (v : V) : tmul v (0 : Φ) = 0 := by
  exact DualTensorRing.ext <| by
    simp [toBalanced_tmul]

/-- Left additivity of `DualTensorRing.tmul`. -/
theorem add_tmul (v₁ v₂ : V) (f : Φ) : tmul (v₁ + v₂) f = tmul v₁ f + tmul v₂ f := by
  exact DualTensorRing.ext <| by
    simpa [toBalanced_tmul] using TauCeti.BalancedTensorProduct.add_tmul ℤ D v₁ v₂ f

/-- Right additivity of `DualTensorRing.tmul`. -/
theorem tmul_add (v : V) (f₁ f₂ : Φ) : tmul v (f₁ + f₂) = tmul v f₁ + tmul v f₂ := by
  exact DualTensorRing.ext <| by
    simpa [toBalanced_tmul] using TauCeti.BalancedTensorProduct.tmul_add ℤ D v f₁ f₂

/-- Balancing a scalar `d : D` across `DualTensorRing.tmul`. -/
theorem balance (d : D) (v : V) (f : Φ) : tmul (MulOpposite.op d • v) f = tmul v (d • f) := by
  exact DualTensorRing.ext <| by
    simpa [toBalanced_tmul] using TauCeti.BalancedTensorProduct.balance ℤ D d v f

/-- Induction principle on `DualTensorRing D V Φ` via pure tensors and addition. -/
@[elab_as_elim, induction_eliminator]
theorem inductionOn {motive : DualTensorRing D V Φ → Prop} (x : DualTensorRing D V Φ)
    (tmul : ∀ v f, motive (tmul v f))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  rcases x with ⟨z⟩
  induction z using TauCeti.BalancedTensorProduct.induction_on with
  | ht v f => exact tmul v f
  | ha a b ha hb => exact add ⟨a⟩ ⟨b⟩ ha hb

private lemma zsmul_tmul (n : ℤ) (v : V) (f : Φ) : tmul (n • v) f = n • tmul v f :=
  DualTensorRing.ext <| TauCeti.BalancedTensorProduct.smul_tmul ℤ D n v f

private lemma tmul_zsmul (n : ℤ) (v : V) (f : Φ) : tmul v (n • f) = n • tmul v f :=
  DualTensorRing.ext <| TauCeti.BalancedTensorProduct.tmul_smul ℤ D n v f

private lemma zsmul_op_smul (a : Dᵐᵒᵖ) (n : ℤ) (w : V) :
    (a * (n : Dᵐᵒᵖ)) • w = n • (a • w) := by
  rw [← Int.cast_comm n a, mul_smul, Int.cast_smul_eq_zsmul]

private lemma zsmul_comm_op (a : Dᵐᵒᵖ) (n : ℤ) (w : V) : a • (n • w) = n • (a • w) := by
  rw [← Int.cast_smul_eq_zsmul (R := Dᵐᵒᵖ) n w, ← mul_smul, zsmul_op_smul]

/-- Additive homomorphism extensionality on `DualTensorRing D V Φ` checked on pure tensors. -/
protected theorem addHom_ext {P : Type*} [AddCommGroup P] {f g : DualTensorRing D V Φ →+ P}
    (h : ∀ v φ, f (tmul v φ) = g (tmul v φ)) : f = g := by
  refine AddMonoidHom.ext fun x ↦ ?_
  induction x with
  | tmul v φ => exact h v φ
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

private def mulLeft (v : V) (f : Φ) : DualTensorRing D V Φ →+ DualTensorRing D V Φ :=
  (TauCeti.BalancedTensorProduct.lift
    (_root_.LinearMap.mk₂ ℤ (fun u (g : Φ) ↦ tmul (MulOpposite.op (f.1 u) • v) g)
      (fun _ _ _ ↦ by simp [map_add, add_smul, add_tmul])
      (fun _ _ _ ↦ by simp [map_zsmul, zsmul_eq_mul, op_mul, op_intCast, zsmul_op_smul, zsmul_tmul])
      (fun _ _ _ ↦ by simp [tmul_add]) (fun _ _ _ ↦ by simp [tmul_zsmul]))
    (fun d u g ↦ by
      simp only [_root_.LinearMap.mk₂_apply]
      have h1 : f.1 (MulOpposite.op d • u) = f.1 u * d := by simp [MulOpposite.smul_eq_mul_unop]
      rw [h1, op_mul, mul_smul, balance])).toAddMonoidHom.comp equivBalanced.toAddMonoidHom

private lemma mulLeft_tmul (v : V) (f : Φ) (u : V) (g : Φ) :
    mulLeft v f (tmul u g) = tmul (MulOpposite.op (f.1 u) • v) g := by
  simp [mulLeft]

private def mulHom : DualTensorRing D V Φ →+ DualTensorRing D V Φ →+ DualTensorRing D V Φ :=
  (TauCeti.BalancedTensorProduct.lift
    (_root_.LinearMap.mk₂ ℤ (fun v (f : Φ) ↦ mulLeft v f)
      (fun _ _ _ ↦ DualTensorRing.addHom_ext fun _ _ ↦ by simp [mulLeft_tmul, smul_add, add_tmul])
      (fun _ _ _ ↦ DualTensorRing.addHom_ext fun _ _ ↦ by
        simp [mulLeft_tmul, zsmul_comm_op, zsmul_tmul])
      (fun _ _ _ ↦ DualTensorRing.addHom_ext fun _ _ ↦ by
        simp [mulLeft_tmul, op_add, add_smul, add_tmul])
      (fun _ _ _ ↦ DualTensorRing.addHom_ext fun _ _ ↦ by
        simp [mulLeft_tmul, zsmul_eq_mul, op_mul, op_intCast, zsmul_op_smul, zsmul_tmul]))
    (fun _ _ _ ↦ DualTensorRing.addHom_ext fun _ _ ↦ by
      simp only [_root_.LinearMap.mk₂_apply, mulLeft_tmul, SetLike.val_smul,
        _root_.LinearMap.smul_apply, smul_eq_mul, op_mul, mul_smul])).toAddMonoidHom.comp
    equivBalanced.toAddMonoidHom

private lemma mulHom_tmul_tmul (v u : V) (f g : Φ) :
    mulHom (tmul v f) (tmul u g) = tmul (MulOpposite.op (f.1 u) • v) g := by
  simp [mulHom, mulLeft_tmul]

/-- Non-unital ring structure on `DualTensorRing D V Φ` determined by
$(v \otimes f) \cdot (u \otimes g) = (v \cdot f(u)) \otimes g$. -/
instance instNonUnitalRing : NonUnitalRing (DualTensorRing D V Φ) where
  __ := instAddCommGroup
  mul x y :=
    ((TauCeti.BalancedTensorProduct.lift
      (_root_.LinearMap.mk₂ ℤ
        (fun v (f : Φ) ↦
          (TauCeti.BalancedTensorProduct.lift
            (_root_.LinearMap.mk₂ ℤ (fun u (g : Φ) ↦ tmul (MulOpposite.op (f.1 u) • v) g)
              (fun _ _ _ ↦ by simp [map_add, add_smul, add_tmul])
              (fun n u g ↦ by
                simp only [map_zsmul, zsmul_eq_mul, op_mul, op_intCast, zsmul_op_smul, zsmul_tmul])
              (fun _ _ _ ↦ by simp [tmul_add])
              (fun n u g ↦ by simp [tmul_zsmul]))
            (fun d u g ↦ by
              simp only [_root_.LinearMap.mk₂_apply]
              have h1 : f.1 (MulOpposite.op d • u) = f.1 u * d := by
                simp [MulOpposite.smul_eq_mul_unop]
              rw [h1, op_mul, mul_smul, balance])).toAddMonoidHom.comp
            equivBalanced.toAddMonoidHom)
        (fun _ _ _ ↦ DualTensorRing.addHom_ext fun _ _ ↦ by
          simp [smul_add, add_tmul])
        (fun n v f ↦ DualTensorRing.addHom_ext fun u g ↦ by
          simp [zsmul_comm_op, zsmul_tmul])
        (fun _ _ _ ↦ DualTensorRing.addHom_ext fun _ _ ↦ by
          simp [op_add, add_smul, add_tmul])
        (fun n v f ↦ DualTensorRing.addHom_ext fun u g ↦ by
          simp [zsmul_eq_mul, op_mul, op_intCast, zsmul_op_smul, zsmul_tmul]))
      (fun _ _ _ ↦ DualTensorRing.addHom_ext fun _ _ ↦ by
        simp only [_root_.LinearMap.mk₂_apply, AddMonoidHom.coe_comp, Function.comp_apply,
          AddEquiv.coe_toAddMonoidHom, equivBalanced_tmul, _root_.LinearMap.toAddMonoidHom_coe,
          TauCeti.BalancedTensorProduct.lift_tmul, SetLike.val_smul, _root_.LinearMap.smul_apply,
          smul_eq_mul, op_mul, mul_smul])).toAddMonoidHom.comp equivBalanced.toAddMonoidHom) x y
  left_distrib x y z := by
    change mulHom x (y + z) = mulHom x y + mulHom x z
    exact map_add (mulHom x) y z
  right_distrib x y z := by
    change mulHom (x + y) z = mulHom x z + mulHom y z
    rw [map_add]; rfl
  zero_mul x := by
    change mulHom 0 x = 0; simp
  mul_zero x := by
    change mulHom x 0 = 0; simp
  mul_assoc x y z := by
    change mulHom (mulHom x y) z = mulHom x (mulHom y z)
    induction x with
    | tmul v₁ f₁ =>
      induction y with
      | tmul v₂ f₂ =>
        induction z with
        | tmul v₃ f₃ =>
          simp only [mulHom_tmul_tmul]
          have hf₁ : f₁.1 (MulOpposite.op (f₂.1 v₃) • v₂) = f₁.1 v₂ * f₂.1 v₃ := by
            simp [MulOpposite.smul_eq_mul_unop]
          rw [hf₁, op_mul, mul_smul]
        | add _ _ hz₁ hz₂ => simp only [map_add] at hz₁ hz₂ ⊢; rw [hz₁, hz₂]
      | add _ _ hy₁ hy₂ => simp only [map_add, AddMonoidHom.add_apply] at hy₁ hy₂ ⊢; rw [hy₁, hy₂]
    | add _ _ hx₁ hx₂ => simp only [map_add, AddMonoidHom.add_apply] at hx₁ hx₂ ⊢; rw [hx₁, hx₂]

private lemma mul_eq_mulHom (x y : DualTensorRing D V Φ) : x * y = mulHom x y := rfl

/-- Multiplication of pure tensors in `DualTensorRing D V Φ` obeys
$(v \otimes f) \cdot (u \otimes g) = (v \cdot f(u)) \otimes g$. -/
@[simp] theorem tmul_mul_tmul (v u : V) (f g : Φ) :
    tmul v f * tmul u g = tmul (MulOpposite.op (f.1 u) • v) g := by
  rw [mul_eq_mulHom, mulHom_tmul_tmul]

end

end DualTensorRing

section DualTensorRingEquiv

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
  (Φ : Submodule D (V →ₗ[Dᵐᵒᵖ] D))

/-- The canonical evaluation map `DualTensorRing D V Φ →+ _root_.Module.End Dᵐᵒᵖ V` sending
`v ⊗ f` to `rightTransvection v f.1`. -/
def DualTensorRing.toEnd : DualTensorRing D V Φ →+ _root_.Module.End Dᵐᵒᵖ V :=
  (TauCeti.BalancedTensorProduct.lift
    (_root_.LinearMap.mk₂ ℤ (fun v (f : Φ) ↦ rightTransvection v f.1)
      (fun v₁ v₂ f ↦ rightTransvection_add_left v₁ v₂ f.1)
      (fun _ _ _ ↦ by
        ext u; rw [rightTransvection_apply, _root_.LinearMap.smul_apply, rightTransvection_apply,
          ← DualTensorRing.zsmul_comm_op])
      (fun v f₁ f₂ ↦ rightTransvection_add_right v f₁.1 f₂.1)
      (fun n v f ↦ by
        ext u; change MulOpposite.op ((n • f.1) u) • v = n • rightTransvection v f.1 u
        rw [_root_.LinearMap.smul_apply, rightTransvection_apply, zsmul_eq_mul, op_mul, op_intCast,
          DualTensorRing.zsmul_op_smul]))
    (fun d v f ↦ by
      simp only [_root_.LinearMap.mk₂_apply]
      exact rightTransvection_smul_balance d v f.1)).toAddMonoidHom.comp
    DualTensorRing.equivBalanced.toAddMonoidHom

/-- Evaluating `DualTensorRing.toEnd` on a pure tensor gives the corresponding right
transvection. -/
@[simp] theorem DualTensorRing.toEnd_tmul (v : V) (f : Φ) :
    DualTensorRing.toEnd Φ (.tmul v f) = rightTransvection v f.1 := by
  dsimp only [DualTensorRing.toEnd, AddMonoidHom.comp_apply, _root_.LinearMap.toAddMonoidHom_coe,
    AddEquiv.toAddMonoidHom_eq_coe, AddEquiv.coe_toAddMonoidHom, DualTensorRing.equivBalanced_tmul]
  exact TauCeti.BalancedTensorProduct.lift_tmul _ _ v f

/-- Pointwise evaluation of `DualTensorRing.toEnd` on a pure tensor. -/
theorem DualTensorRing.toEnd_apply (v : V) (f : Φ) (u : V) :
    DualTensorRing.toEnd Φ (.tmul v f) u = MulOpposite.op (f.1 u) • v := by
  rw [DualTensorRing.toEnd_tmul, rightTransvection_apply]

/-- The canonical non-unital ring homomorphism
`DualTensorRing D V Φ →ₙ+* subspaceFinitarySubring D V Φ`. -/
def DualTensorRing.toSubspaceFinitary :
    DualTensorRing D V Φ →ₙ+* subspaceFinitarySubring D V Φ where
  toFun x := ⟨DualTensorRing.toEnd Φ x, by
    induction x with
    | tmul v f =>
      rw [DualTensorRing.toEnd_tmul]; exact rightTransvection_mem_subspaceFinitarySubring Φ v f.2
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy⟩
  map_zero' := Subtype.ext <| (DualTensorRing.toEnd Φ).map_zero
  map_add' _ _ := Subtype.ext <| (DualTensorRing.toEnd Φ).map_add _ _
  map_mul' x y := Subtype.ext <| by
    change DualTensorRing.toEnd Φ (x * y) =
      DualTensorRing.toEnd Φ x * DualTensorRing.toEnd Φ y
    induction x with
    | tmul _ _ =>
      induction y with
      | tmul _ _ => simp
      | add _ _ hy₁ hy₂ =>
        rw [mul_add, map_add, hy₁, hy₂, map_add, mul_add]
    | add _ _ hx₁ hx₂ =>
      rw [add_mul, map_add, hx₁, hx₂, map_add, add_mul]

/-- Coercion of `DualTensorRing.toSubspaceFinitary` to `_root_.Module.End Dᵐᵒᵖ V` agrees with
`DualTensorRing.toEnd`. -/
theorem DualTensorRing.toSubspaceFinitary_apply (x : DualTensorRing D V Φ) :
    (DualTensorRing.toSubspaceFinitary Φ x : _root_.Module.End Dᵐᵒᵖ V) =
      DualTensorRing.toEnd Φ x := by rfl

/-- Bijectivity of `DualTensorRing.toSubspaceFinitary`, proved via coordinates on a right
$D$-basis of $V$. -/
theorem DualTensorRing.toSubspaceFinitary_bijective :
    Function.Bijective (DualTensorRing.toSubspaceFinitary Φ) := by
  classical
  refine ⟨fun x y hxy ↦ ?_, fun ⟨T, hT⟩ ↦ ?_⟩
  · rw [← sub_eq_zero]; set z := x - y
    have hz : DualTensorRing.toEnd Φ z = 0 :=
      congrArg Subtype.val (show DualTensorRing.toSubspaceFinitary Φ z = 0 by
        rw [show z = x - y from rfl, map_sub, sub_eq_zero.mpr hxy])
    let b := _root_.Module.Basis.ofVectorSpace Dᵐᵒᵖ V
    set c := b.balancedTensorProductEquiv (k := ℤ) (A := D) (N := Φ) z.toBalanced
    have hz_eq : z = c.sum fun i f ↦ DualTensorRing.tmul (b i) f := DualTensorRing.ext <| by
      rw [← (b.balancedTensorProductEquiv (k := ℤ) (A := D) (N := Φ)).symm_apply_apply z.toBalanced,
        b.balancedTensorProductEquiv_symm_apply (k := ℤ) (A := D) (N := Φ) c, Finsupp.sum,
        Finsupp.sum]
      change (∑ a ∈ c.support, TauCeti.BalancedTensorProduct.tmul ℤ D (b a) (c a)) =
        DualTensorRing.equivBalanced (∑ x ∈ c.support, DualTensorRing.tmul (b x) (c x))
      rw [map_sum]
      simp
    have hsum_end : (∑ i ∈ c.support, rightTransvection (b i) (c i).1) = 0 := by
      have hmap := congrArg (DualTensorRing.toEnd Φ) hz_eq
      rw [hz, Finsupp.sum, map_sum] at hmap
      simpa using hmap.symm
    have hc_zero : c = 0 := by
      ext i u
      by_cases hi : i ∈ c.support
      · have heval := _root_.LinearMap.congr_fun hsum_end u
        simp only [_root_.LinearMap.sum_apply, rightTransvection_apply,
          _root_.LinearMap.zero_apply] at heval
        exact congrArg MulOpposite.unop (linearIndependent_iff'.mp b.linearIndependent c.support
          (fun j ↦ MulOpposite.op ((c j).1 u)) heval i hi)
      · simp [Finsupp.notMem_support_iff.mp hi]
    exact DualTensorRing.ext <| (b.balancedTensorProductEquiv (k := ℤ) (A := D) (N := Φ)).injective
      (by simpa [c] using hc_zero)
  · suffices h : ∀ S ∈ subspaceFinitarySubring D V Φ,
        ∃ x : DualTensorRing D V Φ, DualTensorRing.toEnd Φ x = S from
      let ⟨x, hx⟩ := h T hT; ⟨x, Subtype.ext hx⟩
    intro S hS
    rw [← NonUnitalSubring.mem_toAddSubgroup, subspaceFinitarySubring_eq_addSubgroupClosure] at hS
    induction hS using AddSubgroup.closure_induction with
    | mem S hS => obtain ⟨v, f, hf, rfl⟩ := hS; exact ⟨DualTensorRing.tmul v ⟨f, hf⟩, by simp⟩
    | zero => exact ⟨0, map_zero _⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨x₁, hx₁⟩ := ih₁; obtain ⟨x₂, hx₂⟩ := ih₂; exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩
    | neg _ _ ih => obtain ⟨x, hx⟩ := ih; exact ⟨-x, by rw [map_neg, hx]⟩

/-- The canonical ring isomorphism `DualTensorRing D V Φ ≃+* subspaceFinitarySubring D V Φ`
sending `v ⊗ f` to `rightTransvection v f.1`. -/
noncomputable def dualTensorRingEquivSubspaceFinitary :
    DualTensorRing D V Φ ≃+* subspaceFinitarySubring D V Φ :=
  RingEquiv.ofBijective (DualTensorRing.toSubspaceFinitary Φ)
    (DualTensorRing.toSubspaceFinitary_bijective Φ)

/-- Pointwise evaluation of `dualTensorRingEquivSubspaceFinitary` agrees with
`DualTensorRing.toSubspaceFinitary`. -/
theorem dualTensorRingEquivSubspaceFinitary_apply (x : DualTensorRing D V Φ) :
    dualTensorRingEquivSubspaceFinitary Φ x = DualTensorRing.toSubspaceFinitary Φ x := by rfl

/-- Evaluating `dualTensorRingEquivSubspaceFinitary` on a pure tensor gives the corresponding
right transvection. -/
@[simp] theorem coe_dualTensorRingEquivSubspaceFinitary_tmul (v : V) (f : Φ) :
    (dualTensorRingEquivSubspaceFinitary Φ (.tmul v f) : _root_.Module.End Dᵐᵒᵖ V) =
      rightTransvection v f.1 := by exact DualTensorRing.toEnd_tmul Φ v f

/-- The canonical ring isomorphism `DualTensorRing D V ⊤ ≃+* finitarySubring D V`. -/
noncomputable def dualTensorRingEquivFinitary :
    DualTensorRing D V ⊤ ≃+* finitarySubring D V :=
  (dualTensorRingEquivSubspaceFinitary (D := D) (V := V) ⊤).trans
    (RingEquiv.nonUnitalSubringCongr subspaceFinitarySubring_top_eq_finitarySubring)

/-- Pointwise evaluation of `dualTensorRingEquivFinitary` in `_root_.Module.End Dᵐᵒᵖ V` agrees with
`DualTensorRing.toEnd ⊤`. -/
theorem dualTensorRingEquivFinitary_apply (x : DualTensorRing D V ⊤) :
    (dualTensorRingEquivFinitary x : _root_.Module.End Dᵐᵒᵖ V) = DualTensorRing.toEnd ⊤ x := by rfl

/-- Evaluating `dualTensorRingEquivFinitary` on a pure tensor gives the corresponding right
transvection. -/
@[simp] theorem coe_dualTensorRingEquivFinitary_tmul (v : V)
    (f : (⊤ : Submodule D (V →ₗ[Dᵐᵒᵖ] D))) :
    (dualTensorRingEquivFinitary (D := D) (V := V) (.tmul v f) : _root_.Module.End Dᵐᵒᵖ V) =
      rightTransvection v f.1 := by exact coe_dualTensorRingEquivSubspaceFinitary_tmul ⊤ v f

end DualTensorRingEquiv

/-! ### Field specialization: finitary subalgebras and dual-tensor algebras -/

section FieldSubalgebras

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]

/-- Over a field $K$, the non-unital $K$-subalgebra of finitary endomorphisms of $V$. -/
def finitarySubalgebra : NonUnitalSubalgebra K (_root_.Module.End K V) where
  carrier := {T | IsFinitary T}
  zero_mem' := PaperLib.LinearMap.isFinitary_zero
  add_mem' h₁ h₂ := h₁.add h₂
  mul_mem' {_ T₂} h₁ _ := by
    rw [mul_eq_comp]; exact PaperLib.LinearMap.IsFinitary.comp_right h₁ T₂
  smul_mem' c _ h := PaperLib.LinearMap.IsFinitary.smul h c

/-- Definitional unfolding of `PaperLib.Module.End.finitarySubalgebra` as a set of
endomorphisms. -/
theorem finitarySubalgebra_def :
    (finitarySubalgebra K V : Set (_root_.Module.End K V)) = {T | IsFinitary T} := by rfl

variable {K V}

/-- Membership in `PaperLib.Module.End.finitarySubalgebra K V` is finitariness of the
endomorphism. -/
@[simp, grind =] theorem mem_finitarySubalgebra_iff {T : _root_.Module.End K V} :
    T ∈ finitarySubalgebra K V ↔ IsFinitary T := by rfl

/-- Every rank-one endomorphism `f.smulRight v` belongs to
`PaperLib.Module.End.finitarySubalgebra K V`. -/
theorem smulRight_mem_finitarySubalgebra (f : _root_.Module.Dual K V) (v : V) :
    (f.smulRight v : _root_.Module.End K V) ∈ finitarySubalgebra K V := by
  exact PaperLib.LinearMap.isFinitary_smulRight f v

variable (K V)

/-- Given a dual subspace $\Phi \le \mathrm{Dual}_K(V)$, the non-unital $K$-subalgebra generated by
rank-one endomorphisms `f.smulRight v` with `f ∈ Φ`. -/
def subspaceFinitarySubalgebra (Φ : Submodule K (_root_.Module.Dual K V)) :
    NonUnitalSubalgebra K (_root_.Module.End K V) :=
  NonUnitalAlgebra.adjoin K
    {T : _root_.Module.End K V | ∃ v : V, ∃ f ∈ Φ, T = f.smulRight v}

variable {K V}

/-- Definitional unfolding of `PaperLib.Module.End.subspaceFinitarySubalgebra`. -/
theorem subspaceFinitarySubalgebra_def (Φ : Submodule K (_root_.Module.Dual K V)) :
    subspaceFinitarySubalgebra K V Φ =
      NonUnitalAlgebra.adjoin K
        {T : _root_.Module.End K V | ∃ v : V, ∃ f ∈ Φ, T = f.smulRight v} := by rfl

/-- Every rank-one operator `f.smulRight v` with `f ∈ Φ` belongs to
`PaperLib.Module.End.subspaceFinitarySubalgebra K V Φ`. -/
theorem smulRight_mem_subspaceFinitarySubalgebra (Φ : Submodule K (_root_.Module.Dual K V))
    (v : V) {f : _root_.Module.Dual K V} (hf : f ∈ Φ) :
    (f.smulRight v : _root_.Module.End K V) ∈ subspaceFinitarySubalgebra K V Φ :=
  NonUnitalAlgebra.subset_adjoin K ⟨v, f, hf, rfl⟩

/-- The underlying $K$-submodule of `subspaceFinitarySubalgebra K V Φ` equals the $K$-linear span
of the rank-one generators `{T | ∃ v, ∃ f ∈ Φ, T = f.smulRight v}`. -/
theorem subspaceFinitarySubalgebra_eq_span (Φ : Submodule K (_root_.Module.Dual K V)) :
    (subspaceFinitarySubalgebra K V Φ).toSubmodule =
      Submodule.span K {T : _root_.Module.End K V | ∃ v : V, ∃ f ∈ Φ, T = f.smulRight v} := by
  let S : Set (_root_.Module.End K V) := {T | ∃ v : V, ∃ f ∈ Φ, T = f.smulRight v}
  have hS_mul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
    rintro _ ⟨v₁, f₁, _, rfl⟩ _ ⟨v₂, f₂, hf₂, rfl⟩
    refine ⟨v₁, f₁ v₂ • f₂, Φ.smul_mem _ hf₂, ?_⟩
    rw [smulRight_mul_smulRight_eq_smul]; ext x; simp [smul_smul]
  have hclosure_eq : (Subsemigroup.closure S : Set (_root_.Module.End K V)) = S := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) Subsemigroup.subset_closure
    induction hx using Subsemigroup.closure_induction with
    | mem _ h => exact h
    | mul _ _ _ _ ha hb => exact hS_mul _ ha _ hb
  rw [subspaceFinitarySubalgebra_def, NonUnitalAlgebra.adjoin_eq_span, hclosure_eq]

/-- Every subspace-generated finitary subalgebra is contained in `finitarySubalgebra K V`. -/
theorem subspaceFinitarySubalgebra_le_finitarySubalgebra
    (Φ : Submodule K (_root_.Module.Dual K V)) :
    subspaceFinitarySubalgebra K V Φ ≤ finitarySubalgebra K V := by
  rw [subspaceFinitarySubalgebra_def, NonUnitalAlgebra.adjoin_le_iff]
  rintro _ ⟨v, f, _, rfl⟩; exact smulRight_mem_finitarySubalgebra f v

/-- Taking $\Phi = \top$ recovers the full finitary subalgebra
`PaperLib.Module.End.finitarySubalgebra K V`. -/
theorem subspaceFinitarySubalgebra_top_eq_finitarySubalgebra :
    subspaceFinitarySubalgebra K V ⊤ = finitarySubalgebra K V := by
  refine le_antisymm (subspaceFinitarySubalgebra_le_finitarySubalgebra ⊤) fun T hT ↦ ?_
  have : _root_.Module.Finite K (_root_.LinearMap.range T) := mem_finitarySubalgebra_iff.mp hT
  let b := _root_.Module.finBasis K (_root_.LinearMap.range T)
  let f := fun i ↦ (b.coord i).comp T.rangeRestrict
  have hsum : T = ∑ i, (f i).smulRight (b i : V) := by
    ext u
    have hrepr := (congrArg Subtype.val (b.sum_repr (T.rangeRestrict u))).symm
    change T u = ↑(∑ i, (b.coord i (T.rangeRestrict u)) • b i) at hrepr
    rw [hrepr, Submodule.coe_sum]; simp [f]
  rw [hsum]
  exact sum_mem fun i _ ↦ smulRight_mem_subspaceFinitarySubalgebra ⊤ (b i : V) trivial

/-- Any nonzero subspace $\Phi \le \mathrm{Dual}_K(V)$ contains a functional attaining $1$ on some
vector in $V$. -/
theorem exists_apply_eq_one_of_ne_bot {Φ : Submodule K (_root_.Module.Dual K V)} (hΦ : Φ ≠ ⊥) :
    ∃ v : V, ∃ f ∈ Φ, f v = 1 := by
  obtain ⟨f, hf, hfne⟩ := (Submodule.ne_bot_iff Φ).mp hΦ
  have hex : ∃ u : V, f u ≠ 0 := by
    by_contra hzero; push Not at hzero; exact hfne (_root_.LinearMap.ext hzero)
  obtain ⟨u, hu⟩ := hex
  exact ⟨(f u)⁻¹ • u, f, hf, by simp [inv_mul_cancel₀ hu]⟩

end FieldSubalgebras

/-! ### Dual-tensor non-unital algebras over fields -/

/-- The dual-tensor algebra $V \otimes_K \Phi$ of a $K$-vector space $V$ and a dual subspace
$\Phi \le \mathrm{Dual}_K(V)$, carried by $V \otimes_K \Phi$. -/
@[ext]
structure DualTensorAlgebra (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (Φ : Submodule K (_root_.Module.Dual K V)) where
  /-- The underlying tensor in `V ⊗[K] Φ`. -/
  toTensor : V ⊗[K] Φ

namespace DualTensorAlgebra

section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {Φ : Submodule K (_root_.Module.Dual K V)}

/-- A pure tensor $v \otimes f$ in `PaperLib.Module.End.DualTensorAlgebra K V Φ`. -/
def tmul (v : V) (f : Φ) : DualTensorAlgebra K V Φ := ⟨v ⊗ₜ[K] f⟩

/-- Definitional unfolding of `DualTensorAlgebra.tmul`. -/
theorem tmul_def (v : V) (f : Φ) : tmul v f = ⟨v ⊗ₜ[K] f⟩ := by rfl

private def mulBilinear : (V ⊗[K] Φ) →ₗ[K] (V ⊗[K] Φ) →ₗ[K] (V ⊗[K] Φ) :=
  TensorProduct.lift <|
    _root_.LinearMap.mk₂ K
      (fun v (f : Φ) ↦ TensorProduct.lift <|
        _root_.LinearMap.mk₂ K (fun u (g : Φ) ↦ f.1 u • (v ⊗ₜ[K] g))
          (fun _ _ _ ↦ by simp [map_add, add_smul]) (fun _ _ _ ↦ by simp [map_smul, smul_smul])
          (fun _ _ _ ↦ by simp [TensorProduct.tmul_add, smul_add])
          (fun _ _ _ ↦ by rw [TensorProduct.tmul_smul, smul_comm]))
      (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.add_tmul, smul_add])
      (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
        simp only [_root_.LinearMap.smul_apply, TensorProduct.lift.tmul,
          _root_.LinearMap.mk₂_apply, TensorProduct.smul_tmul']; rw [smul_comm])
      (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [add_smul])
      (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [smul_smul])

@[simp] private lemma mulBilinear_tmul_tmul (v u : V) (f g : Φ) :
    mulBilinear (v ⊗ₜ[K] f) (u ⊗ₜ[K] g) = f.1 u • (v ⊗ₜ[K] g) := by
  simp [mulBilinear]

/-- Additive group structure on `DualTensorAlgebra K V Φ` induced by `toTensor`. -/
instance instAddCommGroup : AddCommGroup (DualTensorAlgebra K V Φ) where
  add x y := ⟨x.1 + y.1⟩
  add_assoc _ _ _ := DualTensorAlgebra.ext <| add_assoc _ _ _
  zero := ⟨0⟩
  zero_add _ := DualTensorAlgebra.ext <| zero_add _
  add_zero _ := DualTensorAlgebra.ext <| add_zero _
  nsmul n x := ⟨n • x.1⟩
  nsmul_zero _ := DualTensorAlgebra.ext <| zero_nsmul _
  nsmul_succ _ _ := DualTensorAlgebra.ext <| succ_nsmul _ _
  neg x := ⟨-x.1⟩
  sub x y := ⟨x.1 - y.1⟩
  sub_eq_add_neg _ _ := DualTensorAlgebra.ext <| sub_eq_add_neg _ _
  zsmul n x := ⟨n • x.1⟩
  zsmul_zero' _ := DualTensorAlgebra.ext <| zero_zsmul _
  zsmul_succ' n x := DualTensorAlgebra.ext <| by
    change ((n : ℤ) + 1) • x.1 = (n : ℤ) • x.1 + x.1; rw [add_zsmul, one_zsmul]
  zsmul_neg' n x := DualTensorAlgebra.ext <| by
    change Int.negSucc n • x.1 = -(((n : ℤ) + 1) • x.1); rw [Int.negSucc_eq, neg_zsmul, add_comm]
  neg_add_cancel _ := DualTensorAlgebra.ext <| neg_add_cancel _
  add_comm _ _ := DualTensorAlgebra.ext <| add_comm _ _

/-- Non-unital ring structure on `DualTensorAlgebra K V Φ` with product
$(v \otimes f) \cdot (u \otimes g) = f(u) \cdot (v \otimes g)$. -/
instance instNonUnitalRing : NonUnitalRing (DualTensorAlgebra K V Φ) where
  __ := instAddCommGroup
  mul x y :=
    ⟨(TensorProduct.lift <|
      _root_.LinearMap.mk₂ K
        (fun v (f : Φ) ↦ TensorProduct.lift <|
          _root_.LinearMap.mk₂ K (fun u (g : Φ) ↦ f.1 u • (v ⊗ₜ[K] g))
            (fun _ _ _ ↦ by simp [map_add, add_smul]) (fun _ _ _ ↦ by simp [map_smul, smul_smul])
            (fun _ _ _ ↦ by simp [TensorProduct.tmul_add, smul_add])
            (fun _ _ _ ↦ by rw [TensorProduct.tmul_smul, smul_comm]))
        (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.add_tmul, smul_add])
        (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
          simp only [_root_.LinearMap.smul_apply, TensorProduct.lift.tmul,
            _root_.LinearMap.mk₂_apply, TensorProduct.smul_tmul']; rw [smul_comm])
        (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [add_smul])
        (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [smul_smul])) x.1 y.1⟩
  left_distrib x y z := by
    exact DualTensorAlgebra.ext <| map_add (mulBilinear x.1) y.1 z.1
  right_distrib x y z := by
    refine DualTensorAlgebra.ext ?_
    change mulBilinear (x.1 + y.1) z.1 = mulBilinear x.1 z.1 + mulBilinear y.1 z.1
    rw [map_add, _root_.LinearMap.add_apply]
  zero_mul x := by
    refine DualTensorAlgebra.ext ?_
    change mulBilinear 0 x.1 = 0; simp
  mul_zero x := by
    refine DualTensorAlgebra.ext ?_
    change mulBilinear x.1 0 = 0; simp
  mul_assoc x y z := by
    refine DualTensorAlgebra.ext ?_
    change mulBilinear (mulBilinear x.1 y.1) z.1 = mulBilinear x.1 (mulBilinear y.1 z.1)
    induction x.1 using TensorProduct.inductionOn with
    | tmul v₁ f₁ =>
      induction y.1 using TensorProduct.inductionOn with
      | tmul v₂ f₂ =>
        induction z.1 using TensorProduct.inductionOn with
        | tmul v₃ f₃ =>
          simp only [mulBilinear_tmul_tmul, map_smul, _root_.LinearMap.smul_apply, smul_smul,
            mul_comm (f₁.1 v₂) (f₂.1 v₃)]
        | add _ _ hz₁ hz₂ => simp only [map_add] at hz₁ hz₂ ⊢; rw [hz₁, hz₂]
      | add _ _ hy₁ hy₂ =>
        simp only [map_add, _root_.LinearMap.add_apply] at hy₁ hy₂ ⊢; rw [hy₁, hy₂]
    | add _ _ hx₁ hx₂ =>
      simp only [map_add, _root_.LinearMap.add_apply] at hx₁ hx₂ ⊢; rw [hx₁, hx₂]

instance instInhabited : Inhabited (DualTensorAlgebra K V Φ) := ⟨0⟩

instance instModule : Module K (DualTensorAlgebra K V Φ) where
  smul c x := ⟨c • x.1⟩
  one_smul x := DualTensorAlgebra.ext <| one_smul K x.1
  mul_smul c₁ c₂ x := DualTensorAlgebra.ext <| mul_smul c₁ c₂ x.1
  smul_zero c := DualTensorAlgebra.ext <| smul_zero c
  smul_add c x y := DualTensorAlgebra.ext <| smul_add c x.1 y.1
  add_smul c₁ c₂ x := DualTensorAlgebra.ext <| add_smul c₁ c₂ x.1
  zero_smul x := DualTensorAlgebra.ext <| zero_smul K x.1

instance instIsScalarTower :
    IsScalarTower K (DualTensorAlgebra K V Φ) (DualTensorAlgebra K V Φ) where
  smul_assoc c x y := by
    refine DualTensorAlgebra.ext ?_
    change mulBilinear (c • x.1) y.1 = c • mulBilinear x.1 y.1
    rw [map_smul, _root_.LinearMap.smul_apply]

instance instSMulCommClass :
    SMulCommClass K (DualTensorAlgebra K V Φ) (DualTensorAlgebra K V Φ) where
  smul_comm c x y := by
    refine DualTensorAlgebra.ext ?_
    change c • mulBilinear x.1 y.1 = mulBilinear x.1 (c • y.1)
    rw [map_smul]

@[simp] theorem toTensor_zero : (0 : DualTensorAlgebra K V Φ).toTensor = 0 := by rfl

@[simp] theorem toTensor_add (x y : DualTensorAlgebra K V Φ) :
    (x + y).toTensor = x.toTensor + y.toTensor := by rfl

@[simp] theorem toTensor_neg (x : DualTensorAlgebra K V Φ) : (-x).toTensor = -x.toTensor := by rfl

@[simp] theorem toTensor_sub (x y : DualTensorAlgebra K V Φ) :
    (x - y).toTensor = x.toTensor - y.toTensor := by rfl

@[simp] theorem toTensor_smul (c : K) (x : DualTensorAlgebra K V Φ) :
    (c • x).toTensor = c • x.toTensor := by rfl

@[simp] theorem toTensor_tmul (v : V) (f : Φ) : (tmul v f).toTensor = v ⊗ₜ[K] f := by rfl

/-- The canonical $K$-linear equivalence `DualTensorAlgebra K V Φ ≃ₗ[K] V ⊗[K] Φ`. -/
@[expose] def equivTensor : DualTensorAlgebra K V Φ ≃ₗ[K] V ⊗[K] Φ :=
  ⟨⟨⟨toTensor, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Pointwise evaluation of `DualTensorAlgebra.equivTensor`. -/
theorem equivTensor_apply (x : DualTensorAlgebra K V Φ) : equivTensor x = x.toTensor := by rfl

/-- Inverse evaluation of `DualTensorAlgebra.equivTensor`. -/
theorem equivTensor_symm_apply (z : V ⊗[K] Φ) : equivTensor.symm z = ⟨z⟩ := by rfl

/-- `DualTensorAlgebra.equivTensor` sends `tmul v f` to `v ⊗ₜ[K] f`. -/
@[simp] theorem equivTensor_tmul (v : V) (f : Φ) :
    equivTensor (tmul v f) = v ⊗ₜ[K] f := by rfl

/-- `DualTensorAlgebra.equivTensor.symm` sends `v ⊗ₜ[K] f` to `tmul v f`. -/
@[simp] theorem equivTensor_symm_tmul (v : V) (f : Φ) :
    equivTensor.symm (v ⊗ₜ[K] f) = tmul v f := by rfl

/-- `0 ⊗ f = 0` in `DualTensorAlgebra`. -/
@[simp] theorem zero_tmul (f : Φ) : tmul (0 : V) f = 0 := by
  exact DualTensorAlgebra.ext <| by simp [toTensor_tmul]

/-- `v ⊗ 0 = 0` in `DualTensorAlgebra`. -/
@[simp] theorem tmul_zero (v : V) : tmul v (0 : Φ) = 0 := by
  exact DualTensorAlgebra.ext <| by simp [toTensor_tmul]

/-- Left scalar pull-out for `DualTensorAlgebra.tmul`. -/
@[simp] theorem smul_tmul (c : K) (v : V) (f : Φ) : tmul (c • v) f = c • tmul v f := by
  exact DualTensorAlgebra.ext <| by
    rw [toTensor_tmul, toTensor_smul, toTensor_tmul, TensorProduct.smul_tmul']

/-- Right scalar pull-out for `DualTensorAlgebra.tmul`. -/
@[simp] theorem tmul_smul (c : K) (v : V) (f : Φ) : tmul v (c • f) = c • tmul v f := by
  exact DualTensorAlgebra.ext <| by
    simp [toTensor_tmul]

/-- Left additivity of `DualTensorAlgebra.tmul`. -/
theorem add_tmul (v₁ v₂ : V) (f : Φ) : tmul (v₁ + v₂) f = tmul v₁ f + tmul v₂ f := by
  exact DualTensorAlgebra.ext <| by
    simpa [toTensor_tmul] using TensorProduct.add_tmul v₁ v₂ f

/-- Right additivity of `DualTensorAlgebra.tmul`. -/
theorem tmul_add (v : V) (f₁ f₂ : Φ) : tmul v (f₁ + f₂) = tmul v f₁ + tmul v f₂ := by
  exact DualTensorAlgebra.ext <| by
    simpa [toTensor_tmul] using TensorProduct.tmul_add v f₁ f₂

/-- Induction principle on `DualTensorAlgebra K V Φ` via pure tensors and addition. -/
@[elab_as_elim, induction_eliminator]
theorem inductionOn {motive : DualTensorAlgebra K V Φ → Prop} (x : DualTensorAlgebra K V Φ)
    (tmul : ∀ v f, motive (tmul v f))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  rcases x with ⟨z⟩
  induction z using TensorProduct.inductionOn with
  | tmul v f => exact tmul v f
  | add a b ha hb => exact add ⟨a⟩ ⟨b⟩ ha hb

/-- Multiplication of pure tensors in `DualTensorAlgebra K V Φ` obeys
$(v \otimes f) \cdot (u \otimes g) = f(u) \cdot (v \otimes g)$. -/
@[simp] theorem tmul_mul_tmul (v u : V) (f g : Φ) :
    tmul v f * tmul u g = f.1 u • tmul v g := by
  exact DualTensorAlgebra.ext <| by
    change mulBilinear (v ⊗ₜ[K] f) (u ⊗ₜ[K] g) = f.1 u • (v ⊗ₜ[K] g)
    exact mulBilinear_tmul_tmul v u f g

end

end DualTensorAlgebra

section DualTensorAlgebraEquiv

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (Φ : Submodule K (_root_.Module.Dual K V))

/-- The canonical evaluation linear map `DualTensorAlgebra K V Φ →ₗ[K] _root_.Module.End K V`
sending `v ⊗ f` to `f.1.smulRight v`. -/
def DualTensorAlgebra.toEnd : DualTensorAlgebra K V Φ →ₗ[K] _root_.Module.End K V :=
  (TensorProduct.lift <|
    _root_.LinearMap.mk₂ K (fun v (f : Φ) ↦ (f.1.smulRight v : _root_.Module.End K V))
      (fun _ _ _ ↦ by ext u; simp [smul_add])
      (fun _ _ _ ↦ by ext u; rw [_root_.LinearMap.smulRight_apply, _root_.LinearMap.smul_apply,
        _root_.LinearMap.smulRight_apply, smul_comm])
      (fun _ _ _ ↦ by ext u; simp [add_smul])
      (fun _ _ _ ↦ by ext u; simp [smul_smul])).comp DualTensorAlgebra.equivTensor.toLinearMap

/-- Evaluating `DualTensorAlgebra.toEnd` on a pure tensor gives the corresponding rank-one
endomorphism. -/
@[simp] theorem DualTensorAlgebra.toEnd_tmul (v : V) (f : Φ) :
    DualTensorAlgebra.toEnd Φ (.tmul v f) = f.1.smulRight v := by simp [DualTensorAlgebra.toEnd]

/-- Pointwise evaluation of `DualTensorAlgebra.toEnd` on a pure tensor. -/
theorem DualTensorAlgebra.toEnd_apply (v : V) (f : Φ) (u : V) :
    DualTensorAlgebra.toEnd Φ (.tmul v f) u = f.1 u • v := by
  rw [DualTensorAlgebra.toEnd_tmul, _root_.LinearMap.smulRight_apply]

/-- The canonical non-unital $K$-algebra homomorphism
`DualTensorAlgebra K V Φ →ₙₐ[K] subspaceFinitarySubalgebra K V Φ`. -/
def DualTensorAlgebra.toSubspaceFinitary :
    DualTensorAlgebra K V Φ →ₙₐ[K] subspaceFinitarySubalgebra K V Φ where
  toFun x := ⟨DualTensorAlgebra.toEnd Φ x, by
    induction x with
    | tmul v f =>
      rw [DualTensorAlgebra.toEnd_tmul]; exact smulRight_mem_subspaceFinitarySubalgebra Φ v f.2
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy⟩
  map_zero' := Subtype.ext <| by simp
  map_add' _ _ := Subtype.ext <| by simp
  map_mul' x y := Subtype.ext <| by
    change DualTensorAlgebra.toEnd Φ (x * y) =
      DualTensorAlgebra.toEnd Φ x * DualTensorAlgebra.toEnd Φ y
    induction x with
    | tmul _ _ =>
      induction y with
      | tmul _ _ =>
        rw [DualTensorAlgebra.tmul_mul_tmul, map_smul, DualTensorAlgebra.toEnd_tmul,
          DualTensorAlgebra.toEnd_tmul, DualTensorAlgebra.toEnd_tmul,
          smulRight_mul_smulRight_eq_smul]
      | add _ _ hy₁ hy₂ => rw [mul_add, map_add, hy₁, hy₂, map_add, mul_add]
    | add _ _ hx₁ hx₂ => rw [add_mul, map_add, hx₁, hx₂, map_add, add_mul]
  map_smul' _ _ := Subtype.ext <| by simp

/-- Coercion of `DualTensorAlgebra.toSubspaceFinitary` to `_root_.Module.End K V` agrees with
`DualTensorAlgebra.toEnd`. -/
theorem DualTensorAlgebra.toSubspaceFinitary_apply (x : DualTensorAlgebra K V Φ) :
    (DualTensorAlgebra.toSubspaceFinitary Φ x : _root_.Module.End K V) =
      DualTensorAlgebra.toEnd Φ x := by rfl

/-- Bijectivity of `DualTensorAlgebra.toSubspaceFinitary`, proved via coordinates on a $K$-basis
of $V$. -/
theorem DualTensorAlgebra.toSubspaceFinitary_bijective :
    Function.Bijective (DualTensorAlgebra.toSubspaceFinitary Φ) := by
  classical
  refine ⟨fun x y hxy ↦ ?_, fun ⟨T, hT⟩ ↦ ?_⟩
  · rw [← sub_eq_zero]; set z := x - y
    have hz : DualTensorAlgebra.toEnd Φ z = 0 :=
      congrArg Subtype.val (show DualTensorAlgebra.toSubspaceFinitary Φ z = 0 by
        simpa [z] using sub_eq_zero.mpr hxy)
    let b := _root_.Module.Basis.ofVectorSpace K V
    set c := TensorProduct.equivFinsuppOfBasisLeft b z.toTensor
    have hz_eq : z = c.sum fun i f ↦ DualTensorAlgebra.tmul (b i) f := DualTensorAlgebra.ext <| by
      rw [← (TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply z.toTensor,
        TensorProduct.equivFinsuppOfBasisLeft_symm_apply b c, Finsupp.sum, Finsupp.sum,
        ← DualTensorAlgebra.equivTensor_apply, map_sum]; rfl
    have hsum_end : (∑ i ∈ c.support, ((c i).1.smulRight (b i) : _root_.Module.End K V)) = 0 := by
      have hmap := congrArg (DualTensorAlgebra.toEnd Φ) hz_eq
      rw [hz, Finsupp.sum, map_sum] at hmap; simpa using hmap.symm
    have hc_zero : c = 0 := by
      ext i u
      by_cases hi : i ∈ c.support
      · have heval := _root_.LinearMap.congr_fun hsum_end u
        simp only [_root_.LinearMap.sum_apply, _root_.LinearMap.smulRight_apply,
          _root_.LinearMap.zero_apply] at heval
        exact linearIndependent_iff'.mp b.linearIndependent c.support (fun j ↦ (c j).1 u) heval i hi
      · simp [Finsupp.notMem_support_iff.mp hi]
    exact DualTensorAlgebra.ext <|
      (TensorProduct.equivFinsuppOfBasisLeft b).injective (by simpa [c] using hc_zero)
  · suffices h : ∀ S ∈ subspaceFinitarySubalgebra K V Φ,
        ∃ x : DualTensorAlgebra K V Φ, DualTensorAlgebra.toEnd Φ x = S from
      let ⟨x, hx⟩ := h T hT; ⟨x, Subtype.ext hx⟩
    intro S hS
    rw [← NonUnitalSubalgebra.mem_toSubmodule, subspaceFinitarySubalgebra_eq_span] at hS
    induction hS using Submodule.span_induction with
    | mem S hS => obtain ⟨v, f, hf, rfl⟩ := hS; exact ⟨DualTensorAlgebra.tmul v ⟨f, hf⟩, by simp⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨x₁, hx₁⟩ := ih₁; obtain ⟨x₂, hx₂⟩ := ih₂; exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩
    | smul c _ _ ih => obtain ⟨x, hx⟩ := ih; exact ⟨c • x, by rw [map_smul, hx]⟩

/-- The canonical non-unital $K$-algebra isomorphism
`DualTensorAlgebra K V Φ ≃ₙₐ[K] subspaceFinitarySubalgebra K V Φ`. -/
noncomputable def dualTensorAlgebraEquivFinitary :
    DualTensorAlgebra K V Φ ≃ₙₐ[K] subspaceFinitarySubalgebra K V Φ where
  __ := RingEquiv.ofBijective
    (DualTensorAlgebra.toSubspaceFinitary Φ :
      DualTensorAlgebra K V Φ →ₙ+* subspaceFinitarySubalgebra K V Φ)
    (DualTensorAlgebra.toSubspaceFinitary_bijective Φ)
  map_smul' c x := Subtype.ext <| by
    change DualTensorAlgebra.toEnd Φ (c • x) = c • DualTensorAlgebra.toEnd Φ x; simp

/-- Pointwise evaluation of `dualTensorAlgebraEquivFinitary` agrees with
`DualTensorAlgebra.toSubspaceFinitary`. -/
theorem dualTensorAlgebraEquivFinitary_apply (x : DualTensorAlgebra K V Φ) :
    dualTensorAlgebraEquivFinitary Φ x = DualTensorAlgebra.toSubspaceFinitary Φ x := by rfl

/-- Evaluating `dualTensorAlgebraEquivFinitary` on a pure tensor gives the corresponding
rank-one endomorphism. -/
@[simp] theorem coe_dualTensorAlgebraEquivFinitary_tmul (v : V) (f : Φ) :
    (dualTensorAlgebraEquivFinitary Φ (.tmul v f) : _root_.Module.End K V) = f.1.smulRight v := by
  exact DualTensorAlgebra.toEnd_tmul Φ v f

/-- The canonical non-unital $K$-algebra isomorphism
`DualTensorAlgebra K V ⊤ ≃ₙₐ[K] finitarySubalgebra K V`. -/
noncomputable def dualTensorAlgebraEquivFullFinitary :
    DualTensorAlgebra K V ⊤ ≃ₙₐ[K] finitarySubalgebra K V :=
  (dualTensorAlgebraEquivFinitary (K := K) (V := V) ⊤).trans
    { toFun := fun x ↦ ⟨x.1, le_of_eq
        (subspaceFinitarySubalgebra_top_eq_finitarySubalgebra (K := K) (V := V)) x.2⟩
      invFun := fun x ↦ ⟨x.1, le_of_eq
        (subspaceFinitarySubalgebra_top_eq_finitarySubalgebra (K := K) (V := V)).symm x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Pointwise evaluation of `dualTensorAlgebraEquivFullFinitary` in `_root_.Module.End K V` agrees
with `DualTensorAlgebra.toEnd ⊤`. -/
theorem dualTensorAlgebraEquivFullFinitary_apply (x : DualTensorAlgebra K V ⊤) :
    (dualTensorAlgebraEquivFullFinitary x : _root_.Module.End K V) =
      DualTensorAlgebra.toEnd ⊤ x := by rfl

/-- Evaluating `dualTensorAlgebraEquivFullFinitary` on a pure tensor gives the corresponding
rank-one endomorphism. -/
@[simp] theorem coe_dualTensorAlgebraEquivFullFinitary_tmul (v : V)
    (f : (⊤ : Submodule K (_root_.Module.Dual K V))) :
    (dualTensorAlgebraEquivFullFinitary (K := K) (V := V) (.tmul v f) : _root_.Module.End K V) =
      f.1.smulRight v := by exact coe_dualTensorAlgebraEquivFinitary_tmul ⊤ v f

end DualTensorAlgebraEquiv

/-! ### Non-vacuity witnesses on $\mathbb{N} \to_0 \mathbb{Q}$ -/

section Witnesses

/-- On the infinite-dimensional space $\mathbb{N} \to_0 \mathbb{Q}$, the identity endomorphism
is not finitary. -/
theorem not_isFinitary_id_finsupp_nat_rat :
    ¬ IsFinitary (_root_.LinearMap.id : _root_.Module.End ℚ (ℕ →₀ ℚ)) := by
  intro hid
  rw [PaperLib.LinearMap.isFinitary_iff, _root_.LinearMap.range_id] at hid
  have hfin : _root_.Module.Finite ℚ (ℕ →₀ ℚ) :=
    _root_.Module.Finite.equiv (Submodule.topEquiv (R := ℚ))
  have : IsNoetherian ℚ (ℕ →₀ ℚ) := inferInstance
  have : Finite ℕ :=
    (Finsupp.linearIndependent_single_one (R := ℚ) (ι := ℕ)).finite_of_isNoetherian
  exact not_finite ℕ

/-- Consequently, `finitarySubalgebra ℚ (ℕ →₀ ℚ)` is a proper non-unital subalgebra of
`_root_.Module.End ℚ (ℕ →₀ ℚ)`. -/
theorem finitarySubalgebra_finsupp_nat_rat_ne_top :
    finitarySubalgebra ℚ (ℕ →₀ ℚ) ≠ ⊤ := by
  intro htop
  have hid : (_root_.LinearMap.id : _root_.Module.End ℚ (ℕ →₀ ℚ)) ∈
      finitarySubalgebra ℚ (ℕ →₀ ℚ) := by
    rw [htop]; exact trivial
  exact not_isFinitary_id_finsupp_nat_rat (mem_finitarySubalgebra_iff.mp hid)

/-- For the one-dimensional dual subspace $\mathbb{Q} \cdot \mathrm{ev}_0$ on
$\mathbb{N} \to_0 \mathbb{Q}$, `subspaceFinitarySubalgebra` is strictly contained in
`finitarySubalgebra ℚ (ℕ →₀ ℚ)`. -/
theorem subspaceFinitarySubalgebra_lt_finitarySubalgebra_finsupp :
    subspaceFinitarySubalgebra ℚ (ℕ →₀ ℚ)
        (ℚ ∙ (Finsupp.lapply 0 : _root_.Module.Dual ℚ (ℕ →₀ ℚ))) <
      finitarySubalgebra ℚ (ℕ →₀ ℚ) := by
  refine lt_of_le_of_ne (subspaceFinitarySubalgebra_le_finitarySubalgebra _) fun heq ↦ ?_
  let T : _root_.Module.End ℚ (ℕ →₀ ℚ) :=
    (Finsupp.lapply 1 : _root_.Module.Dual ℚ (ℕ →₀ ℚ)).smulRight (Finsupp.single 0 (1 : ℚ))
  have hTmem : T ∈ subspaceFinitarySubalgebra ℚ (ℕ →₀ ℚ)
      (ℚ ∙ (Finsupp.lapply 0 : _root_.Module.Dual ℚ (ℕ →₀ ℚ))) :=
    heq ▸ smulRight_mem_finitarySubalgebra _ _
  have hzero : ∀ S ∈ subspaceFinitarySubalgebra ℚ (ℕ →₀ ℚ)
      (ℚ ∙ (Finsupp.lapply 0 : _root_.Module.Dual ℚ (ℕ →₀ ℚ))),
      S (Finsupp.single 1 (1 : ℚ)) = 0 := by
    intro S hS
    rw [← NonUnitalSubalgebra.mem_toSubmodule, subspaceFinitarySubalgebra_eq_span] at hS
    induction hS using Submodule.span_induction with
    | mem _ hS =>
      obtain ⟨v, f, hf, rfl⟩ := hS; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf; simp
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | smul _ _ _ ih => simp [ih]
  have hTeval := hzero T hTmem
  have hTne : T (Finsupp.single 1 (1 : ℚ)) = Finsupp.single 0 (1 : ℚ) := by simp [T]
  rw [hTne] at hTeval
  have h01 := congrArg (fun x : ℕ →₀ ℚ ↦ x 0) hTeval
  simp at h01

end Witnesses

end PaperLib.Module.End
