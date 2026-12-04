module

public import PaperLib.LinearAlgebra.Dual.FinitaryEnd.Basic
public import Mathlib.LinearAlgebra.Trace

import PaperLib.LinearAlgebra.End.RankOne
import Mathlib.FieldTheory.Finiteness

/-!
# Traces of Finitary Endomorphisms

Over any field $K$ and $K$-vector space $V$ of arbitrary (possibly infinite) dimension, the
dual-tensor algebra isomorphism `PaperLib.Module.End.dualTensorAlgebraEquivFullFinitary` identifies
`PaperLib.Module.End.DualTensorAlgebra K V ⊤` with `PaperLib.Module.End.finitarySubalgebra K V`.
Transporting the intrinsic evaluation contraction
`contractRight K V : V ⊗[K] Module.Dual K V →ₗ[K] K` across
`(PaperLib.Module.End.dualTensorAlgebraEquivFullFinitary).symm` defines a coordinate-free
$K$-linear trace `PaperLib.Module.End.finitaryTrace : PaperLib.Module.End.finitarySubalgebra K V
→ₗ[K] K` without any finite-dimensionality hypothesis on $V$.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Module.End.finitaryTrace`: coordinate-free $K$-linear trace on
  `PaperLib.Module.End.finitarySubalgebra K V`.

## Main results

- `PaperLib.Module.End.mul_mem_finitarySubalgebra_left`,
  `PaperLib.Module.End.mul_mem_finitarySubalgebra_right`: two-sided ideal closure of
  `PaperLib.Module.End.finitarySubalgebra K V` inside `Module.End K V`.
- `PaperLib.Module.End.finitaryTrace_def`,
  `PaperLib.Module.End.finitaryTrace_dualTensorAlgebra`,
  `PaperLib.Module.End.finitaryTrace_dualTensorAlgebra_tmul`,
  `PaperLib.Module.End.finitaryTrace_smulRight`,
  `PaperLib.Module.End.finitaryTrace_subspaceFinitary_tmul`: definitional unfolding and evaluation
  on dual tensors and rank-one generators.
- `PaperLib.Module.End.finitaryTrace_comp_comm`, `PaperLib.Module.End.finitaryTrace_mul_left`,
  `PaperLib.Module.End.finitaryTrace_mul_comm`: rectangular and endomorphism cyclicity of
  `PaperLib.Module.End.finitaryTrace` when at least one factor is finitary.
- `PaperLib.Module.End.finitaryTrace_eq_trace`,
  `PaperLib.Module.End.finitaryTrace_eq_trace_of_range_le`,
  `PaperLib.Module.End.finitaryTrace_eq_trace_range`: agreement of
  `PaperLib.Module.End.finitaryTrace` with `LinearMap.trace` on finite-dimensional spaces and
  finite-dimensional subspaces containing the range.
- `PaperLib.Module.End.isIdempotentElem_finitarySubalgebra_iff`,
  `PaperLib.Module.End.finitaryTrace_eq_zero_of_isNilpotent`,
  `PaperLib.Module.End.finitaryTrace_of_isIdempotentElem`: characterization of idempotents,
  vanishing on nilpotent finitary endomorphisms, and rank formula for idempotent finitary
  endomorphisms.
- `PaperLib.Module.End.finitaryTrace_rankTwoProj_finsupp_nat_rat`,
  `PaperLib.Module.End.finitaryTrace_shift_commutator_finsupp_nat_rat`: infinite-dimensional
  non-vacuity witnesses on $\mathbb{N} \to_0 \mathbb{Q}$ separating
  `PaperLib.Module.End.finitaryTrace` from `LinearMap.trace` and witnessing nonzero trace on a
  finitary commutator of non-finitary shifts.

## References

- N. Bourbaki, *Algebra. I. Chapters 1–3*, Springer-Verlag, Berlin, 1998, ISBN `3-540-64243-9`.
- N. Jacobson, *Structure of Rings*, American Mathematical Society, Providence, RI, 1956,
  DOI `10.1090/coll/037`.

## Tags

finitary endomorphism, finite-rank operator, trace, dual-tensor algebra, cyclicity
-/

public section

open scoped TensorProduct

namespace PaperLib.Module.End

open PaperLib.LinearMap (IsFinitary isFinitary_iff)
open _root_.Module.End (mul_eq_comp smulRight_mul_smulRight)

/-! ### 1. Two-sided ideal closure, definition of `finitaryTrace`, and rank-one evaluation -/

section FinitaryTrace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Left multiplication by an arbitrary endomorphism preserves
`PaperLib.Module.End.finitarySubalgebra`. -/
theorem mul_mem_finitarySubalgebra_left (A : _root_.Module.End K V) {T : _root_.Module.End K V}
    (hT : T ∈ finitarySubalgebra K V) :
    A * T ∈ finitarySubalgebra K V := by
  rw [mem_finitarySubalgebra_iff] at hT ⊢
  rw [mul_eq_comp]
  exact hT.comp_left A

/-- Right multiplication by an arbitrary endomorphism preserves
`PaperLib.Module.End.finitarySubalgebra`. -/
theorem mul_mem_finitarySubalgebra_right {T : _root_.Module.End K V}
    (hT : T ∈ finitarySubalgebra K V) (A : _root_.Module.End K V) :
    T * A ∈ finitarySubalgebra K V := by
  rw [mem_finitarySubalgebra_iff] at hT ⊢
  rw [mul_eq_comp]
  exact hT.comp_right A

/-- Coordinate-free $K$-linear trace on `PaperLib.Module.End.finitarySubalgebra K V`, defined by
pulling back the evaluation contraction `contractRight K V : V ⊗[K] Module.Dual K V →ₗ[K] K`
along `(PaperLib.Module.End.dualTensorAlgebraEquivFullFinitary).symm`. -/
noncomputable def finitaryTrace : finitarySubalgebra K V →ₗ[K] K :=
  contractRight K V ∘ₗ
    (TensorProduct.congr (LinearEquiv.refl K V) Submodule.topEquiv).toLinearMap ∘ₗ
    DualTensorAlgebra.equivTensor.toLinearMap ∘ₗ
    ((dualTensorAlgebraEquivFullFinitary (K := K) (V := V)).symm.toNonUnitalAlgHom :
      finitarySubalgebra K V →ₗ[K] DualTensorAlgebra K V ⊤)

/-- Definitional unfolding of `PaperLib.Module.End.finitaryTrace`. -/
theorem finitaryTrace_def :
    finitaryTrace (K := K) (V := V) =
      contractRight K V ∘ₗ
        (TensorProduct.congr (LinearEquiv.refl K V) Submodule.topEquiv).toLinearMap ∘ₗ
        DualTensorAlgebra.equivTensor.toLinearMap ∘ₗ
        ((dualTensorAlgebraEquivFullFinitary (K := K) (V := V)).symm.toNonUnitalAlgHom :
          finitarySubalgebra K V →ₗ[K] DualTensorAlgebra K V ⊤) := by rfl

/-- Evaluating `PaperLib.Module.End.finitaryTrace` on `dualTensorAlgebraEquivFullFinitary x`
contracts the underlying tensor `x.toTensor`. -/
@[simp, grind =]
theorem finitaryTrace_dualTensorAlgebra (x : DualTensorAlgebra K V ⊤) :
    finitaryTrace (dualTensorAlgebraEquivFullFinitary x) =
      contractRight K V
        (TensorProduct.congr (LinearEquiv.refl K V) Submodule.topEquiv x.toTensor) := by
  simp only [finitaryTrace_def, _root_.LinearMap.comp_apply, LinearEquiv.coe_coe,
    DualTensorAlgebra.equivTensor_apply]
  change contractRight K V (TensorProduct.congr (LinearEquiv.refl K V) Submodule.topEquiv
      (dualTensorAlgebraEquivFullFinitary.symm (dualTensorAlgebraEquivFullFinitary x)).toTensor) =
    _
  rw [NonUnitalAlgEquiv.symm_apply_apply]

/-- Evaluating `PaperLib.Module.End.finitaryTrace` on the image of a pure tensor
`DualTensorAlgebra.tmul v f` returns `f.1 v`. -/
theorem finitaryTrace_dualTensorAlgebra_tmul (v : V)
    (f : (⊤ : Submodule K (_root_.Module.Dual K V))) :
    finitaryTrace (dualTensorAlgebraEquivFullFinitary (.tmul v f)) = f.1 v := by
  simp

/-- The finitary trace of a rank-one endomorphism `f.smulRight v` equals the pairing `f v`. -/
@[simp, grind =]
theorem finitaryTrace_smulRight (f : _root_.Module.Dual K V) (v : V) :
    finitaryTrace ⟨f.smulRight v, smulRight_mem_finitarySubalgebra f v⟩ = f v := by
  have h : (⟨f.smulRight v, smulRight_mem_finitarySubalgebra f v⟩ : finitarySubalgebra K V) =
      dualTensorAlgebraEquivFullFinitary (.tmul v ⟨f, trivial⟩) :=
    Subtype.ext (coe_dualTensorAlgebraEquivFullFinitary_tmul v ⟨f, trivial⟩).symm
  rw [h, finitaryTrace_dualTensorAlgebra_tmul]

/-- For any dual subspace $\Phi \le \mathrm{Dual}_K(V)$, the finitary trace of a rank-one generator
`f.1.smulRight v` (`f : Φ`) pushed into `finitarySubalgebra K V` equals `f.1 v`. -/
theorem finitaryTrace_subspaceFinitary_tmul (Φ : Submodule K (_root_.Module.Dual K V))
    (v : V) (f : Φ) :
    finitaryTrace ⟨f.1.smulRight v,
      subspaceFinitarySubalgebra_le_finitarySubalgebra Φ
        (smulRight_mem_subspaceFinitarySubalgebra Φ v f.2)⟩ = f.1 v :=
  finitaryTrace_smulRight f.1 v

/-! ### 2. Rectangular and endomorphism cyclicity -/

/-- Rectangular cyclicity of `PaperLib.Module.End.finitaryTrace`: if $S : V \to_K W$ is finitary
and $A : W \to_K V$ is arbitrary, then $\mathrm{tr}_{\mathrm{fin}}(A \circ S) =
\mathrm{tr}_{\mathrm{fin}}(S \circ A)$. -/
theorem finitaryTrace_comp_comm {W : Type*} [AddCommGroup W] [Module K W]
    {S : V →ₗ[K] W} (hS : IsFinitary S) (A : W →ₗ[K] V) :
    finitaryTrace ⟨A ∘ₗ S, mem_finitarySubalgebra_iff.mpr (hS.comp_left A)⟩ =
      finitaryTrace ⟨S ∘ₗ A, mem_finitarySubalgebra_iff.mpr (hS.comp_right A)⟩ := by
  have hfin : _root_.Module.Finite K (_root_.LinearMap.range S) := isFinitary_iff.mp hS
  let b := _root_.Module.finBasis K (_root_.LinearMap.range S)
  let f := fun i ↦ (b.coord i).comp S.rangeRestrict
  have hS_sum : S = ∑ i, (f i).smulRight (b i : W) := by
    ext u
    have hrepr := (congrArg Subtype.val (b.sum_repr (S.rangeRestrict u))).symm
    change S u = ↑(∑ i, (b.coord i (S.rangeRestrict u)) • b i) at hrepr
    rw [hrepr, Submodule.coe_sum]
    simp [f]
  have hAS : (⟨A ∘ₗ S, mem_finitarySubalgebra_iff.mpr (hS.comp_left A)⟩ :
      finitarySubalgebra K V) =
      ∑ i, ⟨(f i).smulRight (A (b i : W)), smulRight_mem_finitarySubalgebra _ _⟩ := by
    refine Subtype.ext <| _root_.LinearMap.ext fun u ↦ ?_
    change (A ∘ₗ S) u =
      ((finitarySubalgebra K V).subtype
        (∑ i, ⟨(f i).smulRight (A (b i : W)), smulRight_mem_finitarySubalgebra _ _⟩)) u
    rw [map_sum]
    simp [hS_sum, _root_.LinearMap.sum_apply]
  have hSA : (⟨S ∘ₗ A, mem_finitarySubalgebra_iff.mpr (hS.comp_right A)⟩ :
      finitarySubalgebra K W) =
      ∑ i, ⟨((f i) ∘ₗ A).smulRight (b i : W), smulRight_mem_finitarySubalgebra _ _⟩ := by
    refine Subtype.ext <| _root_.LinearMap.ext fun w ↦ ?_
    change (S ∘ₗ A) w =
      ((finitarySubalgebra K W).subtype
        (∑ i, ⟨((f i) ∘ₗ A).smulRight (b i : W), smulRight_mem_finitarySubalgebra _ _⟩)) w
    rw [map_sum]
    simp [hS_sum, _root_.LinearMap.sum_apply]
  rw [hAS, hSA, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Cyclicity of `PaperLib.Module.End.finitaryTrace` against an arbitrary endomorphism
$A \in \mathrm{End}_K(V)$: for any $T \in \mathcal{F}(V)$, $\mathrm{tr}_{\mathrm{fin}}(A T) =
\mathrm{tr}_{\mathrm{fin}}(T A)$. -/
theorem finitaryTrace_mul_left (A : _root_.Module.End K V) (T : finitarySubalgebra K V) :
    finitaryTrace ⟨A * (T : _root_.Module.End K V), mul_mem_finitarySubalgebra_left A T.2⟩ =
      finitaryTrace
        ⟨(T : _root_.Module.End K V) * A, mul_mem_finitarySubalgebra_right T.2 A⟩ :=
  finitaryTrace_comp_comm (mem_finitarySubalgebra_iff.mp T.2) A

/-- Cyclicity of `PaperLib.Module.End.finitaryTrace` on products in
`PaperLib.Module.End.finitarySubalgebra K V`. -/
theorem finitaryTrace_mul_comm (S T : finitarySubalgebra K V) :
    finitaryTrace (S * T) = finitaryTrace (T * S) :=
  finitaryTrace_mul_left (S : _root_.Module.End K V) T

/-! ### 3. Agreement with `LinearMap.trace` on finite-dimensional subspaces and spaces -/

/-- When $V$ is finite-dimensional over $K$, `PaperLib.Module.End.finitaryTrace` agrees with
`LinearMap.trace K V`. -/
theorem finitaryTrace_eq_trace [_root_.Module.Finite K V] (T : finitarySubalgebra K V) :
    finitaryTrace T = _root_.LinearMap.trace K V (T : _root_.Module.End K V) := by
  let b := _root_.Module.finBasis K V
  let f := fun i ↦ (b.coord i).comp (T : _root_.Module.End K V)
  have hT_end : (T : _root_.Module.End K V) = ∑ i, (f i).smulRight (b i) := by
    ext u
    have hrepr := (b.sum_repr ((T : _root_.Module.End K V) u)).symm
    rw [hrepr]
    simp [f, _root_.LinearMap.sum_apply]
  have hT_sub : T = ∑ i, ⟨(f i).smulRight (b i), smulRight_mem_finitarySubalgebra _ _⟩ := by
    refine Subtype.ext ?_
    change (T : _root_.Module.End K V) =
      (finitarySubalgebra K V).subtype
        (∑ i, ⟨(f i).smulRight (b i), smulRight_mem_finitarySubalgebra _ _⟩)
    rw [map_sum]
    exact hT_end
  conv_lhs => rw [hT_sub]
  rw [hT_end, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Invariant-subspace trace formula: for any $T \in \mathcal{F}(V)$ and any finite-dimensional
subspace $U \le V$ containing $\mathrm{im}(T)$, `finitaryTrace T` equals the trace of the
restriction of $T$ to $U$. -/
theorem finitaryTrace_eq_trace_of_range_le (T : finitarySubalgebra K V) (U : Submodule K V)
    [_root_.Module.Finite K U] (hU : _root_.LinearMap.range (T : _root_.Module.End K V) ≤ U) :
    finitaryTrace T =
      _root_.LinearMap.trace K U
        ((T : _root_.Module.End K V).restrict
          fun x _ ↦ hU (_root_.LinearMap.mem_range_self _ x)) := by
  let p : V →ₗ[K] U :=
    (T : _root_.Module.End K V).codRestrict U fun x ↦ hU (_root_.LinearMap.mem_range_self _ x)
  have hp : IsFinitary p :=
    isFinitary_iff.mpr (_root_.Module.IsNoetherian.finite K (_root_.LinearMap.range p))
  have hfactor : U.subtype ∘ₗ p = (T : _root_.Module.End K V) := by ext x; rfl
  have hrestr : p ∘ₗ U.subtype =
      (T : _root_.Module.End K V).restrict
        (fun x _ ↦ hU (_root_.LinearMap.mem_range_self _ x)) := by
    ext x; rfl
  have hT_eq : T = ⟨U.subtype ∘ₗ p, mem_finitarySubalgebra_iff.mpr (hp.comp_left U.subtype)⟩ :=
    Subtype.ext hfactor.symm
  conv_lhs => rw [hT_eq]
  rw [finitaryTrace_comp_comm hp U.subtype, finitaryTrace_eq_trace]
  exact congrArg (_root_.LinearMap.trace K U) hrestr

/-- For every $T \in \mathcal{F}(V)$, `finitaryTrace T` equals `LinearMap.trace` of the restriction
of $T$ to its finite-dimensional range `LinearMap.range (T : Module.End K V)`. -/
theorem finitaryTrace_eq_trace_range (T : finitarySubalgebra K V) :
    finitaryTrace T =
      _root_.LinearMap.trace K (_root_.LinearMap.range (T : _root_.Module.End K V))
        ((T : _root_.Module.End K V).restrict
          fun x _ ↦ _root_.LinearMap.mem_range_self _ x) := by
  have : _root_.Module.Finite K (_root_.LinearMap.range (T : _root_.Module.End K V)) :=
    isFinitary_iff.mp (mem_finitarySubalgebra_iff.mp T.2)
  exact finitaryTrace_eq_trace_of_range_le T
    (_root_.LinearMap.range (T : _root_.Module.End K V)) le_rfl

/-! ### 4. Nilpotents and idempotents -/

private lemma coe_restrict_pow_apply {U : Submodule K V} (f : _root_.Module.End K V)
    (hinv : ∀ x ∈ U, f x ∈ U) (n : ℕ) (u : U) :
    (((f.restrict hinv) ^ n) u : V) = (f ^ n) u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      _root_.LinearMap.coe_restrict_apply, ih]

/-- An element of `PaperLib.Module.End.finitarySubalgebra K V` is idempotent if and only if its
underlying endomorphism in `Module.End K V` is idempotent. -/
@[simp, grind =]
theorem isIdempotentElem_finitarySubalgebra_iff {T : finitarySubalgebra K V} :
    IsIdempotentElem T ↔ IsIdempotentElem (T : _root_.Module.End K V) :=
  Subtype.ext_iff

/-- Every nilpotent finitary endomorphism has `finitaryTrace` equal to $0$. -/
theorem finitaryTrace_eq_zero_of_isNilpotent {T : finitarySubalgebra K V}
    (hT : IsNilpotent (T : _root_.Module.End K V)) :
    finitaryTrace T = 0 := by
  rw [finitaryTrace_eq_trace_range]
  obtain ⟨n, hn⟩ := hT
  have hnil : IsNilpotent
      ((T : _root_.Module.End K V).restrict
        (p := _root_.LinearMap.range (T : _root_.Module.End K V))
        (q := _root_.LinearMap.range (T : _root_.Module.End K V))
        fun x _ ↦ _root_.LinearMap.mem_range_self _ x) := by
    refine ⟨n, _root_.LinearMap.ext fun u ↦ Subtype.ext ?_⟩
    exact (coe_restrict_pow_apply (T : _root_.Module.End K V)
      (fun x _ ↦ _root_.LinearMap.mem_range_self _ x) n u).trans (by rw [hn]; rfl)
  exact isNilpotent_iff_eq_zero.mp (_root_.LinearMap.isNilpotent_trace_of_isNilpotent hnil)

/-- The finitary trace of an idempotent finitary endomorphism $T$ equals the dimension of its range
cast into $K$. -/
theorem finitaryTrace_of_isIdempotentElem {T : finitarySubalgebra K V}
    (hT : IsIdempotentElem T) :
    finitaryTrace T =
      (_root_.Module.finrank K (_root_.LinearMap.range (T : _root_.Module.End K V)) : K) := by
  have hfin : _root_.Module.Finite K (_root_.LinearMap.range (T : _root_.Module.End K V)) :=
    isFinitary_iff.mp (mem_finitarySubalgebra_iff.mp T.2)
  have hT_end : (T : _root_.Module.End K V) * (T : _root_.Module.End K V) =
      (T : _root_.Module.End K V) :=
    isIdempotentElem_finitarySubalgebra_iff.mp hT
  have hid : ((T : _root_.Module.End K V).restrict
      (p := _root_.LinearMap.range (T : _root_.Module.End K V))
      (q := _root_.LinearMap.range (T : _root_.Module.End K V))
      fun x _ ↦ _root_.LinearMap.mem_range_self _ x) = _root_.LinearMap.id := by
    ext ⟨_, x, rfl⟩
    change (T : _root_.Module.End K V) ((T : _root_.Module.End K V) x) =
      (T : _root_.Module.End K V) x
    exact _root_.LinearMap.congr_fun hT_end x
  rw [finitaryTrace_eq_trace_range, hid, _root_.LinearMap.trace_id]

end FinitaryTrace

/-! ### 5. Infinite-dimensional non-vacuity witnesses on $\mathbb{N} \to_0 \mathbb{Q}$ -/

section Witnesses

private noncomputable def finsuppRightShift : _root_.Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.lmapDomain ℚ ℚ Nat.succ

private noncomputable def finsuppLeftShift : _root_.Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.lsum ℚ fun n : ℕ ↦
    Nat.casesOn n (0 : ℚ →ₗ[ℚ] (ℕ →₀ ℚ)) fun k ↦ Finsupp.lsingle k

private lemma finsuppLeftShift_mul_rightShift :
    finsuppLeftShift * finsuppRightShift = 1 := by
  refine Finsupp.lhom_ext' fun n ↦ _root_.LinearMap.ext_ring ?_
  simp [finsuppLeftShift, finsuppRightShift]

private lemma finsuppRightShift_mul_leftShift :
    finsuppRightShift * finsuppLeftShift =
      1 - (Finsupp.lapply 0 : _root_.Module.Dual ℚ (ℕ →₀ ℚ)).smulRight
        (Finsupp.single 0 (1 : ℚ)) := by
  refine Finsupp.lhom_ext' fun n ↦ _root_.LinearMap.ext_ring ?_
  cases n <;> simp [finsuppLeftShift, finsuppRightShift]

private lemma finsuppShift_commutator :
    finsuppLeftShift * finsuppRightShift - finsuppRightShift * finsuppLeftShift =
      (Finsupp.lapply 0 : _root_.Module.Dual ℚ (ℕ →₀ ℚ)).smulRight
        (Finsupp.single 0 (1 : ℚ)) := by
  rw [finsuppLeftShift_mul_rightShift, finsuppRightShift_mul_leftShift, sub_sub_cancel]

/-- On the infinite-dimensional space $\mathbb{N} \to_0 \mathbb{Q}$, the rank-two coordinate
projection $P(x) = x_0 e_0 + x_1 e_1$ is a finitary idempotent of rank $2$ with
`finitaryTrace = 2`, whereas `LinearMap.trace ℚ (ℕ →₀ ℚ)` evaluates to $0$ on $P$. -/
theorem finitaryTrace_rankTwoProj_finsupp_nat_rat :
    let e₀ : ℕ →₀ ℚ := Finsupp.single 0 (1 : ℚ)
    let e₁ : ℕ →₀ ℚ := Finsupp.single 1 (1 : ℚ)
    let ev₀ : _root_.Module.Dual ℚ (ℕ →₀ ℚ) := Finsupp.lapply 0
    let ev₁ : _root_.Module.Dual ℚ (ℕ →₀ ℚ) := Finsupp.lapply 1
    let P : finitarySubalgebra ℚ (ℕ →₀ ℚ) :=
      ⟨ev₀.smulRight e₀, smulRight_mem_finitarySubalgebra ev₀ e₀⟩ +
        ⟨ev₁.smulRight e₁, smulRight_mem_finitarySubalgebra ev₁ e₁⟩
    IsIdempotentElem P ∧
      _root_.Module.finrank ℚ (_root_.LinearMap.range (P : _root_.Module.End ℚ (ℕ →₀ ℚ))) = 2 ∧
      finitaryTrace P = 2 ∧
      _root_.LinearMap.trace ℚ (ℕ →₀ ℚ) (P : _root_.Module.End ℚ (ℕ →₀ ℚ)) = 0 := by
  intro e₀ e₁ ev₀ ev₁ P
  have hP_coe : (P : _root_.Module.End ℚ (ℕ →₀ ℚ)) = ev₀.smulRight e₀ + ev₁.smulRight e₁ := rfl
  have hidem : IsIdempotentElem P := by
    rw [isIdempotentElem_finitarySubalgebra_iff, hP_coe, IsIdempotentElem, mul_add, add_mul,
      add_mul, smulRight_mul_smulRight, smulRight_mul_smulRight, smulRight_mul_smulRight,
      smulRight_mul_smulRight]
    have h00 : ev₀ e₀ = 1 := by simp [ev₀, e₀]
    have h01 : ev₀ e₁ = 0 := by simp [ev₀, e₁]
    have h10 : ev₁ e₀ = 0 := by simp [ev₁, e₀]
    have h11 : ev₁ e₁ = 1 := by simp [ev₁, e₁]
    simp [h00, h01, h10, h11]
  have htr_fin : finitaryTrace P = 2 := by
    simp only [P, map_add, finitaryTrace_smulRight]
    have h00 : ev₀ e₀ = 1 := by simp [ev₀, e₀]
    have h11 : ev₁ e₁ = 1 := by simp [ev₁, e₁]
    norm_num [h00, h11]
  have hrank :
      _root_.Module.finrank ℚ (_root_.LinearMap.range (P : _root_.Module.End ℚ (ℕ →₀ ℚ))) = 2 := by
    have hcast := (finitaryTrace_of_isIdempotentElem hidem).symm.trans htr_fin
    exact_mod_cast hcast
  have htr0_e0 : _root_.LinearMap.trace ℚ (ℕ →₀ ℚ) (ev₀.smulRight e₀) = 0 := by
    have hlie : ⁅finsuppLeftShift, finsuppRightShift⁆ = ev₀.smulRight e₀ := by
      rw [Ring.lie_def, finsuppShift_commutator]
    rw [← hlie, _root_.LinearMap.trace_lie]
  have he1_conj : ev₁.smulRight e₁ =
      finsuppRightShift * (ev₀.smulRight e₀) * finsuppLeftShift := by
    refine Finsupp.lhom_ext' fun n ↦ _root_.LinearMap.ext_ring ?_
    rcases n with _ | _ | n <;> simp [ev₀, ev₁, e₀, e₁, finsuppLeftShift, finsuppRightShift]
  have htr0_e1 : _root_.LinearMap.trace ℚ (ℕ →₀ ℚ) (ev₁.smulRight e₁) = 0 := by
    rw [he1_conj, _root_.LinearMap.trace_mul_comm, ← mul_assoc, finsuppLeftShift_mul_rightShift,
      one_mul, htr0_e0]
  have htr_std : _root_.LinearMap.trace ℚ (ℕ →₀ ℚ) (P : _root_.Module.End ℚ (ℕ →₀ ℚ)) = 0 := by
    rw [hP_coe, map_add, htr0_e0, htr0_e1, add_zero]
  exact ⟨hidem, hrank, htr_fin, htr_std⟩

/-- On $\mathbb{N} \to_0 \mathbb{Q}$, the unilateral right shift $R$ and left shift $L$ are both
non-finitary, yet their commutator $L * R - R * L$ belongs to `finitarySubalgebra ℚ (ℕ →₀ ℚ)` and
has `finitaryTrace = 1`, showing that cyclicity requires at least one finitary factor. -/
theorem finitaryTrace_shift_commutator_finsupp_nat_rat :
    let R : _root_.Module.End ℚ (ℕ →₀ ℚ) := Finsupp.lmapDomain ℚ ℚ Nat.succ
    let L : _root_.Module.End ℚ (ℕ →₀ ℚ) :=
      Finsupp.lsum ℚ fun n : ℕ ↦
        Nat.casesOn n (0 : ℚ →ₗ[ℚ] (ℕ →₀ ℚ)) fun k ↦ Finsupp.lsingle k
    ¬ IsFinitary R ∧
      ¬ IsFinitary L ∧
      ∃ hcomm : L * R - R * L ∈ finitarySubalgebra ℚ (ℕ →₀ ℚ),
        finitaryTrace ⟨L * R - R * L, hcomm⟩ = 1 := by
  intro R L
  have hnotR : ¬ IsFinitary R := fun hR ↦
    not_isFinitary_id_finsupp_nat_rat (by
      have hLR : L ∘ₗ R = _root_.LinearMap.id := finsuppLeftShift_mul_rightShift
      exact hLR ▸ hR.comp_left L)
  have hnotL : ¬ IsFinitary L := fun hL ↦
    not_isFinitary_id_finsupp_nat_rat (by
      have hLR : L ∘ₗ R = _root_.LinearMap.id := finsuppLeftShift_mul_rightShift
      exact hLR ▸ hL.comp_right R)
  have hcomm_eq : L * R - R * L =
      (Finsupp.lapply 0 : _root_.Module.Dual ℚ (ℕ →₀ ℚ)).smulRight (Finsupp.single 0 (1 : ℚ)) :=
    finsuppShift_commutator
  have hcomm : L * R - R * L ∈ finitarySubalgebra ℚ (ℕ →₀ ℚ) :=
    hcomm_eq ▸ smulRight_mem_finitarySubalgebra _ _
  refine ⟨hnotR, hnotL, hcomm, ?_⟩
  have hsub : (⟨L * R - R * L, hcomm⟩ : finitarySubalgebra ℚ (ℕ →₀ ℚ)) =
      ⟨(Finsupp.lapply 0 : _root_.Module.Dual ℚ (ℕ →₀ ℚ)).smulRight (Finsupp.single 0 (1 : ℚ)),
        smulRight_mem_finitarySubalgebra _ _⟩ :=
    Subtype.ext hcomm_eq
  rw [hsub, finitaryTrace_smulRight]
  simp

end Witnesses

end PaperLib.Module.End
