module

public import PaperLib.Algebra.Vertex.Affine
public import PaperLib.Algebra.Vertex.Conformal
public import PaperLib.Algebra.Vertex.Module.Submodule
public import PaperLib.Algebra.Vertex.Unitary.Heisenberg
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Algebra.Vertex.Borcherds.Basic
import PaperLib.Algebra.Vertex.Borcherds.LieQuotient

/-!
# Commutant Subalgebras, Coset Conformal Vectors, Branching Modules, and Maximal Ideals

Commutant, coset, unitary conformal embedding, branching-module, and simple-quotient theory for
formal vertex algebras (`TauCeti.FormalVertexAxioms`) and their modules
(`TauCeti.FormalVertexModule`):

1. **Commutant submodule and vertex subalgebra**: Over any commutative ring $R$, `commutant`
   collects states annihilated by all nonnegative modes of $U \le V$. Over a $\mathbb{Q}$-algebra
   $R$, skew-symmetry and Borcherds' commutator formula yield equivalent right-annihilation and
   full mode-commutation characterizations, prove
   `PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra A (A.commutant U)`, and
   identify `A.commutant U = LinearMap.ker (A.virasoroMode ωU (-1))` whenever $(\omega_U)_{(0)}|_U
   = T|_U$.
2. **GKO coset conformal vector theorem** (Frenkel--Zhu, Lepowsky--Li): For conformal vectors
   $\omega_V$ ($c_V$) of $A$ and $\omega_U \in U$ ($c_U$) of a vertex subalgebra $U$, whenever
   $\omega_V - \omega_U \in A.\mathrm{commutant}\,U$ (certified via $L^V_n \omega_U$ or, under
   CFT-type weights, solely via $L^V_0 \omega_U = 2\omega_U$ and $L^V_1 \omega_U = 0$),
   $\omega_V - \omega_U$ is a conformal vector of `A.commutant U` of central charge $c_V - c_U$
   whose Virasoro modes commute with those of $\omega_U$.
3. **Conformal embedding triviality**: Over $\mathbb{C}$, a conformal vector admitting a
   positive-definite Virasoro-unitary Hermitian form (`IsVirasoroUnitaryForm`) has real nonnegative
   central charge, vanishes when $c = 0$, and forces `A.commutant U = Submodule.span ℂ {A.vacuum}`
   for a CFT-type conformal embedding with $c_V = c_U$.
4. **Branching module structure**: For a vertex subalgebra $U \le V$, an $A$-module $W$, and a
   finitely generated $U$-module $W_U$, `W.BranchingSpace hU W_U` carries a canonical
   `FormalVertexModule` structure (`branchingModule`) over `A.commutant U`, isomorphic to
   `(A.commutant U).selfModule` when $W = A.\mathrm{selfModule}$ and $W_U = U.\mathrm{selfModule}$
   (`branchingSelfEquiv`).
5. **Unique maximal proper vertex ideal**: Over a characteristic-zero field $K$, under an internal
   integer $L_0$-eigenspace grading ($L_0 = A.\mathrm{virasoroMode}\,\omega\,0$) with
   $V_{(0)} = K\lvert 0 \rangle$, every vertex ideal is homogeneous, `A.maxProperVertexIdeal` is
   the unique maximal proper vertex ideal, and its quotient is simple (`IsSimple`).
6. **Concrete witnesses**: Rank-$2$ rational Heisenberg GKO coset ($c_V = 2 = 1 + 1$) separating
   `commutant` from `ker (L^0_{-1})`, complex Virasoro-unitary conformal embedding witness, and
   sharpness of the $L_0$-grading hypothesis on $(\mathbb{Q}[X], 0)$.

## Main declarations

- `TauCeti.FormalVertexAxioms.mem_commutant_iff_nonneg`,
  `TauCeti.FormalVertexAxioms.mem_commutant_iff_forall_ncoeff_right`,
  `TauCeti.FormalVertexAxioms.mem_commutant_iff_forall_commute_ncoeff`,
  `TauCeti.FormalVertexAxioms.translation_mem_commutant`,
  `TauCeti.FormalVertexAxioms.commutant_eq_ker_virasoroMode_neg_one`.
- `TauCeti.FormalVertexAxioms.isConformalVector_sub_of_mem_commutant`,
  `TauCeti.FormalVertexAxioms.commute_virasoroMode_sub_of_mem_commutant`,
  `TauCeti.FormalVertexAxioms.sub_mem_commutant_of_virasoroMode_eq`,
  `TauCeti.FormalVertexAxioms.sub_mem_commutant_of_cftWeight`,
  `TauCeti.FormalVertexAxioms.isConformalVector_coset`,
  `TauCeti.FormalVertexAxioms.isConformalVector_coset_of_cftWeight`.
- `TauCeti.FormalVertexAxioms.IsVirasoroUnitaryForm`,
  `TauCeti.FormalVertexAxioms.restrictSesquilinearForm`,
  `TauCeti.FormalVertexAxioms.IsVirasoroUnitaryForm.centralCharge_im_eq_zero_and_re_nonneg`,
  `TauCeti.FormalVertexAxioms.conformalVector_eq_zero_of_centralCharge_zero`,
  `TauCeti.FormalVertexAxioms.commutant_eq_span_vacuum_of_conformalEmbedding`.
- `TauCeti.FormalVertexModule.IsFinitelyGenerated`, `TauCeti.FormalVertexModule.BranchingSpace`,
  `TauCeti.FormalVertexModule.branchingModule`,
  `TauCeti.FormalVertexModule.ncoeff_branchingModule_apply`,
  `TauCeti.FormalVertexModule.branchingSelfEquiv`.
- `TauCeti.FormalVertexAxioms.isVertexIdeal_sSup`,
  `TauCeti.FormalVertexAxioms.maxProperVertexIdeal`,
  `TauCeti.FormalVertexAxioms.isGraded_of_isVertexIdeal`,
  `TauCeti.FormalVertexAxioms.maxProperVertexIdeal_ne_top`,
  `TauCeti.FormalVertexAxioms.isSimple_quotient_maxProperVertexIdeal`,
  `TauCeti.FormalVertexAxioms.unique_maximal_proper_vertexIdeal`.
- `TauCeti.FormalVertexAxioms.heisenberg_rank_two_coset`,
  `TauCeti.FormalVertexAxioms.heisenberg_rank_two_coset_witness`,
  `TauCeti.FormalVertexAxioms.conformalEmbedding_complex_witness`,
  `TauCeti.FormalVertexAxioms.maxProperVertexIdeal_zero_derivation_polynomial_rat`.
-/

public section

noncomputable section

open Finset PaperLib.Algebra.Vertex VertexOperator
open PaperLib.Algebra.Vertex.FormalVertexAxioms
  (IsVertexSubalgebra isVertexSubalgebra_top center mem_center_iff)
open PaperLib.Algebra.Vertex.VertexOperator (nthProduct ncoeff_nthProduct_apply ncoeff_scalarField)
open scoped VertexOperator DirectSum

namespace TauCeti.FormalVertexAxioms

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Commutant submodule and vertex subalgebra -/

section CommutantCommRing
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Integer-indexed membership in `A.commutant U`: every nonnegative mode $u_{(n)}$
($u \in U$, $n \in \mathbb{Z}_{\ge 0}$) kills $v$. -/
theorem mem_commutant_iff_nonneg {A : FormalVertexAxioms R V} {U : Submodule R V}
    {v : V} : v ∈ A.commutant U ↔ ∀ u ∈ U, ∀ n : ℤ, 0 ≤ n → ((A.field u)[[n]]) v = 0 := by
  rw [A.mem_commutant_iff]
  exact ⟨fun h u hu n hn ↦ by lift n to ℕ using hn; exact h hu n,
    fun h u hu n ↦ h u hu n (Nat.cast_nonneg n)⟩

/-- The vacuum vector belongs to the commutant of every submodule $U \le V$. -/
theorem vacuum_mem_commutant (A : FormalVertexAxioms R V) (U : Submodule R V) :
    A.vacuum ∈ A.commutant U :=
  A.mem_commutant_iff_nonneg.mpr fun u _ n hn ↦ A.ncoeff_field_apply_vacuum_of_nonneg u n hn

/-- The vertex center `PaperLib.Algebra.Vertex.FormalVertexAxioms.center A` is contained in the
commutant of every submodule $U \le V$. -/
theorem center_le_commutant (A : FormalVertexAxioms R V) (U : Submodule R V) :
    center A ≤ A.commutant U := by
  intro v hv
  rw [A.mem_commutant_iff_nonneg]
  intro u _ n hn
  calc ((A.field u)[[n]]) v
      = (((A.field u)[[n]] * (A.field v)[[-1]]) A.vacuum) := by
        rw [mul_apply_eq_comp, A.ncoeff_neg_one_field_apply_vacuum]
    _ = (((A.field v)[[-1]] * (A.field u)[[n]]) A.vacuum) := by
        rw [(A.commute_ncoeff_of_mem_center hv u (-1) n).eq.symm]
    _ = 0 := by rw [mul_apply_eq_comp, A.ncoeff_field_apply_vacuum_of_nonneg u n hn, map_zero]

/-- The commutant of the zero submodule $\bot$ is $\top$. -/
@[simp] theorem commutant_bot (A : FormalVertexAxioms R V) : A.commutant ⊥ = ⊤ := by
  rw [eq_top_iff]; intro v _
  rw [A.mem_commutant_iff_nonneg]; intro u hu n _
  rw [(Submodule.mem_bot R).mp hu, map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply]

/-- Taking commutants is order-reversing on submodules of $V$. -/
theorem commutant_antitone (A : FormalVertexAxioms R V) : Antitone A.commutant :=
  fun _ _ hle _ hv ↦ A.mem_commutant_iff_nonneg.mpr fun u hu n hn ↦
    (A.mem_commutant_iff_nonneg.mp hv) u (hle hu) n hn

/-- If $\omega_U \in U$, every Virasoro mode $L^U_n$ ($n \ge -1$) kills `A.commutant U`. -/
theorem commutant_le_ker_virasoroMode_of_ge_neg_one (A : FormalVertexAxioms R V) {U : Submodule R V}
    {ωU : V} (hωU : ωU ∈ U) {n : ℤ} (hn : -1 ≤ n) :
    A.commutant U ≤ LinearMap.ker (A.virasoroMode ωU n) := fun v hv ↦ by
  rw [LinearMap.mem_ker, virasoroMode_apply]
  exact (A.mem_commutant_iff_nonneg.mp hv) ωU hωU (n + 1) (by omega)

/-- If $\omega_U \in U$, `A.commutant U` lies in $\ker L^U_{-1} = \ker (\omega_U)_{(0)}$. -/
theorem commutant_le_ker_virasoroMode_neg_one (A : FormalVertexAxioms R V) {U : Submodule R V}
    {ωU : V} (hωU : ωU ∈ U) : A.commutant U ≤ LinearMap.ker (A.virasoroMode ωU (-1)) :=
  A.commutant_le_ker_virasoroMode_of_ge_neg_one hωU (le_refl (-1))
end CommutantCommRing

section CommutantRat
variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]

/-- **Right-annihilation characterization**: over a $\mathbb{Q}$-algebra $R$,
$v \in A.\mathrm{commutant}\,U \iff \forall u \in U,\ \forall n \ge 0,\ v_{(n)} u = 0$. -/
theorem mem_commutant_iff_forall_ncoeff_right (A : FormalVertexAxioms R V) (U : Submodule R V)
    (v : V) : v ∈ A.commutant U ↔ ∀ u ∈ U, ∀ n : ℤ, 0 ≤ n → ((A.field v)[[n]]) u = 0 := by
  rw [A.mem_commutant_iff_nonneg]
  refine ⟨fun hv u hu n hn ↦ ?_, fun hv u hu n hn ↦ ?_⟩
  · rw [A.ncoeff_apply_eq_finsum_translation_pow v u n]
    exact finsum_eq_zero_of_forall_eq_zero fun j ↦ by
      rw [hv u hu (n + j) (by omega), map_zero, smul_zero, smul_zero]
  · rw [A.ncoeff_apply_eq_finsum_translation_pow u v n]
    exact finsum_eq_zero_of_forall_eq_zero fun j ↦ by
      rw [hv u hu (n + j) (by omega), map_zero, smul_zero, smul_zero]

/-- **Mode-commutation characterization**: over a $\mathbb{Q}$-algebra $R$,
$v \in A.\mathrm{commutant}\,U \iff \forall u \in U,\ \forall m, n,\ [v_{(m)}, u_{(n)}] = 0$. -/
theorem mem_commutant_iff_forall_commute_ncoeff (A : FormalVertexAxioms R V) (U : Submodule R V)
    (v : V) :
    v ∈ A.commutant U ↔ ∀ u ∈ U, ∀ m n : ℤ, Commute ((A.field v)[[m]]) ((A.field u)[[n]]) := by
  rw [A.mem_commutant_iff_nonneg]
  refine ⟨fun hv u hu m n ↦ ?_, fun h u hu n hn ↦ ?_⟩
  · rw [commute_iff_eq, ← sub_eq_zero]; ext w
    rw [← Ring.lie_def, A.lie_ncoeff_apply_eq_finsum v u w m n]
    exact finsum_eq_zero_of_forall_eq_zero fun j ↦ by
      rw [(A.mem_commutant_iff_forall_ncoeff_right U v).mp
        (A.mem_commutant_iff_nonneg.mpr hv) u hu j (Nat.cast_nonneg j),
        map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero]
  · calc ((A.field u)[[n]]) v
        = (((A.field u)[[n]] * (A.field v)[[-1]]) A.vacuum) := by
          rw [mul_apply_eq_comp, A.ncoeff_neg_one_field_apply_vacuum]
      _ = (((A.field v)[[-1]] * (A.field u)[[n]]) A.vacuum) := by rw [(h u hu (-1) n).eq.symm]
      _ = 0 := by rw [mul_apply_eq_comp, A.ncoeff_field_apply_vacuum_of_nonneg u n hn, map_zero]

/-- Over a $\mathbb{Q}$-algebra $R$,
`A.commutant ⊤ = PaperLib.Algebra.Vertex.FormalVertexAxioms.center A`. -/
@[simp] theorem commutant_top (A : FormalVertexAxioms R V) : A.commutant ⊤ = center A :=
  le_antisymm (fun v hv ↦ mem_center_iff.mpr fun n hn ↦ LinearMap.ext fun u ↦
    (A.mem_commutant_iff_forall_ncoeff_right ⊤ v).mp hv u trivial n hn) (A.center_le_commutant ⊤)

/-- Over a $\mathbb{Q}$-algebra $R$, every submodule $U$ lies in its double commutant. -/
theorem le_commutant_commutant (A : FormalVertexAxioms R V) (U : Submodule R V) :
    U ≤ A.commutant (A.commutant U) :=
  fun u hu ↦ A.mem_commutant_iff_nonneg.mpr fun v hv n hn ↦
    (A.mem_commutant_iff_forall_ncoeff_right U v).mp hv u hu n hn

/-- Over a $\mathbb{Q}$-algebra $R$, `A.commutant U` is invariant under $T$. -/
theorem translation_mem_commutant (A : FormalVertexAxioms R V) (U : Submodule R V) {v : V}
    (hv : v ∈ A.commutant U) : A.translation v ∈ A.commutant U := by
  rw [A.mem_commutant_iff_forall_ncoeff_right]; intro u hu n hn
  rw [A.ncoeff_field_translation, LinearMap.smul_apply]
  rcases hn.eq_or_lt with rfl | hpos
  · simp
  · rw [(A.mem_commutant_iff_forall_ncoeff_right U v).mp hv u hu (n - 1) (by omega), smul_zero]

/-- **Kernel characterization**: over a $\mathbb{Q}$-algebra $R$, if $\omega_U \in U$ satisfies
$(\omega_U)_{(0)} u = T u$ for all $u \in U$, then
`A.commutant U = LinearMap.ker (A.virasoroMode ωU (-1))`. -/
theorem commutant_eq_ker_virasoroMode_neg_one (A : FormalVertexAxioms R V) {U : Submodule R V}
    {ωU : V} (hωU : ωU ∈ U) (hT : ∀ u ∈ U, ((A.field ωU)[[0]]) u = A.translation u) :
    A.commutant U = LinearMap.ker (A.virasoroMode ωU (-1)) := by
  refine le_antisymm (A.commutant_le_ker_virasoroMode_neg_one hωU) fun v hv ↦ ?_
  have hv0 : ((A.field ωU)[[0]]) v = 0 := by simpa [LinearMap.mem_ker, virasoroMode_def] using hv
  rw [A.mem_commutant_iff_nonneg]
  intro u hu n hn; lift n to ℕ using hn
  obtain ⟨N, hN⟩ := (A.field u).exists_forall_ncoeff_apply_eq_zero v
  suffices hstep : ∀ d k : ℕ, N ≤ k + d → ((A.field u)[[k]]) v = 0 from hstep N n (by omega)
  intro d; induction d with
  | zero => intro k hk; exact hN k (by omega)
  | succ d ih =>
    intro k hk
    have hsucc : ((A.field u)[[(k : ℤ) + 1]]) v = 0 := by exact_mod_cast ih (k + 1) (by omega)
    have hderiv := A.ncoeff_zero_ncoeff_apply ωU u v (k + 1)
    rw [hsucc, map_zero, hv0, map_zero, add_zero, hT u hu,
      A.ncoeff_field_translation, LinearMap.smul_apply, show (k : ℤ) + 1 - 1 = k by omega,
      neg_smul, eq_comm, neg_eq_zero] at hderiv
    have hpos : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hscal : (algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ * algebraMap ℚ R ((k + 1 : ℕ) : ℚ)) •
        ((A.field u)[[k]]) v = 0 := by
      rw [← smul_smul, map_natCast, Nat.cast_smul_eq_nsmul, ← natCast_zsmul]
      simpa [Nat.cast_add, Nat.cast_one] using congrArg
        (fun x : V ↦ algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ • x) hderiv
    rwa [← map_mul, inv_mul_cancel₀ hpos, map_one, one_smul] at hscal

/-- If $U \le V$ is a vertex subalgebra with conformal vector $\omega_U \in U$, then
`A.commutant U = LinearMap.ker (A.virasoroMode ωU (-1))`. -/
theorem commutant_eq_ker_virasoroMode_neg_one_of_isConformalVector (A : FormalVertexAxioms R V)
    {U : Submodule R V} (hU : IsVertexSubalgebra A U) {ωU : V} (hωU : ωU ∈ U) {cU : R}
    (hconfU : hU.formalVertexAxioms.IsConformalVector ⟨ωU, hωU⟩ cU) :
    A.commutant U = LinearMap.ker (A.virasoroMode ωU (-1)) :=
  A.commutant_eq_ker_virasoroMode_neg_one hωU fun u hu ↦ by
    simpa [IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply,
      IsVertexSubalgebra.coe_formalVertexAxioms_translation] using
      congrArg Subtype.val (LinearMap.congr_fun hconfU.ncoeff_zero_eq_translation ⟨u, hu⟩)
end CommutantRat

/-! ### 2. GKO coset conformal vector theorem -/

section GKOCoset
variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]

/-- **GKO coset conformal vector (direct commutant form)**: if $\omega_V$ ($c_V$) and
$\omega_U \in U$ ($c_U$) are conformal vectors of $A$ and $U$ with
$\omega_V - \omega_U \in A.\mathrm{commutant}\,U$, then $\omega_V - \omega_U$ is a conformal vector
of `A.commutant U` of central charge $c_V - c_U$. -/
theorem isConformalVector_sub_of_mem_commutant (A : FormalVertexAxioms R V) {ωV ωU : V} {cV cU : R}
    {U : Submodule R V} (hV : A.IsConformalVector ωV cV) (hU : IsVertexSubalgebra A U)
    (hωU : ωU ∈ U) (hconfU : hU.formalVertexAxioms.IsConformalVector ⟨ωU, hωU⟩ cU)
    (hmem : ωV - ωU ∈ A.commutant U) :
    (A.isVertexSubalgebra_commutant U).formalVertexAxioms.IsConformalVector
      ⟨ωV - ωU, hmem⟩ (cV - cU) := by
  let ωC : V := ωV - ωU
  have hself (k : ℤ) (hk : 0 ≤ k) :
      ((A.field ωC)[[k]]) ωC = ((A.field ωV)[[k]]) ωV - ((A.field ωU)[[k]]) ωU := by
    have h1 : ((A.field ωU)[[k]]) ωC = 0 := (A.mem_commutant_iff_nonneg.mp hmem) ωU hωU k hk
    have h2 : ((A.field ωC)[[k]]) ωU = 0 :=
      (A.mem_commutant_iff_forall_ncoeff_right U ωC).mp hmem ωU hωU k hk
    have hsplit : ωV = ωU + ωC := by simp [ωC]
    have hexp : ((A.field ωV)[[k]]) ωV = ((A.field ωU)[[k]]) ωU + ((A.field ωC)[[k]]) ωC := by
      conv_lhs => rw [hsplit]
      simp [h1, h2]
    exact eq_sub_of_add_eq' hexp.symm
  have hU1 : ((A.field ωU)[[1]]) ωU = (2 : R) • ωU := by
    simpa [IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply] using
      congrArg Subtype.val hconfU.ncoeff_one_apply_self
  have hU2 : ((A.field ωU)[[2]]) ωU = 0 := by
    simpa [IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply] using
      congrArg Subtype.val hconfU.ncoeff_two_apply_self
  have hU3 : ((A.field ωU)[[3]]) ωU = (algebraMap ℚ R (2⁻¹ : ℚ) * cU) • A.vacuum := by
    simpa [IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply,
      IsVertexSubalgebra.formalVertexAxioms_vacuum] using
      congrArg Subtype.val hconfU.ncoeff_three_apply_self
  have hU4 (j : ℤ) (hj : 4 ≤ j) : ((A.field ωU)[[j]]) ωU = 0 := by
    simpa [IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply] using
      congrArg Subtype.val (hconfU.ncoeff_apply_self_eq_zero_of_ge_four hj)
  rw [isConformalVector_iff]
  refine ⟨?_, ?_, ?_, ?_, fun j hj ↦ ?_⟩
  · ext v
    rw [IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply,
      IsVertexSubalgebra.coe_formalVertexAxioms_translation]
    simp [hV.ncoeff_zero_eq_translation, (A.mem_commutant_iff_nonneg.mp v.2) ωU hωU 0 (le_refl 0)]
  · apply Subtype.ext
    rw [IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply, hself 1 (by omega),
      hV.ncoeff_one_apply_self, hU1, ← smul_sub]; rfl
  · apply Subtype.ext
    rw [IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply, hself 2 (by omega),
      hV.ncoeff_two_apply_self, hU2, sub_self]; rfl
  · apply Subtype.ext
    rw [IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply, hself 3 (by omega),
      hV.ncoeff_three_apply_self, hU3, ← sub_smul, ← mul_sub]
    simp [IsVertexSubalgebra.formalVertexAxioms_vacuum]
  · apply Subtype.ext
    rw [IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply, hself j (by omega),
      hV.ncoeff_apply_self_eq_zero_of_ge_four hj, hU4 j hj, sub_self]; rfl

/-- Whenever $\omega_U \in U$ and $\omega_V - \omega_U \in A.\mathrm{commutant}\,U$, all Virasoro
modes of $\omega_U$ and $\omega_V - \omega_U$ mutually commute on $V$. -/
theorem commute_virasoroMode_sub_of_mem_commutant (A : FormalVertexAxioms R V) {ωV ωU : V}
    {U : Submodule R V} (hωU : ωU ∈ U) (hmem : ωV - ωU ∈ A.commutant U) (m n : ℤ) :
    Commute (A.virasoroMode ωU m) (A.virasoroMode (ωV - ωU) n) := by
  rw [virasoroMode_def, virasoroMode_def]
  exact ((A.mem_commutant_iff_forall_commute_ncoeff U (ωV - ωU)).mp hmem ωU hωU (n + 1)
    (m + 1)).symm

/-- Whenever $\omega_V - \omega_U \in A.\mathrm{commutant}\,U$, $L^V_n$ and $L^U_n$ agree on $U$
for every integer $n \ge -1$. -/
theorem virasoroMode_eq_of_sub_mem_commutant (A : FormalVertexAxioms R V) {ωV ωU : V}
    {U : Submodule R V} (hmem : ωV - ωU ∈ A.commutant U) {n : ℤ} (hn : -1 ≤ n)
    {u : V} (hu : u ∈ U) : A.virasoroMode ωV n u = A.virasoroMode ωU n u := by
  have hsub : A.virasoroMode (ωV - ωU) n u = 0 := by
    rw [virasoroMode_apply]
    exact (A.mem_commutant_iff_forall_ncoeff_right U (ωV - ωU)).mp hmem u hu (n + 1) (by omega)
  rw [A.virasoroMode_sub_left, LinearMap.sub_apply, sub_eq_zero] at hsub
  exact hsub

/-- **Frenkel--Zhu criterion**: if $L^V_0 \omega_U = 2\omega_U$, $L^V_1 \omega_U = 0$,
$T(L^V_2 \omega_U) = 0$, and $L^V_n \omega_U = 0$ ($n \ge 3$), then
$\omega_V - \omega_U \in A.\mathrm{commutant}\,U$. -/
theorem sub_mem_commutant_of_virasoroMode_eq (A : FormalVertexAxioms R V) {ωV ωU : V} {cV cU : R}
    {U : Submodule R V} (hV : A.IsConformalVector ωV cV) (hU : IsVertexSubalgebra A U)
    (hωU : ωU ∈ U) (hconfU : hU.formalVertexAxioms.IsConformalVector ⟨ωU, hωU⟩ cU)
    (hL0 : A.virasoroMode ωV 0 ωU = (2 : R) • ωU) (hL1 : A.virasoroMode ωV 1 ωU = 0)
    (hL2 : A.translation (A.virasoroMode ωV 2 ωU) = 0)
    (hLge3 : ∀ n : ℤ, 3 ≤ n → A.virasoroMode ωV n ωU = 0) : ωV - ωU ∈ A.commutant U := by
  rw [A.commutant_eq_ker_virasoroMode_neg_one_of_isConformalVector hU hωU hconfU,
    LinearMap.mem_ker, virasoroMode_apply, show (-1 : ℤ) + 1 = 0 by omega, map_sub, sub_eq_zero]
  have hU0 : ((A.field ωU)[[0]]) ωU = A.translation ωU := by
    simpa [IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply,
      IsVertexSubalgebra.coe_formalVertexAxioms_translation] using
      congrArg Subtype.val (LinearMap.congr_fun hconfU.ncoeff_zero_eq_translation ⟨ωU, hωU⟩)
  rw [hU0, A.ncoeff_apply_eq_sum_translation_pow ωU ωV 0 (M := 4) fun j hj ↦ by
    simpa [virasoroMode_apply, show (j : ℤ) - 1 + 1 = j by omega] using
      hLge3 ((j : ℤ) - 1) (by omega)]
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
  have hT3 : (A.translation ^ 3) (((A.field ωV)[[3]]) ωU) = 0 := by
    rw [pow_succ, mul_apply_eq_comp]
    rw [show A.translation (((A.field ωV)[[3]]) ωU) = 0 by simpa [virasoroMode_apply] using hL2,
      map_zero]
  have h2 : ((A.field ωV)[[2]]) ωU = 0 := by simpa [virasoroMode_apply] using hL1
  have h1 : ((A.field ωV)[[1]]) ωU = (2 : R) • ωU := by simpa [virasoroMode_apply] using hL0
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, hV.ncoeff_zero_eq_translation,
    h1, h2, hT3, pow_zero, pow_one, one_apply_eq_self, map_zero, map_smul, smul_zero, add_zero,
    Nat.factorial_zero, Nat.factorial_one, inv_one, map_one, one_smul]
  have hs0 : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
  have hs1 : ((1 + 1 : ℤ).negOnePow : ℤ) = 1 := by decide
  rw [hs0, hs1, neg_one_smul, one_smul, two_smul]; abel

/-- **CFT-type Frenkel--Zhu criterion**: if $V_{(0)} = R\lvert 0 \rangle$ and $V_{(n)} = \bot$
for $n < 0$, then $L^V_0 \omega_U = 2\omega_U$ and $L^V_1 \omega_U = 0$ imply
$\omega_V - \omega_U \in A.\mathrm{commutant}\,U$. -/
theorem sub_mem_commutant_of_cftWeight (A : FormalVertexAxioms R V) {ωV ωU : V} {cV cU : R}
    {U : Submodule R V} (hV : A.IsConformalVector ωV cV) (hU : IsVertexSubalgebra A U)
    (hωU : ωU ∈ U) (hconfU : hU.formalVertexAxioms.IsConformalVector ⟨ωU, hωU⟩ cU)
    (hwt0 : A.conformalWeightSubmodule ωV 0 = Submodule.span R {A.vacuum})
    (hwtneg : ∀ n : ℤ, n < 0 → A.conformalWeightSubmodule ωV (n : R) = ⊥)
    (hL0 : A.virasoroMode ωV 0 ωU = (2 : R) • ωU) (hL1 : A.virasoroMode ωV 1 ωU = 0) :
    ωV - ωU ∈ A.commutant U := by
  have hwt (n : ℤ) : A.HasConformalWeight ωV (A.virasoroMode ωV n ωU) ((2 - n : ℤ) : R) := by
    have h := hV.isQuasiPrimary.hasConformalWeight.ncoeff_apply hV
      (hasConformalWeight_iff.mpr hL0) (n + 1)
    have heq : (2 : R) + 2 - ((n + 1 : ℤ) : R) - 1 = ((2 - n : ℤ) : R) := by push_cast; ring
    rw [virasoroMode_apply, hasConformalWeight_iff, virasoroMode_apply]
    rw [hasConformalWeight_iff, virasoroMode_apply] at h
    rw [← heq]
    exact h
  refine A.sub_mem_commutant_of_virasoroMode_eq hV hU hωU hconfU hL0 hL1 ?_ fun n hn ↦ ?_
  · have hmem0 : A.virasoroMode ωV 2 ωU ∈ Submodule.span R {A.vacuum} := by
      rw [← hwt0, mem_conformalWeightSubmodule_iff]; simpa using hwt 2
    rcases Submodule.mem_span_singleton.mp hmem0 with ⟨r, hr⟩
    rw [← hr, map_smul, A.translation_vacuum, smul_zero]
  · have hmem : A.virasoroMode ωV n ωU ∈ A.conformalWeightSubmodule ωV ((2 - n : ℤ) : R) :=
      mem_conformalWeightSubmodule_iff.mpr (hwt n)
    rw [hwtneg (2 - n) (by omega)] at hmem
    exact (Submodule.mem_bot R).mp hmem

/-- **GKO coset conformal vector theorem** (general form). -/
theorem isConformalVector_coset (A : FormalVertexAxioms R V) {ωV ωU : V} {cV cU : R}
    {U : Submodule R V} (hV : A.IsConformalVector ωV cV) (hU : IsVertexSubalgebra A U)
    (hωU : ωU ∈ U) (hconfU : hU.formalVertexAxioms.IsConformalVector ⟨ωU, hωU⟩ cU)
    (hL0 : A.virasoroMode ωV 0 ωU = (2 : R) • ωU) (hL1 : A.virasoroMode ωV 1 ωU = 0)
    (hL2 : A.translation (A.virasoroMode ωV 2 ωU) = 0)
    (hLge3 : ∀ n : ℤ, 3 ≤ n → A.virasoroMode ωV n ωU = 0) :
    ∃ hmem : ωV - ωU ∈ A.commutant U,
      (A.isVertexSubalgebra_commutant U).formalVertexAxioms.IsConformalVector
        ⟨ωV - ωU, hmem⟩ (cV - cU) ∧
      (∀ m n : ℤ, Commute (A.virasoroMode ωU m) (A.virasoroMode (ωV - ωU) n)) ∧
      (∀ n : ℤ, -1 ≤ n → ∀ u ∈ U, A.virasoroMode ωV n u = A.virasoroMode ωU n u) := by
  have hmem := A.sub_mem_commutant_of_virasoroMode_eq hV hU hωU hconfU hL0 hL1 hL2 hLge3
  exact ⟨hmem, A.isConformalVector_sub_of_mem_commutant hV hU hωU hconfU hmem,
    A.commute_virasoroMode_sub_of_mem_commutant hωU hmem,
    fun _ hn _ hu ↦ A.virasoroMode_eq_of_sub_mem_commutant hmem hn hu⟩

/-- **GKO coset conformal vector theorem** (CFT-type form from $L^V_0 \omega_U = 2\omega_U$ and
$L^V_1 \omega_U = 0$). -/
theorem isConformalVector_coset_of_cftWeight (A : FormalVertexAxioms R V) {ωV ωU : V} {cV cU : R}
    {U : Submodule R V} (hV : A.IsConformalVector ωV cV) (hU : IsVertexSubalgebra A U)
    (hωU : ωU ∈ U) (hconfU : hU.formalVertexAxioms.IsConformalVector ⟨ωU, hωU⟩ cU)
    (hwt0 : A.conformalWeightSubmodule ωV 0 = Submodule.span R {A.vacuum})
    (hwtneg : ∀ n : ℤ, n < 0 → A.conformalWeightSubmodule ωV (n : R) = ⊥)
    (hL0 : A.virasoroMode ωV 0 ωU = (2 : R) • ωU) (hL1 : A.virasoroMode ωV 1 ωU = 0) :
    ∃ hmem : ωV - ωU ∈ A.commutant U,
      (A.isVertexSubalgebra_commutant U).formalVertexAxioms.IsConformalVector
        ⟨ωV - ωU, hmem⟩ (cV - cU) ∧
      (∀ m n : ℤ, Commute (A.virasoroMode ωU m) (A.virasoroMode (ωV - ωU) n)) ∧
      (∀ n : ℤ, -1 ≤ n → ∀ u ∈ U, A.virasoroMode ωV n u = A.virasoroMode ωU n u) := by
  have hmem := A.sub_mem_commutant_of_cftWeight hV hU hωU hconfU hwt0 hwtneg hL0 hL1
  exact ⟨hmem, A.isConformalVector_sub_of_mem_commutant hV hU hωU hconfU hmem,
    A.commute_virasoroMode_sub_of_mem_commutant hωU hmem,
    fun _ hn _ hu ↦ A.virasoroMode_eq_of_sub_mem_commutant hmem hn hu⟩
end GKOCoset

/-! ### 3. Virasoro-unitary Hermitian forms and conformal embedding triviality -/

section ConformalEmbedding
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A sesquilinear form $B : V \times V \to \mathbb{C}$ is **Virasoro-unitary** with respect to
$\omega \in V$ if it is Hermitian, positive-definite, and satisfies
$B(L_n u, v) = B(u, L_{-n} v)$ for all $n \in \mathbb{Z}$. -/
def IsVirasoroUnitaryForm (A : FormalVertexAxioms ℂ V) (ω : V)
    (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  (∀ u v : V, starRingEnd ℂ (B u v) = B v u) ∧
    (∀ v : V, v ≠ 0 → 0 < (B v v).re) ∧
    (∀ (n : ℤ) (u v : V), B (A.virasoroMode ω n u) v = B u (A.virasoroMode ω (-n) v))

/-- Definitional unfolding of `TauCeti.FormalVertexAxioms.IsVirasoroUnitaryForm`. -/
lemma isVirasoroUnitaryForm_def (A : FormalVertexAxioms ℂ V) (ω : V)
    (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ) :
    A.IsVirasoroUnitaryForm ω B =
      ((∀ u v : V, starRingEnd ℂ (B u v) = B v u) ∧ (∀ v : V, v ≠ 0 → 0 < (B v v).re) ∧
        (∀ (n : ℤ) (u v : V), B (A.virasoroMode ω n u) v = B u (A.virasoroMode ω (-n) v))) := by
  rfl

/-- Characterization of `IsVirasoroUnitaryForm`. -/
@[simp, grind =] theorem isVirasoroUnitaryForm_iff {A : FormalVertexAxioms ℂ V} {ω : V}
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} :
    A.IsVirasoroUnitaryForm ω B ↔
      (∀ u v : V, starRingEnd ℂ (B u v) = B v u) ∧ (∀ v : V, v ≠ 0 → 0 < (B v v).re) ∧
        (∀ (n : ℤ) (u v : V), B (A.virasoroMode ω n u) v = B u (A.virasoroMode ω (-n) v)) := by
  rfl

/-- Restriction of a complex sesquilinear form $B : V \times V \to \mathbb{C}$ to $S \le V$. -/
def restrictSesquilinearForm (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ) (S : Submodule ℂ V) :
    S →ₛₗ[starRingEnd ℂ] S →ₗ[ℂ] ℂ where
  toFun u := (B u.1).comp S.subtype
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Evaluation of `restrictSesquilinearForm B S` on elements of $S$. -/
@[simp, grind =] theorem restrictSesquilinearForm_apply (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ)
    (S : Submodule ℂ V) (u v : S) : restrictSesquilinearForm B S u v = B u.1 v.1 := by rfl

namespace IsVirasoroUnitaryForm
variable {A : FormalVertexAxioms ℂ V} {ω : V} {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ}

/-- Hermitian symmetry of a Virasoro-unitary form. -/
theorem hermitian (hB : A.IsVirasoroUnitaryForm ω B) (u v : V) :
    starRingEnd ℂ (B u v) = B v u := hB.1 u v

/-- Positive-definiteness of a Virasoro-unitary form. -/
theorem re_self_pos (hB : A.IsVirasoroUnitaryForm ω B) {v : V} (hv : v ≠ 0) :
    0 < (B v v).re := hB.2.1 v hv

/-- Diagonal values of a Virasoro-unitary form are real. -/
theorem im_self_eq_zero (hB : A.IsVirasoroUnitaryForm ω B) (v : V) : (B v v).im = 0 :=
  Complex.conj_eq_iff_im.mp (hB.hermitian v v)

/-- Nonnegativity of $\mathrm{Re}\,B(v, v)$ for all $v \in V$. -/
theorem re_self_nonneg (hB : A.IsVirasoroUnitaryForm ω B) (v : V) : 0 ≤ (B v v).re := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact (hB.re_self_pos hv).le

/-- Positive-definiteness in anisotropic form: $B(v, v) = 0 \implies v = 0$. -/
theorem eq_zero_of_apply_self_eq_zero (hB : A.IsVirasoroUnitaryForm ω B) {v : V}
    (hv : B v v = 0) : v = 0 := by
  by_contra hne
  have hpos := hB.re_self_pos hne
  rw [hv, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- Virasoro mode adjointness $B(L_n u, v) = B(u, L_{-n} v)$. -/
theorem virasoro_adjoint (hB : A.IsVirasoroUnitaryForm ω B) (n : ℤ) (u v : V) :
    B (A.virasoroMode ω n u) v = B u (A.virasoroMode ω (-n) v) := hB.2.2 n u v

/-- A Virasoro-unitary form for $\omega_V$ also satisfying Virasoro adjointness for $\omega_U$
restricts to a Virasoro-unitary form for $\omega_V - \omega_U$ on `A.commutant U`. -/
theorem restrict_commutant {U : Submodule ℂ V} {ωV ωU : V} (hB : A.IsVirasoroUnitaryForm ωV B)
    (hBU : ∀ (n : ℤ) (u v : V), B (A.virasoroMode ωU n u) v = B u (A.virasoroMode ωU (-n) v))
    (hmem : ωV - ωU ∈ A.commutant U) :
    (A.isVertexSubalgebra_commutant U).formalVertexAxioms.IsVirasoroUnitaryForm
      ⟨ωV - ωU, hmem⟩ (restrictSesquilinearForm B (A.commutant U)) := by
  refine ⟨fun u v ↦ hB.hermitian u.1 v.1, fun v hv ↦ hB.re_self_pos fun h0 ↦ hv (Subtype.ext h0),
    fun n u v ↦ ?_⟩
  simp only [restrictSesquilinearForm_apply, virasoroMode_apply,
    IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply]
  have h1 : ((A.field (ωV - ωU))[[n + 1]]) u.1 =
      A.virasoroMode ωV n u.1 - A.virasoroMode ωU n u.1 := by simp [virasoroMode_apply]
  have h2 : ((A.field (ωV - ωU))[[-n + 1]]) v.1 =
      A.virasoroMode ωV (-n) v.1 - A.virasoroMode ωU (-n) v.1 := by simp [virasoroMode_apply]
  rw [h1, h2, map_sub, LinearMap.sub_apply, map_sub, hB.virasoro_adjoint n u.1 v.1, hBU n u.1 v.1]

/-- In a nontrivial complex formal vertex algebra with a Virasoro-unitary form, every conformal
vector has real nonnegative central charge. -/
theorem centralCharge_im_eq_zero_and_re_nonneg [Nontrivial V] {c : ℂ}
    (hω : A.IsConformalVector ω c) (hB : A.IsVirasoroUnitaryForm ω B) :
    c.im = 0 ∧ 0 ≤ c.re := by
  have hnorm : B ω ω = (c / 2) * B A.vacuum A.vacuum := by
    calc B ω ω = B (A.virasoroMode ω (-2) A.vacuum) ω := by rw [A.virasoroMode_neg_two_apply_vacuum]
      _ = B A.vacuum (A.virasoroMode ω 2 ω) := by simpa using hB.virasoro_adjoint (-2) A.vacuum ω
      _ = B A.vacuum (((A.field ω)[[3]]) ω) := by simp [virasoroMode_apply]
      _ = B A.vacuum ((c / 2) • A.vacuum) := by rw [hω.ncoeff_three_apply_self_field]
      _ = (c / 2) * B A.vacuum A.vacuum := by rw [map_smul, smul_eq_mul]
  have hvac_pos : 0 < (B A.vacuum A.vacuum).re := hB.re_self_pos A.vacuum_ne_zero
  have hvac_im : (B A.vacuum A.vacuum).im = 0 := hB.im_self_eq_zero A.vacuum
  have him : (B ω ω).im = (c.im / 2) * (B A.vacuum A.vacuum).re := by
    rw [hnorm, Complex.mul_im, hvac_im, mul_zero, zero_add]; simp [Complex.div_ofNat_im]
  have hre : (B ω ω).re = (c.re / 2) * (B A.vacuum A.vacuum).re := by
    rw [hnorm, Complex.mul_re, hvac_im, mul_zero, sub_zero]; simp [Complex.div_ofNat_re]
  refine ⟨?_, ?_⟩
  · rw [hB.im_self_eq_zero ω] at him
    rcases mul_eq_zero.mp him.symm with hc | h0 <;> linarith
  · have hnn : 0 ≤ (c.re / 2) * (B A.vacuum A.vacuum).re := by rw [← hre]; exact hB.re_self_nonneg ω
    nlinarith
end IsVirasoroUnitaryForm

/-- **Zero central charge forces $\omega = 0$**: if $\omega$ is a conformal vector of central
charge $0$ admitting a Virasoro-unitary Hermitian form $B$, then $\omega = 0$. -/
theorem conformalVector_eq_zero_of_centralCharge_zero (A : FormalVertexAxioms ℂ V) {ω : V}
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} (hω : A.IsConformalVector ω 0)
    (hB : A.IsVirasoroUnitaryForm ω B) : ω = 0 :=
  hB.eq_zero_of_apply_self_eq_zero <| by
    calc B ω ω = B (A.virasoroMode ω (-2) A.vacuum) ω := by rw [A.virasoroMode_neg_two_apply_vacuum]
      _ = B A.vacuum (A.virasoroMode ω 2 ω) := by simpa using hB.virasoro_adjoint (-2) A.vacuum ω
      _ = B A.vacuum (((A.field ω)[[3]]) ω) := by simp [virasoroMode_apply]
      _ = B A.vacuum 0 := by rw [hω.ncoeff_three_apply_self_field]; simp
      _ = 0 := map_zero _

/-- **Conformal embedding triviality**: if $c_V = c_U$,
$\omega_V - \omega_U \in A.\mathrm{commutant}\,U$ admits a Virasoro-unitary form on
`A.commutant U`, and the weight-$0$ subspace is $\mathbb{C}\lvert 0 \rangle$, then
`A.commutant U = Submodule.span ℂ {A.vacuum}`. -/
theorem commutant_eq_span_vacuum_of_conformalEmbedding (A : FormalVertexAxioms ℂ V) {ωV ωU : V}
    {cV cU : ℂ} {U : Submodule ℂ V} (hc : cV = cU) (hV : A.IsConformalVector ωV cV)
    (hU : IsVertexSubalgebra A U) (hωU : ωU ∈ U)
    (hconfU : hU.formalVertexAxioms.IsConformalVector ⟨ωU, hωU⟩ cU)
    (hmem : ωV - ωU ∈ A.commutant U)
    {B : A.commutant U →ₛₗ[starRingEnd ℂ] A.commutant U →ₗ[ℂ] ℂ}
    (hB : (A.isVertexSubalgebra_commutant U).formalVertexAxioms.IsVirasoroUnitaryForm
      ⟨ωV - ωU, hmem⟩ B)
    (hwt0 : A.conformalWeightSubmodule ωV 0 = Submodule.span ℂ {A.vacuum}) :
    A.commutant U = Submodule.span ℂ {A.vacuum} := by
  let AC := (A.isVertexSubalgebra_commutant U).formalVertexAxioms
  have hconfC : AC.IsConformalVector ⟨ωV - ωU, hmem⟩ 0 := by
    simpa [AC, hc, sub_self] using A.isConformalVector_sub_of_mem_commutant hV hU hωU hconfU hmem
  have hω_eq : ωV = ωU :=
    sub_eq_zero.mp (congrArg Subtype.val
      (AC.conformalVector_eq_zero_of_centralCharge_zero hconfC hB))
  refine le_antisymm (fun v hv ↦ ?_)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (A.vacuum_mem_commutant U)))
  rw [← hwt0, mem_conformalWeightSubmodule_iff, hasConformalWeight_iff, hω_eq, virasoroMode_apply,
    zero_smul]
  exact (A.mem_commutant_iff_nonneg.mp hv) ωU hωU 1 (by omega)
end ConformalEmbedding

end TauCeti.FormalVertexAxioms

/-! ### 4. Branching module structure for commutant vertex subalgebras -/

namespace TauCeti.FormalVertexModule

section Branching
variable {R V M N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {A : FormalVertexAxioms R V} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Over a $\mathbb{Q}$-algebra $R$, in any $A$-module $W$, all modes of states in
`A.commutant U` commute with all modes of states in $U$. -/
theorem commute_ncoeff_of_mem_commutant [Algebra ℚ R]
    (W : PaperLib.Algebra.Vertex.FormalVertexModule A M)
    {U : Submodule R V} {v : V} (hv : v ∈ A.commutant U) {u : V} (hu : u ∈ U) (m n : ℤ) :
    Commute ((W.field v)[[m]]) ((W.field u)[[n]]) := by
  rw [commute_iff_eq, ← sub_eq_zero]; ext x
  rw [← Ring.lie_def, W.lie_ncoeff_apply_eq_finsum v u x m n]
  exact finsum_eq_zero_of_forall_eq_zero fun j ↦ by
    rw [(A.mem_commutant_iff_forall_ncoeff_right U v).mp hv u hu j (Nat.cast_nonneg j),
      map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero]

/-- A formal vertex module $W$ on $M$ is **finitely generated** if there exists a finite set
$S \subseteq M$ such that every vertex submodule of $W$ containing $S$ equals $\top$. -/
def IsFinitelyGenerated (W : PaperLib.Algebra.Vertex.FormalVertexModule A M) : Prop :=
  ∃ S : Finset M, ∀ P : Submodule R M, W.IsSubmodule P → (∀ x ∈ S, x ∈ P) → P = ⊤

/-- Definitional unfolding of `TauCeti.FormalVertexModule.IsFinitelyGenerated`. -/
lemma isFinitelyGenerated_def (W : PaperLib.Algebra.Vertex.FormalVertexModule A M) :
    IsFinitelyGenerated W =
      (∃ S : Finset M, ∀ P : Submodule R M, W.IsSubmodule P → (∀ x ∈ S, x ∈ P) → P = ⊤) := by rfl

/-- Characterization of `FormalVertexModule.IsFinitelyGenerated`. -/
@[simp, grind =] theorem isFinitelyGenerated_iff
    {W : PaperLib.Algebra.Vertex.FormalVertexModule A M} :
    IsFinitelyGenerated W ↔
      ∃ S : Finset M, ∀ P : Submodule R M, W.IsSubmodule P → (∀ x ∈ S, x ∈ P) → P = ⊤ := by rfl

/-- Over a $\mathbb{Q}$-algebra $R$, `A.selfModule` is finitely generated (by $\lvert 0 \rangle$).
-/
theorem isFinitelyGenerated_selfModule [Algebra ℚ R] (A : FormalVertexAxioms R V) :
    IsFinitelyGenerated (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A) :=
  ⟨{A.vacuum}, fun P hP hS ↦ eq_top_iff.mpr fun a _ ↦ by
    rw [← A.ncoeff_neg_one_field_apply_vacuum a]
    simpa [PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule_field] using
      hP.ncoeff_mem a (hS A.vacuum (by simp)) (-1)⟩

/-- Every irreducible formal vertex module is finitely generated. -/
theorem IsIrreducible.isFinitelyGenerated {W : PaperLib.Algebra.Vertex.FormalVertexModule A M}
    (hW : W.IsIrreducible) : IsFinitelyGenerated W := by
  have : Nontrivial M := hW.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  refine ⟨{x}, fun P hP hS ↦ ?_⟩
  rcases hW.eq_bot_or_eq_top hP with rfl | htop
  · exact absurd ((Submodule.mem_bot R).mp (hS x (by simp))) hx
  · exact htop

/-- Every vertex module on a subsingleton carrier is finitely generated. -/
theorem isFinitelyGenerated_of_subsingleton [Subsingleton M]
    (W : PaperLib.Algebra.Vertex.FormalVertexModule A M) : IsFinitelyGenerated W :=
  ⟨∅, fun P _ _ ↦ eq_top_iff.mpr fun x _ ↦ by rw [Subsingleton.elim x 0]; exact P.zero_mem⟩

/-- Every vertex module whose underlying $R$-module is finite is finitely generated. -/
theorem isFinitelyGenerated_of_finite [Module.Finite R M]
    (W : PaperLib.Algebra.Vertex.FormalVertexModule A M) : IsFinitelyGenerated W := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := M)
  refine ⟨S, fun P _ hSP ↦ eq_top_iff.mpr ?_⟩
  rw [← hS, Submodule.span_le]; exact fun x hx ↦ hSP x hx

/-- The branching space $\mathrm{Hom}_U(W_U, W|_U)$ of $U$-module homomorphisms $W_U \to W|_U$,
wrapped as a dedicated carrier so its $R$-module and commutant-module structures are non-orphan. -/
@[ext] structure BranchingSpace {U : Submodule R V} (hU : IsVertexSubalgebra A U)
    (W : PaperLib.Algebra.Vertex.FormalVertexModule A M)
    (W_U : PaperLib.Algebra.Vertex.FormalVertexModule hU.formalVertexAxioms N) where
  /-- The underlying $U$-module homomorphism $W_U \to W|_U$. -/
  toHom : PaperLib.Algebra.Vertex.FormalVertexModuleHom W_U (W.comap hU.subtypeHom)

namespace BranchingSpace
variable {U : Submodule R V} {hU : IsVertexSubalgebra A U}
  {W : PaperLib.Algebra.Vertex.FormalVertexModule A M}
  {W_U : PaperLib.Algebra.Vertex.FormalVertexModule hU.formalVertexAxioms N}

/-- Coercion of `BranchingSpace` elements to functions $N \to M$. -/
instance instFunLike : FunLike (BranchingSpace hU W W_U) N M where
  coe φ := φ.toHom
  coe_injective _ _ h := BranchingSpace.ext (DFunLike.coe_injective h)

/-- $R$-linear map class instance for `BranchingSpace`. -/
instance instLinearMapClass : LinearMapClass (BranchingSpace hU W W_U) R N M where
  map_add φ := φ.toHom.map_add'
  map_smulₛₗ φ := φ.toHom.map_smul'

/-- Evaluating `BranchingSpace.mk f` agrees with `f`. -/
@[simp, grind =] theorem coe_mk
    (f : PaperLib.Algebra.Vertex.FormalVertexModuleHom W_U (W.comap hU.subtypeHom)) :
    ⇑(BranchingSpace.mk f : BranchingSpace hU W W_U) = f := by rfl

/-- Evaluating `φ.toHom` agrees with evaluating `φ`. -/
@[simp, grind =] theorem coe_toHom (φ : BranchingSpace hU W W_U) : ⇑φ.toHom = φ := by rfl

/-- Pointwise extensionality for elements of `BranchingSpace`. -/
theorem ext_apply {φ ψ : BranchingSpace hU W W_U} (h : ∀ x : N, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Every element of `BranchingSpace` intertwines all normalized field modes of $U$. -/
@[simp, grind =] theorem map_ncoeff (φ : BranchingSpace hU W W_U) (u : U) (n : ℤ) (x : N) :
    φ (((W_U.field u)[[n]]) x) = ((W.field u.1)[[n]]) (φ x) := by
  have h := φ.toHom.map_ncoeff u n x
  rw [PaperLib.Algebra.Vertex.FormalVertexModule.comap_field_apply,
    IsVertexSubalgebra.subtypeHom_apply] at h
  exact h

/-- Additive commutative group structure on `BranchingSpace`. -/
instance instAddCommGroup : AddCommGroup (BranchingSpace hU W W_U) where
  zero := ⟨0⟩
  add φ ψ := ⟨⟨φ.toHom.toLinearMap + ψ.toHom.toLinearMap, fun _ _ _ ↦ by simp⟩⟩
  neg φ := ⟨⟨-φ.toHom.toLinearMap, fun _ _ _ ↦ by simp⟩⟩
  sub φ ψ := ⟨⟨φ.toHom.toLinearMap - ψ.toHom.toLinearMap, fun _ _ _ ↦ by simp⟩⟩
  nsmul k φ := ⟨⟨k • φ.toHom.toLinearMap, fun _ _ _ ↦ by simp⟩⟩
  zsmul k φ := ⟨⟨k • φ.toHom.toLinearMap, fun _ _ _ ↦ by simp⟩⟩
  add_assoc _ _ _ := ext_apply fun _ ↦ add_assoc _ _ _
  zero_add _ := ext_apply fun _ ↦ zero_add _
  add_zero _ := ext_apply fun _ ↦ add_zero _
  nsmul_zero _ := ext_apply fun _ ↦ zero_nsmul _
  nsmul_succ _ _ := ext_apply fun _ ↦ succ_nsmul _ _
  zsmul_zero' _ := ext_apply fun _ ↦ zero_zsmul _
  zsmul_succ' _ _ := ext_apply fun _ ↦ SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := ext_apply fun _ ↦ SubNegMonoid.zsmul_neg' _ _
  sub_eq_add_neg _ _ := ext_apply fun _ ↦ sub_eq_add_neg _ _
  neg_add_cancel _ := ext_apply fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext_apply fun _ ↦ add_comm _ _

/-- $R$-module structure on `BranchingSpace`. -/
instance instModule : Module R (BranchingSpace hU W W_U) where
  smul r φ := ⟨⟨r • φ.toHom.toLinearMap, fun _ _ _ ↦ by simp⟩⟩
  one_smul _ := ext_apply fun _ ↦ one_smul R _
  mul_smul _ _ _ := ext_apply fun _ ↦ mul_smul _ _ _
  smul_zero _ := ext_apply fun _ ↦ smul_zero _
  smul_add _ _ _ := ext_apply fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext_apply fun _ ↦ add_smul _ _ _
  zero_smul _ := ext_apply fun _ ↦ zero_smul R _

@[simp, grind =] theorem zero_apply (x : N) : (0 : BranchingSpace hU W W_U) x = 0 := by rfl

@[simp, grind =] theorem add_apply (φ ψ : BranchingSpace hU W W_U) (x : N) :
    (φ + ψ) x = φ x + ψ x := by rfl

@[simp, grind =] theorem neg_apply (φ : BranchingSpace hU W W_U) (x : N) : (-φ) x = -φ x := rfl

@[simp, grind =] theorem sub_apply (φ ψ : BranchingSpace hU W W_U) (x : N) :
    (φ - ψ) x = φ x - ψ x := by rfl

@[simp, grind =] theorem smul_apply (r : R) (φ : BranchingSpace hU W W_U) (x : N) :
    (r • φ) x = r • φ x := by rfl

@[simp, grind =] theorem zsmul_apply (k : ℤ) (φ : BranchingSpace hU W W_U) (x : N) :
    (k • φ) x = k • φ x := by rfl

/-- Canonical equivalence identifying `BranchingSpace hU W W_U` with
`FormalVertexModuleHom W_U (W.comap hU.subtypeHom)`. -/
def toHomEquiv : BranchingSpace hU W W_U ≃
    PaperLib.Algebra.Vertex.FormalVertexModuleHom W_U (W.comap hU.subtypeHom) :=
  ⟨toHom, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem toHomEquiv_apply (φ : BranchingSpace hU W W_U) :
    toHomEquiv φ = φ.toHom := by rfl

@[simp, grind =] theorem toHomEquiv_symm_apply
    (f : PaperLib.Algebra.Vertex.FormalVertexModuleHom W_U (W.comap hU.subtypeHom)) :
    toHomEquiv.symm f = ⟨f⟩ := by rfl
end BranchingSpace

private lemma map_nthProduct_ncoeff_apply_linear {P Q : Type*} [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] (f : P →ₗ[R] Q)
    {A₁ A₂ : VertexOperator R P} {B₁ B₂ : VertexOperator R Q}
    (h₁ : ∀ (n : ℤ) (u : P), f ((A₁[[n]]) u) = (B₁[[n]]) (f u))
    (h₂ : ∀ (n : ℤ) (u : P), f ((A₂[[n]]) u) = (B₂[[n]]) (f u)) (n m : ℤ) (u : P) :
    f (((nthProduct n A₁ A₂)[[m]]) u) = ((nthProduct n B₁ B₂)[[m]]) (f u) := by
  rw [ncoeff_nthProduct_apply, ncoeff_nthProduct_apply]
  obtain ⟨P₁, hP₁⟩ := A₂.exists_forall_ncoeff_apply_eq_zero u
  obtain ⟨P₂, hP₂⟩ := B₂.exists_forall_ncoeff_apply_eq_zero (f u)
  obtain ⟨Q₁, hQ₁⟩ := A₁.exists_forall_ncoeff_apply_eq_zero u
  obtain ⟨Q₂, hQ₂⟩ := B₁.exists_forall_ncoeff_apply_eq_zero (f u)
  let K : ℕ := max (max P₁ P₂ + m.natAbs) (max Q₁ Q₂)
  rw [finsum_eq_sum_of_support_subset _ (s := range K) (fun i hi ↦ by
      rw [mem_coe, mem_range]; by_contra! hge
      exact hi (by dsimp only; rw [hP₁ _ (by omega), map_zero, smul_zero, smul_zero])),
    finsum_eq_sum_of_support_subset _ (s := range K) (fun i hi ↦ by
      rw [mem_coe, mem_range]; by_contra! hge
      exact hi (by dsimp only; rw [hQ₁ _ (by omega), map_zero, smul_zero, smul_zero, smul_zero])),
    finsum_eq_sum_of_support_subset _ (s := range K) (fun i hi ↦ by
      rw [mem_coe, mem_range]; by_contra! hge
      exact hi (by dsimp only; rw [hP₂ _ (by omega), map_zero, smul_zero, smul_zero])),
    finsum_eq_sum_of_support_subset _ (s := range K) (fun i hi ↦ by
      rw [mem_coe, mem_range]; by_contra! hge
      exact hi (by dsimp only; rw [hQ₂ _ (by omega), map_zero, smul_zero, smul_zero, smul_zero])),
    map_sub, map_sum, map_sum]
  exact congrArg₂ (· - ·)
    (sum_congr rfl fun _ _ ↦ by simp only [map_zsmul, h₁, h₂])
    (sum_congr rfl fun _ _ ↦ by simp only [map_zsmul, h₁, h₂])

section BranchingModule
variable [Algebra ℚ R]

private def branchingEval {U : Submodule R V} (hU : IsVertexSubalgebra A U)
    (W : PaperLib.Algebra.Vertex.FormalVertexModule A M)
    (W_U : PaperLib.Algebra.Vertex.FormalVertexModule hU.formalVertexAxioms N) (x : N) :
    BranchingSpace hU W W_U →ₗ[R] M where
  toFun φ := φ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def branchingMode {U : Submodule R V} (hU : IsVertexSubalgebra A U)
    (W : PaperLib.Algebra.Vertex.FormalVertexModule A M)
    (W_U : PaperLib.Algebra.Vertex.FormalVertexModule hU.formalVertexAxioms N)
    (v : A.commutant U) (n : ℤ) : Module.End R (BranchingSpace hU W W_U) where
  toFun φ := ⟨⟨(W.field v.1)[[n]] ∘ₗ φ.toHom.toLinearMap, fun u m x ↦ by
    simp only [LinearMap.comp_apply, PaperLib.Algebra.Vertex.FormalVertexModuleHom.coe_toLinearMap,
      BranchingSpace.coe_toHom, PaperLib.Algebra.Vertex.FormalVertexModule.comap_field_apply,
      IsVertexSubalgebra.subtypeHom_apply]
    rw [φ.map_ncoeff, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
      (commute_ncoeff_of_mem_commutant W v.2 u.2 n m).eq]⟩⟩
  map_add' _ _ := BranchingSpace.ext_apply fun _ ↦ by simp
  map_smul' _ _ := BranchingSpace.ext_apply fun _ ↦ by simp

private def branchingField {U : Submodule R V} (hU : IsVertexSubalgebra A U)
    (W : PaperLib.Algebra.Vertex.FormalVertexModule A M)
    (W_U : PaperLib.Algebra.Vertex.FormalVertexModule hU.formalVertexAxioms N)
    (hfg : IsFinitelyGenerated W_U) (v : A.commutant U) :
    VertexOperator R (BranchingSpace hU W W_U) :=
  PaperLib.Algebra.Vertex.VertexOperator.ofNcoeff (branchingMode hU W W_U v) fun φ ↦ by
    classical
    obtain ⟨S, hS⟩ := hfg
    let bound : N → ℕ := fun x ↦ ((W.field v.1).exists_forall_ncoeff_apply_eq_zero (φ x)).choose
    let K : ℕ := S.sup bound
    refine ⟨K, fun n hn ↦ BranchingSpace.ext_apply fun y ↦ ?_⟩
    let P : Submodule R N :=
      { carrier := {z : N | ∀ m : ℤ, (K : ℤ) ≤ m → ((W.field v.1)[[m]]) (φ z) = 0}
        zero_mem' := fun _ _ ↦ by simp
        add_mem' := fun hz₁ hz₂ m hm ↦ by simp [hz₁ m hm, hz₂ m hm]
        smul_mem' := fun _ _ hz m hm ↦ by simp [hz m hm] }
    have hPsub : W_U.IsSubmodule P := PaperLib.Algebra.Vertex.FormalVertexModule.isSubmodule_iff.mpr
      fun u z hz k m hm ↦ by
        rw [φ.map_ncoeff, ← mul_apply_eq_comp,
          (commute_ncoeff_of_mem_commutant W v.2 u.2 m k).eq, mul_apply_eq_comp, hz m hm,
          map_zero]
    have hSP : ∀ x ∈ S, x ∈ P := fun x hx m hm ↦ by
      have hle : bound x ≤ K := Finset.le_sup (f := bound) hx
      have hspec : ∀ j : ℤ, (bound x : ℤ) ≤ j → ((W.field v.1)[[j]]) (φ x) = 0 :=
        ((W.field v.1).exists_forall_ncoeff_apply_eq_zero (φ x)).choose_spec
      exact hspec m (by omega)
    have hyP : y ∈ P := by rw [hS P hPsub hSP]; trivial
    exact hyP n hn

private def branchingFieldLinear {U : Submodule R V} (hU : IsVertexSubalgebra A U)
    (W : PaperLib.Algebra.Vertex.FormalVertexModule A M)
    (W_U : PaperLib.Algebra.Vertex.FormalVertexModule hU.formalVertexAxioms N)
    (hfg : IsFinitelyGenerated W_U) :
    A.commutant U →ₗ[R] VertexOperator R (BranchingSpace hU W W_U) where
  toFun := branchingField hU W W_U hfg
  map_add' _ _ := VertexOperator.ext_ncoeff fun _ ↦ LinearMap.ext fun _ ↦
    BranchingSpace.ext_apply fun _ ↦ by simp [branchingField, branchingMode]
  map_smul' _ _ := VertexOperator.ext_ncoeff fun _ ↦ LinearMap.ext fun _ ↦
    BranchingSpace.ext_apply fun _ ↦ by simp [branchingField, branchingMode]

private lemma ncoeff_branchingFieldLinear_apply {U : Submodule R V} (hU : IsVertexSubalgebra A U)
    (W : PaperLib.Algebra.Vertex.FormalVertexModule A M)
    (W_U : PaperLib.Algebra.Vertex.FormalVertexModule hU.formalVertexAxioms N)
    (hfg : IsFinitelyGenerated W_U) (v : A.commutant U) (n : ℤ)
    (φ : BranchingSpace hU W W_U) (x : N) :
    (((branchingFieldLinear hU W W_U hfg v)[[n]]) φ) x = ((W.field v.1)[[n]]) (φ x) := by
  simp [branchingFieldLinear, branchingField, branchingMode]

/-- **Branching module structure**: for a vertex subalgebra $U \le V$, an $A$-module $W$, and a
finitely generated $U$-module $W_U$, `BranchingSpace hU W W_U` carries a canonical formal vertex
module structure over `A.commutant U` with mode action `(v_{(n)} φ)(x) = v^M_{(n)}(φ(x))`. -/
def branchingModule {U : Submodule R V} (hU : IsVertexSubalgebra A U)
    (W : PaperLib.Algebra.Vertex.FormalVertexModule A M)
    (W_U : PaperLib.Algebra.Vertex.FormalVertexModule hU.formalVertexAxioms N)
    (hfg : IsFinitelyGenerated W_U) :
    PaperLib.Algebra.Vertex.FormalVertexModule (A.isVertexSubalgebra_commutant U).formalVertexAxioms
      (BranchingSpace hU W W_U) where
  field := branchingFieldLinear hU W W_U hfg
  field_vacuum := VertexOperator.ext_ncoeff fun n ↦ LinearMap.ext fun φ ↦
    BranchingSpace.ext_apply fun x ↦ by
      rw [ncoeff_branchingFieldLinear_apply, IsVertexSubalgebra.formalVertexAxioms_vacuum,
        W.ncoeff_field_vacuum, ncoeff_scalarField, map_one]; split_ifs <;> rfl
  field_translation v := VertexOperator.ext_ncoeff fun n ↦ LinearMap.ext fun φ ↦
    BranchingSpace.ext_apply fun x ↦ by
      rw [ncoeff_branchingFieldLinear_apply, IsVertexSubalgebra.coe_formalVertexAxioms_translation,
        W.ncoeff_field_translation, ncoeff_derivative, LinearMap.smul_apply, LinearMap.smul_apply,
        BranchingSpace.zsmul_apply, ncoeff_branchingFieldLinear_apply]
  exists_isLocalOfOrder v₁ v₂ := by
    obtain ⟨K, hK⟩ := W.exists_isLocalOfOrder v₁.1 v₂.1
    refine ⟨K, isLocalOfOrder_iff.mpr fun m n ↦ LinearMap.ext fun φ ↦
      BranchingSpace.ext_apply fun x ↦ ?_⟩
    have hev := PaperLib.Algebra.Vertex.VertexOperator.map_localitySum_apply
      (branchingEval hU W W_U x) (A₁ := branchingFieldLinear hU W W_U hfg v₁)
      (A₂ := branchingFieldLinear hU W W_U hfg v₂) (B₁ := W.field v₁.1) (B₂ := W.field v₂.1)
      (fun k ψ ↦ ncoeff_branchingFieldLinear_apply hU W W_U hfg v₁ k ψ x)
      (fun k ψ ↦ ncoeff_branchingFieldLinear_apply hU W W_U hfg v₂ k ψ x) K m n φ
    rwa [isLocalOfOrder_iff.mp hK m n, LinearMap.zero_apply] at hev
  field_ncoeff_apply v₁ v₂ n := VertexOperator.ext_ncoeff fun m ↦ LinearMap.ext fun φ ↦
    BranchingSpace.ext_apply fun x ↦ by
      rw [ncoeff_branchingFieldLinear_apply,
        IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply, W.field_ncoeff_apply]
      exact (map_nthProduct_ncoeff_apply_linear (branchingEval hU W W_U x)
        (fun k ψ ↦ ncoeff_branchingFieldLinear_apply hU W W_U hfg v₁ k ψ x)
        (fun k ψ ↦ ncoeff_branchingFieldLinear_apply hU W W_U hfg v₂ k ψ x) n m φ).symm

/-- Pointwise mode action on `branchingModule hU W W_U hfg`. -/
@[simp, grind =] theorem ncoeff_branchingModule_apply {U : Submodule R V}
    (hU : IsVertexSubalgebra A U) (W : PaperLib.Algebra.Vertex.FormalVertexModule A M)
    (W_U : PaperLib.Algebra.Vertex.FormalVertexModule hU.formalVertexAxioms N)
    (hfg : IsFinitelyGenerated W_U) (v : A.commutant U) (n : ℤ) (φ : BranchingSpace hU W W_U)
    (x : N) :
    ((((branchingModule hU W W_U hfg).field v)[[n]]) φ) x = ((W.field v.1)[[n]]) (φ x) :=
  ncoeff_branchingFieldLinear_apply hU W W_U hfg v n φ x

private lemma vacuum_apply_mem_commutant (A : FormalVertexAxioms R V) {U : Submodule R V}
    (hU : IsVertexSubalgebra A U)
    (φ : BranchingSpace hU (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A)
      (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule hU.formalVertexAxioms)) :
    φ ⟨A.vacuum, hU.vacuum_mem⟩ ∈ A.commutant U := by
  rw [A.mem_commutant_iff_nonneg]
  intro u hu n hn
  have hmap := φ.map_ncoeff ⟨u, hu⟩ n ⟨A.vacuum, hU.vacuum_mem⟩
  simp only [PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule_field] at hmap
  rw [← hmap]
  have h0 : ((hU.formalVertexAxioms.field ⟨u, hu⟩)[[n]]) ⟨A.vacuum, hU.vacuum_mem⟩ = 0 :=
    Subtype.ext (by
      rw [IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply]
      exact A.ncoeff_field_apply_vacuum_of_nonneg u n hn)
  rw [h0, map_zero]

private def commutantToBranchingSelf (A : FormalVertexAxioms R V) {U : Submodule R V}
    (hU : IsVertexSubalgebra A U) (v : A.commutant U) :
    BranchingSpace hU (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A)
      (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule hU.formalVertexAxioms) where
  toHom :=
    { toLinearMap := { toFun := fun u ↦ ((A.field u.1)[[-1]]) v.1,
                         map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
      map_ncoeff' := fun a n b ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk,
          PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule_field,
          IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply,
          PaperLib.Algebra.Vertex.FormalVertexModule.comap_field_apply,
          IsVertexSubalgebra.subtypeHom_apply]
        rw [A.borcherds_iterate a.1 b.1 v.1 n (-1)]
        have h2 : (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose n i • (n.negOnePow : ℤ) •
            ((A.field b.1)[[-1 + n - i]]) (((A.field a.1)[[(i : ℤ)]]) v.1)) = 0 :=
          finsum_eq_zero_of_forall_eq_zero fun i ↦ by
            rw [(A.mem_commutant_iff_nonneg.mp v.2) a.1 a.2 i (Nat.cast_nonneg i),
              map_zero, smul_zero, smul_zero, smul_zero]
        rw [h2, sub_zero, finsum_eq_single _ 0]; · simp
        · intro i hi; rw [(A.mem_commutant_iff_nonneg.mp v.2) b.1 b.2 (-1 + (i : ℤ)) (by omega),
            map_zero, smul_zero, smul_zero] }

/-- **Adjoint branching equivalence**: for any vertex subalgebra $U \le V$ over a
$\mathbb{Q}$-algebra $R$, $\mathrm{Hom}_U(U, V) \simeq C_V(U)$ as formal vertex modules over
`A.commutant U`. -/
def branchingSelfEquiv (A : FormalVertexAxioms R V) {U : Submodule R V}
    (hU : IsVertexSubalgebra A U) :
    PaperLib.Algebra.Vertex.FormalVertexModuleEquiv
      (branchingModule hU (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A)
        (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule hU.formalVertexAxioms)
        (isFinitelyGenerated_selfModule hU.formalVertexAxioms))
      (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule
        (A.isVertexSubalgebra_commutant U).formalVertexAxioms) where
  toLinearEquiv :=
    { toFun := fun φ ↦ ⟨φ ⟨A.vacuum, hU.vacuum_mem⟩, vacuum_apply_mem_commutant A hU φ⟩
      invFun := commutantToBranchingSelf A hU
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl
      left_inv := fun φ ↦ BranchingSpace.ext_apply fun u ↦ by
        have hmap := φ.map_ncoeff u (-1) ⟨A.vacuum, hU.vacuum_mem⟩
        simp only [PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule_field] at hmap
        change ((A.field u.1)[[-1]]) (φ ⟨A.vacuum, hU.vacuum_mem⟩) = φ u
        rw [← hmap]; congr 1
        exact Subtype.ext (by
          rw [IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply]
          exact A.ncoeff_neg_one_field_apply_vacuum u.1)
      right_inv := fun v ↦ Subtype.ext (by change ((A.field A.vacuum)[[-1]]) v.1 = v.1; simp) }
  map_ncoeff' v n φ := Subtype.ext (by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, ncoeff_branchingModule_apply,
      PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule_field,
      IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply])

/-- Evaluating `branchingSelfEquiv A hU` on $\varphi$ returns $\varphi(\lvert 0 \rangle)$. -/
@[simp, grind =] theorem branchingSelfEquiv_apply (A : FormalVertexAxioms R V) {U : Submodule R V}
    (hU : IsVertexSubalgebra A U)
    (φ : BranchingSpace hU (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A)
      (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule hU.formalVertexAxioms)) :
    (branchingSelfEquiv A hU φ : V) = φ ⟨A.vacuum, hU.vacuum_mem⟩ := by simp [branchingSelfEquiv]

/-- Evaluating `(branchingSelfEquiv A hU).symm v` on $u \in U$ returns $u_{(-1)} v$. -/
@[simp, grind =] theorem branchingSelfEquiv_symm_apply (A : FormalVertexAxioms R V)
    {U : Submodule R V} (hU : IsVertexSubalgebra A U) (v : A.commutant U) (u : U) :
    ((branchingSelfEquiv A hU).symm v) u = ((A.field u.1)[[-1]]) v.1 := by
  rw [← PaperLib.Algebra.Vertex.FormalVertexModuleEquiv.coe_toLinearEquiv,
    PaperLib.Algebra.Vertex.FormalVertexModuleEquiv.symm_def]; rfl
end BranchingModule
end Branching

end TauCeti.FormalVertexModule

/-! ### 5. Unique maximal proper vertex ideal and simple quotients -/

namespace TauCeti.FormalVertexAxioms

section MaxProperIdealRing
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Arbitrary suprema of two-sided vertex ideals are two-sided vertex ideals. -/
theorem isVertexIdeal_sSup {A : FormalVertexAxioms R V} {ℐ : Set (Submodule R V)}
    (hℐ : ∀ I ∈ ℐ, A.IsVertexIdeal I) : A.IsVertexIdeal (sSup ℐ) :=
  isVertexIdeal_iff.mpr fun a x hx n ↦ by
    let P : Submodule R V :=
      { carrier := {y : V | ((A.field a)[[n]]) y ∈ sSup ℐ ∧ ((A.field y)[[n]]) a ∈ sSup ℐ}
        zero_mem' := by simp
        add_mem' := fun hy₁ hy₂ ↦ ⟨by rw [map_add]; exact Submodule.add_mem _ hy₁.1 hy₂.1, by
          simpa using Submodule.add_mem _ hy₁.2 hy₂.2⟩
        smul_mem' := fun r _ hy ↦ ⟨by simpa using Submodule.smul_mem _ r hy.1, by
          simpa using Submodule.smul_mem _ r hy.2⟩ }
    exact (sSup_le fun I hI _ hy ↦
      ⟨le_sSup hI ((hℐ I hI).ncoeff_right_mem a hy n),
        le_sSup hI ((hℐ I hI).ncoeff_left_mem hy a n)⟩ : sSup ℐ ≤ P) hx

/-- The supremum of all proper two-sided vertex ideals of $A$. -/
def maxProperVertexIdeal (A : FormalVertexAxioms R V) : Submodule R V :=
  sSup {I : Submodule R V | A.IsVertexIdeal I ∧ I ≠ ⊤}

/-- Definitional unfolding of `TauCeti.FormalVertexAxioms.maxProperVertexIdeal`. -/
lemma maxProperVertexIdeal_def (A : FormalVertexAxioms R V) :
    A.maxProperVertexIdeal = sSup {I : Submodule R V | A.IsVertexIdeal I ∧ I ≠ ⊤} := by rfl

/-- `A.maxProperVertexIdeal` is a two-sided vertex ideal of $A$. -/
theorem isVertexIdeal_maxProperVertexIdeal (A : FormalVertexAxioms R V) :
    A.IsVertexIdeal A.maxProperVertexIdeal := isVertexIdeal_sSup fun _ hI ↦ hI.1

/-- Every proper two-sided vertex ideal of $A$ is contained in `A.maxProperVertexIdeal`. -/
theorem le_maxProperVertexIdeal (A : FormalVertexAxioms R V) {I : Submodule R V}
    (hI : A.IsVertexIdeal I) (hItop : I ≠ ⊤) : I ≤ A.maxProperVertexIdeal :=
  le_sSup ⟨hI, hItop⟩
end MaxProperIdealRing

section MaxProperIdealFieldAnyChar
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over a field $K$ with $V_{(0)} = K\lvert 0 \rangle$, every proper vertex ideal has trivial
intersection with $V_{(0)}$. -/
theorem inf_weight_zero_eq_bot_of_isVertexIdeal (A : FormalVertexAxioms K V)
    {wt : ℤ → Submodule K V} (hwt0 : wt 0 = Submodule.span K {A.vacuum}) {I : Submodule K V}
    (hI : A.IsVertexIdeal I) (hItop : I ≠ ⊤) : I ⊓ wt 0 = ⊥ := by
  rw [eq_bot_iff]; intro v ⟨hvI, hv0⟩
  have hv0' : v ∈ Submodule.span K {A.vacuum} := by rwa [← hwt0]
  rcases Submodule.mem_span_singleton.mp hv0' with ⟨c, rfl⟩
  by_cases hc : c = 0
  · subst hc; simp
  · exfalso
    have hvac : A.vacuum ∈ I := by
      have h := I.smul_mem c⁻¹ hvI; rwa [inv_smul_smul₀ hc] at h
    exact hItop (hI.vacuum_mem_iff_eq_top.mp hvac)
end MaxProperIdealFieldAnyChar

section MaxProperIdealField
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

private lemma mem_of_sum_eigenvectors {L0 : V →ₗ[K] V} {wt : ℤ → Submodule K V}
    (heig : ∀ (n : ℤ) {v : V}, v ∈ wt n → L0 v = (n : K) • v)
    {I : Submodule K V} (hIL0 : ∀ ⦃x : V⦄, x ∈ I → L0 x ∈ I) :
    ∀ (s : Finset ℤ) (f : ℤ → V), (∀ n ∈ s, f n ∈ wt n) →
      (∑ n ∈ s, f n) ∈ I → ∀ n ∈ s, f n ∈ I := by
  intro s; induction s using Finset.strongInduction with
  | H s ih =>
    intro f hwt hsum n hn
    by_cases hsing : s.erase n = ∅
    · have hs : s = {n} := by
        ext m; simp only [Finset.mem_singleton]
        refine ⟨fun hm ↦ ?_, fun hm ↦ hm ▸ hn⟩
        by_contra hne; exact Finset.notMem_empty m (hsing ▸ Finset.mem_erase.mpr ⟨hne, hm⟩)
      simpa [hs] using hsum
    · let g : ℤ → V := fun m ↦ ((m : K) - (n : K)) • f m
      have hgsum : (∑ m ∈ s.erase n, g m) ∈ I := by
        have hy := I.sub_mem (hIL0 hsum) (I.smul_mem (n : K) hsum)
        have heq : L0 (∑ m ∈ s, f m) - (n : K) • (∑ m ∈ s, f m) = ∑ m ∈ s.erase n, g m := by
          rw [map_sum, smul_sum, ← sum_sub_distrib, ← Finset.add_sum_erase s _ hn,
            heig n (hwt n hn), sub_self, zero_add]
          exact sum_congr rfl fun m hm ↦ by
            rw [heig m (hwt m (Finset.mem_of_mem_erase hm)), ← sub_smul]
        rwa [heq] at hy
      have hmem : ∀ m ∈ s.erase n, f m ∈ I := fun m hm ↦ by
        have hgm := ih (s.erase n) (Finset.erase_ssubset hn) g
          (fun j hj ↦ (wt j).smul_mem _ (hwt j (Finset.mem_of_mem_erase hj))) hgsum m hm
        have hne : (m : K) - (n : K) ≠ 0 :=
          sub_ne_zero.mpr (Int.cast_injective.ne (Finset.ne_of_mem_erase hm))
        have hsc := I.smul_mem ((m : K) - (n : K))⁻¹ hgm; rwa [inv_smul_smul₀ hne] at hsc
      have hfn : f n = (∑ m ∈ s, f m) - ∑ m ∈ s.erase n, f m := by
        rw [← Finset.add_sum_erase s f hn, add_sub_cancel_right]
      rw [hfn]; exact I.sub_mem hsum (Submodule.sum_mem I hmem)

/-- **Automatic homogeneity of vertex ideals**: under an integer $L_0$-eigenspace grading
($L_0 = A.\mathrm{virasoroMode}\,\omega\,0$), every vertex ideal $I$ equals
$\bigsqcup_{n \in \mathbb{Z}} (I \sqcap V_{(n)})$. -/
theorem isGraded_of_isVertexIdeal (A : FormalVertexAxioms K V) {ω : V} {wt : ℤ → Submodule K V}
    (hInt : DirectSum.IsInternal wt)
    (heig : ∀ (n : ℤ) {v : V}, v ∈ wt n → A.virasoroMode ω 0 v = (n : K) • v)
    {I : Submodule K V} (hI : A.IsVertexIdeal I) : I = ⨆ n : ℤ, I ⊓ wt n := by
  classical
  refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun _ ↦ inf_le_left)
  let e : (⨁ n : ℤ, wt n) ≃ₗ[K] V := LinearEquiv.ofBijective (DirectSum.coeLinearMap wt) hInt
  let d : ⨁ n : ℤ, wt n := e.symm x
  have hsum_eq : ∑ n ∈ d.support, (d n : V) = x :=
    (DirectSum.coeLinearMap_eq_dfinsuppSum wt d).symm.trans (e.apply_symm_apply x)
  have hcomp := mem_of_sum_eigenvectors (L0 := A.virasoroMode ω 0) heig
    (fun y hy ↦ by rw [virasoroMode_apply]; exact hI.ncoeff_right_mem ω hy 1)
    d.support (fun n ↦ (d n : V)) (fun n _ ↦ (d n).2) (hsum_eq.symm ▸ hx)
  rw [← hsum_eq]
  exact Submodule.sum_mem _ fun n hn ↦ Submodule.mem_iSup_of_mem n ⟨hcomp n hn, (d n).2⟩

/-- Under an integer $L_0$-eigenspace grading with $V_{(0)} = K\lvert 0 \rangle$, every proper
vertex ideal lies in $\bigsqcup_{n \ne 0} V_{(n)}$. -/
theorem le_iSup_ne_zero_of_isVertexIdeal (A : FormalVertexAxioms K V) {ω : V}
    {wt : ℤ → Submodule K V} (hInt : DirectSum.IsInternal wt)
    (heig : ∀ (n : ℤ) {v : V}, v ∈ wt n → A.virasoroMode ω 0 v = (n : K) • v)
    (hwt0 : wt 0 = Submodule.span K {A.vacuum}) {I : Submodule K V}
    (hI : A.IsVertexIdeal I) (hItop : I ≠ ⊤) : I ≤ ⨆ (n : ℤ) (_ : n ≠ 0), wt n := by
  rw [A.isGraded_of_isVertexIdeal hInt heig hI]; refine iSup_le fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · rw [A.inf_weight_zero_eq_bot_of_isVertexIdeal hwt0 hI hItop]; exact bot_le
  · exact le_trans inf_le_right (le_iSup₂ (f := fun (m : ℤ) (_ : m ≠ 0) ↦ wt m) n hn)

/-- Under an integer $L_0$-eigenspace grading of a nontrivial formal vertex algebra with
$V_{(0)} = K\lvert 0 \rangle$, `A.maxProperVertexIdeal ≠ ⊤`. -/
theorem maxProperVertexIdeal_ne_top [Nontrivial V] (A : FormalVertexAxioms K V) {ω : V}
    {wt : ℤ → Submodule K V} (hInt : DirectSum.IsInternal wt)
    (heig : ∀ (n : ℤ) {v : V}, v ∈ wt n → A.virasoroMode ω 0 v = (n : K) • v)
    (hwt0 : wt 0 = Submodule.span K {A.vacuum}) : A.maxProperVertexIdeal ≠ ⊤ := by
  have hle : A.maxProperVertexIdeal ≤ ⨆ (n : ℤ) (_ : n ≠ 0), wt n :=
    sSup_le fun _ ⟨hI, hItop⟩ ↦ A.le_iSup_ne_zero_of_isVertexIdeal hInt heig hwt0 hI hItop
  intro htop
  have hind := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top wt).mp hInt).1
  exact A.vacuum_ne_zero (Submodule.disjoint_def.mp (iSupIndep_def.mp hind 0) A.vacuum
    (by rw [hwt0]; exact Submodule.subset_span rfl) (hle (by rw [htop]; trivial)))

/-- **Simple quotient theorem**: under an integer $L_0$-eigenspace grading of a nontrivial formal
vertex algebra with $V_{(0)} = K\lvert 0 \rangle$, $A / A.\mathrm{maxProperVertexIdeal}$ is
simple. -/
theorem isSimple_quotient_maxProperVertexIdeal [Nontrivial V] (A : FormalVertexAxioms K V) {ω : V}
    {wt : ℤ → Submodule K V} (hInt : DirectSum.IsInternal wt)
    (heig : ∀ (n : ℤ) {v : V}, v ∈ wt n → A.virasoroMode ω 0 v = (n : K) • v)
    (hwt0 : wt 0 = Submodule.span K {A.vacuum}) :
    A.isVertexIdeal_maxProperVertexIdeal.quotient.IsSimple := by
  let hJ := A.isVertexIdeal_maxProperVertexIdeal; rw [isSimple_iff]
  refine ⟨Submodule.Quotient.nontrivial_iff.mpr (A.maxProperVertexIdeal_ne_top hInt heig hwt0),
    fun Q hQ ↦ ?_⟩
  let I : Submodule K V := Q.comap hJ.mkHom.toLinearMap
  have hI : A.IsVertexIdeal I := TauCeti.FormalVertexHom.isVertexIdeal_comap hJ.mkHom hQ
  by_cases hItop : I = ⊤
  · right; rw [eq_top_iff]; intro q _; obtain ⟨v, rfl⟩ := hJ.mkHom_surjective q
    exact (by rw [hItop]; trivial : v ∈ I)
  · left; rw [eq_bot_iff]; intro q hq; obtain ⟨v, rfl⟩ := hJ.mkHom_surjective q
    rw [Submodule.mem_bot, hJ.mkHom_apply, Submodule.Quotient.mk_eq_zero]
    exact A.le_maxProperVertexIdeal hI hItop hq

/-- **Uniqueness of the maximal proper vertex ideal**: a vertex ideal $J$ has simple quotient
$A / J$ if and only if $J = A.\mathrm{maxProperVertexIdeal}$. -/
theorem unique_maximal_proper_vertexIdeal [Nontrivial V] (A : FormalVertexAxioms K V) {ω : V}
    {wt : ℤ → Submodule K V} (hInt : DirectSum.IsInternal wt)
    (heig : ∀ (n : ℤ) {v : V}, v ∈ wt n → A.virasoroMode ω 0 v = (n : K) • v)
    (hwt0 : wt 0 = Submodule.span K {A.vacuum}) {J : Submodule K V} (hJ : A.IsVertexIdeal J) :
    hJ.quotient.IsSimple ↔ J = A.maxProperVertexIdeal := by
  refine ⟨fun hSimp ↦ ?_, fun hEq ↦ by
    subst hEq; exact A.isSimple_quotient_maxProperVertexIdeal hInt heig hwt0⟩
  have hle : J ≤ A.maxProperVertexIdeal :=
    A.le_maxProperVertexIdeal hJ (Submodule.Quotient.nontrivial_iff.mp hSimp.nontrivial)
  let Q : Submodule K (V ⧸ J) := A.maxProperVertexIdeal.map hJ.mkHom.toLinearMap
  have hQ : hJ.quotient.IsVertexIdeal Q := isVertexIdeal_iff.mpr fun q y hy n ↦ by
    obtain ⟨a, rfl⟩ := hJ.mkHom_surjective q; rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact ⟨Submodule.mem_map.mpr ⟨((A.field a)[[n]]) x,
        A.isVertexIdeal_maxProperVertexIdeal.ncoeff_right_mem a hx n, by
        simp [hJ.ncoeff_quotient_field_mk]⟩,
      Submodule.mem_map.mpr ⟨((A.field x)[[n]]) a,
        A.isVertexIdeal_maxProperVertexIdeal.ncoeff_left_mem hx a n, by
        simp [hJ.ncoeff_quotient_field_mk]⟩⟩
  rcases hSimp.eq_bot_or_eq_top hQ with hQbot | hQtop
  · refine le_antisymm hle fun x hx ↦ ?_
    have hmk : hJ.mkHom x ∈ Q := Submodule.mem_map_of_mem hx
    rw [hQbot, Submodule.mem_bot, hJ.mkHom_apply, Submodule.Quotient.mk_eq_zero] at hmk; exact hmk
  · exfalso; rcases Submodule.mem_map.mp (by rw [hQtop]; trivial : hJ.mkHom A.vacuum ∈ Q) with
      ⟨x, hx, hxq⟩
    rw [FormalVertexHom.coe_toLinearMap, hJ.mkHom_apply, hJ.mkHom_apply,
      Submodule.Quotient.eq] at hxq
    exact (A.maxProperVertexIdeal_ne_top hInt heig hwt0)
      (A.isVertexIdeal_maxProperVertexIdeal.vacuum_mem_iff_eq_top.mp
        (by simpa using A.maxProperVertexIdeal.sub_mem hx (hle hxq)))
end MaxProperIdealField

/-! ### 6. Concrete non-vacuity and separation witnesses -/

section Witnesses
open CurrentAlgebra Polynomial

attribute [local instance 1100] HahnSeries.instAlgebra

private theorem two_heisenberg_coset_aux {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (A : FormalVertexAxioms K V) (h₀ h₁ ωV : V)
    (hvac : A.vacuum ≠ 0) (h00_zero : ((A.field h₀)[[0]]) h₀ = 0)
    (h00_one : ((A.field h₀)[[1]]) h₀ = A.vacuum)
    (h00_ge2 : ∀ n : ℤ, 2 ≤ n → ((A.field h₀)[[n]]) h₀ = 0)
    (h10_zero : ((A.field h₁)[[0]]) h₀ = 0) (h10_one : ((A.field h₁)[[1]]) h₀ = 0)
    (h10_ge2 : ∀ n : ℤ, 2 ≤ n → ((A.field h₁)[[n]]) h₀ = 0)
    (hsum : ωV = (2 : K)⁻¹ • ((A.field h₀)[[-1]]) h₀ + (2 : K)⁻¹ • ((A.field h₁)[[-1]]) h₁)
    (hV_conf : A.IsConformalVector ωV 2)
    (hcomm : ∀ m : ℤ, ∀ w : V, A.virasoroMode ωV m (((A.field h₀)[[-1]]) w) =
      ((A.field h₀)[[m - 1]]) w + ((A.field h₀)[[-1]]) (A.virasoroMode ωV m w)) :
    let U := A.commutant (Submodule.span K ({h₁} : Set V))
    let ωU := (2 : K)⁻¹ • ((A.field h₀)[[-1]]) h₀
    A.commutant ⊤ < LinearMap.ker (A.virasoroMode 0 (-1)) ∧
    ∃ (hωU : ωU ∈ U) (hmem : ωV - ωU ∈ A.commutant U),
      (A.isVertexSubalgebra_commutant
        (Submodule.span K ({h₁} : Set V))).formalVertexAxioms.IsConformalVector ⟨ωU, hωU⟩ 1 ∧
      (A.isVertexSubalgebra_commutant U).formalVertexAxioms.IsConformalVector ⟨ωV - ωU, hmem⟩ 1 ∧
      ∀ m n : ℤ, Commute (A.virasoroMode ωU m) (A.virasoroMode (ωV - ωU) n) := by
  intro U ωU
  have hstrict : A.commutant ⊤ < LinearMap.ker (A.virasoroMode 0 (-1)) := by
    refine lt_of_le_of_ne (A.commutant_le_ker_virasoroMode_neg_one trivial) fun heq ↦ ?_
    have hh0 : h₀ ∈ A.commutant ⊤ := by rw [heq]; simp
    exact hvac (h00_one.symm.trans ((mem_commutant_iff_nonneg.mp hh0) h₀ trivial 1 (by omega)))
  have hh0_U : h₀ ∈ U := mem_commutant_iff_nonneg.mpr fun u hu n hn ↦ by
    rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
    rw [map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply]
    suffices ((A.field h₁)[[n]]) h₀ = 0 by rw [this, smul_zero]
    rcases hn.eq_or_lt with rfl | hpos
    · exact h10_zero
    · rcases (Int.add_one_le_iff.mpr hpos).eq_or_lt with h1 | hge2
      · rw [← h1, zero_add]; exact h10_one
      · exact h10_ge2 n (by omega)
  have hU_sub := A.isVertexSubalgebra_commutant (Submodule.span K ({h₁} : Set V))
  have hωU_mem : ωU ∈ U := U.smul_mem _ (hU_sub.ncoeff_mem hh0_U hh0_U (-1))
  have hh1_C : h₁ ∈ A.commutant U :=
    A.le_commutant_commutant (Submodule.span K ({h₁} : Set V)) (Submodule.subset_span rfl)
  have hC_sub := A.isVertexSubalgebra_commutant U
  have hmem : ωV - ωU ∈ A.commutant U := by
    rw [(eq_sub_of_add_eq' hsum.symm).symm]
    exact (A.commutant U).smul_mem _ (hC_sub.ncoeff_mem hh1_C hh1_C (-1))
  have hLV_mode (m : ℤ) (hm : 0 ≤ m) : A.virasoroMode ωV m ωU = (2 : K)⁻¹ •
      (((A.field h₀)[[m - 1]]) h₀ + ((A.field h₀)[[-1]]) (((A.field h₀)[[m - 1]]) A.vacuum)) := by
    have h0vac : A.virasoroMode ωV m h₀ = ((A.field h₀)[[m - 1]]) A.vacuum := by
      conv_lhs => rw [← A.ncoeff_neg_one_field_apply_vacuum h₀]
      rw [hcomm m A.vacuum, A.virasoroMode_apply_vacuum_of_ge_neg_one ωV (by omega),
        map_zero, add_zero]
    dsimp only [ωU]; rw [map_smul, hcomm m h₀, h0vac]
  have hLV_eq (k : ℤ) (hk : 0 ≤ k) : ((A.field ωU)[[k]]) ωU = ((A.field ωV)[[k]]) ωU := by
    have h := A.virasoroMode_eq_of_sub_mem_commutant hmem (n := k - 1) (by omega) hωU_mem
    simpa [virasoroMode_apply, show k - 1 + 1 = k by omega] using h.symm
  have hconfU : hU_sub.formalVertexAxioms.IsConformalVector ⟨ωU, hωU_mem⟩ 1 := by
    rw [isConformalVector_iff]; refine ⟨?_, ?_, ?_, ?_, fun j hj ↦ ?_⟩
    · ext u; rw [IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply,
        IsVertexSubalgebra.coe_formalVertexAxioms_translation]
      have h := A.virasoroMode_eq_of_sub_mem_commutant hmem (n := -1) (le_refl (-1)) u.2
      simpa [virasoroMode_apply, hV_conf.ncoeff_zero_eq_translation] using h.symm
    · apply Subtype.ext
      rw [IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply, hLV_eq 1 (by omega)]
      have h0 := hLV_mode 0 (le_refl 0)
      rw [show (0 : ℤ) - 1 = -1 by omega, A.ncoeff_neg_one_field_apply_vacuum,
        virasoroMode_apply, zero_add] at h0
      rw [h0, ← two_smul K, smul_smul, SetLike.val_smul]; dsimp only [ωU]
      rw [smul_smul, inv_mul_cancel₀ two_ne_zero, mul_inv_cancel₀ two_ne_zero]
    · apply Subtype.ext
      rw [IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply, hLV_eq 2 (by omega)]
      have h1 := hLV_mode 1 (by omega)
      rw [show (1 : ℤ) - 1 = 0 by omega, h00_zero,
        A.ncoeff_field_apply_vacuum_of_nonneg h₀ 0 (le_refl 0)] at h1
      simpa [virasoroMode_apply] using h1
    · apply Subtype.ext
      rw [IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply, hLV_eq 3 (by omega)]
      have h2 := hLV_mode 2 (by omega)
      rw [show (2 : ℤ) - 1 = 1 by omega, h00_one,
        A.ncoeff_field_apply_vacuum_of_nonneg h₀ 1 (by omega), map_zero, add_zero] at h2
      simpa [virasoroMode_apply, IsVertexSubalgebra.formalVertexAxioms_vacuum, one_div] using h2
    · apply Subtype.ext
      rw [IsVertexSubalgebra.coe_ncoeff_formalVertexAxioms_field_apply, hLV_eq j (by omega)]
      have hj' := hLV_mode (j - 1) (by omega)
      rw [show j - 1 - 1 = j - 2 by omega, h00_ge2 (j - 2) (by omega),
        A.ncoeff_field_apply_vacuum_of_nonneg h₀ (j - 2) (by omega), map_zero, add_zero,
        smul_zero] at hj'
      simpa [virasoroMode_apply, show j - 1 + 1 = j by omega] using hj'
  exact ⟨hstrict, hωU_mem, hmem, hconfU, by simpa [show (2 : K) - 1 = 1 by ring] using
      A.isConformalVector_sub_of_mem_commutant hV_conf hU_sub hωU_mem hconfU hmem,
    A.commute_virasoroMode_sub_of_mem_commutant hωU_mem hmem⟩

private lemma end_lie_apply_neg_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {L : Module.End K V} {F G : VertexOperator K V} (hFG : F = G) {m : ℤ}
    (heq : ⁅L, G[[-1]]⁆ = -(((-1 : ℤ) : K) • G[[m + -1]])) (w : V) :
    L ((F[[-1]]) w) = (F[[m - 1]]) w + (F[[-1]]) (L w) := by
  subst hFG; have hw := LinearMap.congr_fun heq w
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp] at hw
  simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, neg_neg,
    show m + -1 = m - 1 by omega] at hw
  exact eq_add_of_sub_eq hw

private lemma two_heisenberg_witness_cast {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} {U : Submodule K V}
    {ωV ωV' ωU : V} (hω : ωV = ωV') (hU : IsVertexSubalgebra A U)
    (h : A.commutant ⊤ < LinearMap.ker (A.virasoroMode 0 (-1)) ∧
      ∃ (hωU : ωU ∈ U) (hmem : ωV' - ωU ∈ A.commutant U),
        hU.formalVertexAxioms.IsConformalVector ⟨ωU, hωU⟩ 1 ∧
        (A.isVertexSubalgebra_commutant U).formalVertexAxioms.IsConformalVector ⟨ωV' - ωU, hmem⟩ 1 ∧
        ∀ m n : ℤ, Commute (A.virasoroMode ωU m) (A.virasoroMode (ωV' - ωU) n)) :
    A.commutant ⊤ < LinearMap.ker (A.virasoroMode 0 (-1)) ∧
    ∃ (U' : Submodule K V) (ωU' : V) (hU' : IsVertexSubalgebra A U') (hωU : ωU' ∈ U')
      (hmem : ωV - ωU' ∈ A.commutant U'),
      hU'.formalVertexAxioms.IsConformalVector ⟨ωU', hωU⟩ 1 ∧
      (A.isVertexSubalgebra_commutant U').formalVertexAxioms.IsConformalVector ⟨ωV - ωU', hmem⟩ 1 ∧
      ∀ m n : ℤ, Commute (A.virasoroMode ωU' m) (A.virasoroMode (ωV - ωU') n) := by
  subst hω; rcases h with ⟨hstrict, hωU, hmem, hconfU, hconfC, hcomm⟩
  exact ⟨hstrict, U, ωU, hU, hωU, hmem, hconfU, hconfC, hcomm⟩

/-- **Rank-$2$ Heisenberg GKO coset decomposition**: over any characteristic-zero field $K$ and
orthonormal rank-$2$ abelian Lie algebra $(H, \Phi, a, e)$ with $\Phi(e_1, e_0) = 0$, the
commutant $U = C_V(K h_1)$ and its commutant $C_V(U)$ carry commuting $c = 1$ conformal vectors
$\omega_U = \frac{1}{2}(h_0)_{(-1)} h_0$ and $\omega_V - \omega_U = \frac{1}{2}(h_1)_{(-1)} h_1$,
while $C_V(V) < \ker L^0_{-1}$ strictly. -/
theorem heisenberg_rank_two_coset {K H : Type*} [Field K] [CharZero K] [LieRing H]
    [LieAlgebra K H] [IsLieAbelian H] (Φ : LinearMap.BilinForm K H) (hΦ : Φ.lieInvariant H)
    (hΦs : Φ.IsSymm) (a : K) (e : Fin 2 → H)
    (hdual : ∀ x : H, ∑ i : Fin 2, (-a * Φ x (e i)) • e i = x)
    (hnorm : ∀ i : Fin 2, -a * Φ (e i) (e i) = 1) (horth : Φ (e 1) (e 0) = 0) :
    let A := affineVertexAlgebra Φ hΦ hΦs a
    let h₀ := affineStateEmbedding Φ hΦ hΦs a (e 0)
    let h₁ := affineStateEmbedding Φ hΦ hΦs a (e 1)
    let U := A.commutant (Submodule.span K ({h₁} : Set _))
    let ωV := heisenbergConformalVector Φ hΦ hΦs a e e
    let ωU := (2 : K)⁻¹ • ((A.field h₀)[[-1]]) h₀
    A.commutant ⊤ < LinearMap.ker (A.virasoroMode 0 (-1)) ∧
    ∃ (hωU : ωU ∈ U) (hmem : ωV - ωU ∈ A.commutant U),
      (A.isVertexSubalgebra_commutant
        (Submodule.span K ({h₁} : Set _))).formalVertexAxioms.IsConformalVector ⟨ωU, hωU⟩ 1 ∧
      (A.isVertexSubalgebra_commutant U).formalVertexAxioms.IsConformalVector ⟨ωV - ωU, hmem⟩ 1 ∧
      ∀ m n : ℤ, Commute (A.virasoroMode ωU m) (A.virasoroMode (ωV - ωU) n) := by
  intro A h₀ h₁ _U ωV _ωU
  have hterm (i : Fin 2) :
      ((vacuumCurrentField Φ hΦ hΦs a (e i))[[-1]])
        (((vacuumCurrentField Φ hΦ hΦs a (e i))[[-1]]) (CurrentAlgebra.vacuum Φ hΦ hΦs a)) =
      ((A.field (affineStateEmbedding Φ hΦ hΦs a (e i)))[[-1]])
        (affineStateEmbedding Φ hΦ hΦs a (e i)) :=
    (congrArg (fun x ↦ ((vacuumCurrentField Φ hΦ hΦs a (e i))[[-1]]) x)
      (affineStateEmbedding_apply Φ hΦ hΦs a (e i)).symm).trans
    (congrArg (fun f ↦ (f[[-1]]) (affineStateEmbedding Φ hΦ hΦs a (e i)))
      (affineVertexAlgebra_field_affineStateEmbedding Φ hΦ hΦs a (e i)).symm)
  have hsum : ωV = (2 : K)⁻¹ • ((A.field h₀)[[-1]]) h₀ + (2 : K)⁻¹ • ((A.field h₁)[[-1]]) h₁ :=
    (heisenbergConformalVector_def Φ hΦ hΦs a e e).trans <|
      (congrArg ((2 : K)⁻¹ • ·) (Fin.sum_univ_two _)).trans <| (smul_add _ _ _).trans <|
        congrArg₂ (· + ·) (congrArg ((2 : K)⁻¹ • ·) (hterm 0)) (congrArg ((2 : K)⁻¹ • ·) (hterm 1))
  have hc : (Fintype.card (Fin 2) : K) = 2 := by simp
  exact two_heisenberg_coset_aux A h₀ h₁ ωV
    (fun h ↦ CurrentAlgebra.vacuum_ne_zero _ _ _ _
      ((affineVertexAlgebra_vacuum Φ hΦ hΦs a).symm.trans h))
    ((ncoeff_zero_affineStateEmbedding Φ hΦ hΦs a (e 0) (e 0)).trans
      ((congrArg _ (trivial_lie_zero H H (e 0) (e 0))).trans (map_zero _)))
    ((ncoeff_one_affineStateEmbedding Φ hΦ hΦs a (e 0) (e 0)).trans
      ((congrArg (· • _) (hnorm 0)).trans
        ((one_smul K _).trans (affineVertexAlgebra_vacuum Φ hΦ hΦs a).symm)))
    (fun _ hn ↦ ncoeff_affineStateEmbedding_eq_zero_of_two_le _ _ _ _ _ _ hn)
    ((ncoeff_zero_affineStateEmbedding Φ hΦ hΦs a (e 1) (e 0)).trans
      ((congrArg _ (trivial_lie_zero H H (e 1) (e 0))).trans (map_zero _)))
    ((ncoeff_one_affineStateEmbedding Φ hΦ hΦs a (e 1) (e 0)).trans
      ((congrArg (fun r ↦ (-a * r) • _) horth).trans
        ((congrArg (· • _) (mul_zero _)).trans (zero_smul K _))))
    (fun _ hn ↦ ncoeff_affineStateEmbedding_eq_zero_of_two_le _ _ _ _ _ _ hn)
    hsum (hc ▸ isConformalVector_heisenbergConformalVector Φ hΦ hΦs a e e hdual hnorm)
    (fun m w ↦ end_lie_apply_neg_one
      (affineVertexAlgebra_field_affineStateEmbedding Φ hΦ hΦs a (e 0))
      (lie_virasoroMode_heisenbergConformalVector_vacuumCurrentField
        Φ hΦ hΦs a e e hdual (e 0) m (-1)) w)

/-- **Concrete rank-$2$ rational Heisenberg GKO coset & strictness witness**: in the rank-$2$
rational Heisenberg vertex algebra $H_2$ ($c_V = 2$), `commutant ⊤ < ker (L^0_{-1})` strictly,
and $H_2$ admits a nontrivial GKO coset decomposition $c_V = 1 + 1$ with commuting Virasoro
modes. -/
theorem heisenberg_rank_two_coset_witness :
    let A := affineVertexAlgebra (ratHeisenbergBilin 2)
      (lieInvariant_of_isLieAbelian (ratHeisenbergBilin 2)) (ratHeisenbergBilin_isSymm 2) (-1 : ℚ)
    let ωV := ratHeisenbergConformalVector 2
    A.commutant ⊤ < LinearMap.ker (A.virasoroMode 0 (-1)) ∧
    ∃ (U : Submodule ℚ _) (ωU : _) (hU : IsVertexSubalgebra A U) (hωU : ωU ∈ U)
      (hmem : ωV - ωU ∈ A.commutant U),
      hU.formalVertexAxioms.IsConformalVector ⟨ωU, hωU⟩ 1 ∧
      (A.isVertexSubalgebra_commutant U).formalVertexAxioms.IsConformalVector ⟨ωV - ωU, hmem⟩ 1 ∧
      ∀ m n : ℤ, Commute (A.virasoroMode ωU m) (A.virasoroMode (ωV - ωU) n) := by
  have hΦ10 : ratHeisenbergBilin 2 (ratHeisenbergGen 2 1) (ratHeisenbergGen 2 0) = 0 := by
    rw [ratHeisenbergBilin_apply, coe_ratHeisenbergGen, coe_ratHeisenbergGen]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single]
  exact two_heisenberg_witness_cast (ratHeisenbergConformalVector_def 2)
    ((affineVertexAlgebra (ratHeisenbergBilin 2)
      (lieInvariant_of_isLieAbelian (ratHeisenbergBilin 2)) (ratHeisenbergBilin_isSymm 2)
      (-1 : ℚ)).isVertexSubalgebra_commutant _)
    (heisenberg_rank_two_coset (ratHeisenbergBilin 2)
      (lieInvariant_of_isLieAbelian (ratHeisenbergBilin 2)) (ratHeisenbergBilin_isSymm 2) (-1 : ℚ)
      (ratHeisenbergGen 2) sum_ratHeisenbergGen_dual ratHeisenbergGen_norm hΦ10)

/-- **Complex Virasoro-unitary & conformal-embedding witness**: on `(ℂ, 0)` with
$B(z, w) = \bar{z} w$, $B$ is Virasoro-unitary for $\omega = 0$, `commutant ⊤ = span ℂ {1}`,
and the quotient by `maxProperVertexIdeal` is simple. -/
theorem conformalEmbedding_complex_witness :
    let A := Derivation.formalVertexAxioms (0 : Derivation ℂ ℂ ℂ)
    let B : ℂ →ₛₗ[starRingEnd ℂ] ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun z ↦ LinearMap.mulLeft ℂ (starRingEnd ℂ z)
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
    A.IsVirasoroUnitaryForm 0 B ∧ A.commutant ⊤ = Submodule.span ℂ {A.vacuum} ∧
      A.isVertexIdeal_maxProperVertexIdeal.quotient.IsSimple := by
  intro A B
  have hB : A.IsVirasoroUnitaryForm 0 B := ⟨fun _ _ ↦ by simp [B, mul_comm], fun v hv ↦ by
    simp only [B, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mulLeft_apply,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv), fun _ _ _ ↦ by simp [B]⟩
  have hconf : A.IsConformalVector 0 0 := isConformalVector_iff.mpr
    ⟨by ext; simp [A], by simp, by simp, by simp, fun _ _ ↦ by simp⟩
  have hspan : (⊤ : Submodule ℂ ℂ) = Submodule.span ℂ {A.vacuum} :=
    le_antisymm (fun z _ ↦ Submodule.mem_span_singleton.mpr ⟨z, by simp [A]⟩) le_top
  have hwt0 : A.conformalWeightSubmodule 0 0 = Submodule.span ℂ {A.vacuum} :=
    le_antisymm (hspan ▸ le_top) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by simp)))
  have hInt : DirectSum.IsInternal (fun n : ℤ ↦ if n = 0 then (⊤ : Submodule ℂ ℂ) else ⊥) := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨iSupIndep_def.mpr fun i ↦ ?_, eq_top_iff.mpr (by
      simpa using le_iSup (fun n : ℤ ↦ if n = 0 then (⊤ : Submodule ℂ ℂ) else ⊥) 0)⟩
    rcases eq_or_ne i 0 with rfl | hi
    · have hsup : (⨆ (j : ℤ) (_ : j ≠ 0), if j = 0 then (⊤ : Submodule ℂ ℂ) else ⊥) = ⊥ := by simp
      simp [hsup]
    · simp [hi]
  have heig : ∀ (n : ℤ) {v : ℂ},
      v ∈ (if n = 0 then (⊤ : Submodule ℂ ℂ) else ⊥) → A.virasoroMode 0 0 v = (n : ℂ) • v := by
    intro n v hv; rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [show v = 0 by simpa [hn] using hv]
  refine ⟨hB, ?_, A.isSimple_quotient_maxProperVertexIdeal hInt heig (by simpa using hspan)⟩
  have htop_sub := isVertexSubalgebra_top A
  have hconf_top : htop_sub.formalVertexAxioms.IsConformalVector ⟨0, Submodule.zero_mem ⊤⟩ 0 := by
    change htop_sub.formalVertexAxioms.IsConformalVector 0 0
    exact isConformalVector_iff.mpr
      ⟨by ext ⟨z, _⟩; simp [A], by simp, by simp, by simp, fun _ _ ↦ by simp⟩
  have hmem : (0 : ℂ) - 0 ∈ A.commutant ⊤ := by simp
  exact A.commutant_eq_span_vacuum_of_conformalEmbedding rfl hconf htop_sub (Submodule.zero_mem ⊤)
    hconf_top hmem (hB.restrict_commutant (fun _ _ _ ↦ by simp [B]) hmem) hwt0

/-- **Sharpness witness for the $L_0$-grading hypothesis**: on `(ℚ[X], 0)`, the proper vertex
ideals $(X)$ and $(X - 1)$ generate $\top$, so `maxProperVertexIdeal = ⊤`. -/
theorem maxProperVertexIdeal_zero_derivation_polynomial_rat :
    (Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])).maxProperVertexIdeal = ⊤ := by
  let A := Derivation.formalVertexAxioms (0 : Derivation ℚ ℚ[X] ℚ[X])
  have hideal (c : ℚ) : A.IsVertexIdeal ((Ideal.span ({X - C c} : Set ℚ[X])).restrictScalars ℚ) ∧
      ((Ideal.span ({X - C c} : Set ℚ[X])).restrictScalars ℚ) ≠ ⊤ := by
    refine ⟨isVertexIdeal_iff.mpr fun a p hp n ↦ ?_, fun htop ↦ ?_⟩
    · rcases le_or_gt 0 n with hn | hn
      · simp [A, Derivation.ncoeff_formalVertexAxioms_field_of_nonneg _ _ hn]
      · rcases (Int.le_sub_one_iff.mpr hn).eq_or_lt with hneg1 | hlt
        · obtain rfl : n = -1 := by omega
          simp only [A, Derivation.ncoeff_neg_one_formalVertexAxioms_field_apply,
            Submodule.restrictScalars_mem] at hp ⊢
          exact ⟨Ideal.mul_mem_left _ a hp, Ideal.mul_mem_right a _ hp⟩
        · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) - 1 := ⟨(-n - 2).toNat, by omega⟩
          dsimp only [A]; rw [Derivation.ncoeff_formalVertexAxioms_field_neg,
            Derivation.ncoeff_formalVertexAxioms_field_neg]; simp [pow_succ]
    · have h1 : (1 : ℚ[X]) ∈ Ideal.span ({X - C c} : Set ℚ[X]) := by
        change (1 : ℚ[X]) ∈ (Ideal.span ({X - C c} : Set ℚ[X])).restrictScalars ℚ
        rw [htop]; trivial
      rcases Ideal.mem_span_singleton.mp h1 with ⟨q, hq⟩
      have heval := congrArg (Polynomial.eval c) hq; simp at heval
  have hX : (X : ℚ[X]) ∈ A.maxProperVertexIdeal :=
    A.le_maxProperVertexIdeal (hideal 0).1 (hideal 0).2 (by simp)
  have hX1 : (X - 1 : ℚ[X]) ∈ A.maxProperVertexIdeal :=
    A.le_maxProperVertexIdeal (hideal 1).1 (hideal 1).2 (by simp)
  exact A.isVertexIdeal_maxProperVertexIdeal.vacuum_mem_iff_eq_top.mp
    (by simpa [A] using A.maxProperVertexIdeal.sub_mem hX hX1)
end Witnesses

end TauCeti.FormalVertexAxioms
