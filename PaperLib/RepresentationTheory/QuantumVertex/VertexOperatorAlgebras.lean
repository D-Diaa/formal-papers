module
public import PaperLib.Algebra.Superalgebra.Basic
public import PaperLib.Algebra.Vertex.Affine
public import PaperLib.Algebra.Vertex.Borcherds.Basic
public import PaperLib.Algebra.Vertex.Borcherds.LieQuotient
public import PaperLib.Algebra.Vertex.Conformal
public import PaperLib.Algebra.Vertex.EllipticBoson.Basic
public import PaperLib.Algebra.Vertex.GradingRestricted
public import PaperLib.Algebra.Vertex.HolomorphicC24.Defs
public import PaperLib.Algebra.Vertex.Morphism.Quotient
public import PaperLib.NumberTheory.ChiralDeRham.SuperVertex
public import TauCeti.Algebra.Lie.Current.Vacuum.VectorField
public import TauCeti.Algebra.Vertex.Axioms
import PaperLib.Algebra.Vertex.Morphism.Basic
import PaperLib.Algebra.Vertex.Reconstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Vertex.FormalDistribution
/-!
# Grading-Restricted Vertex Operator Algebras, Vertex Superalgebras, and Canonical Constructions
Structure theory and canonical constructions of grading-restricted VOAs (`VertexOperatorAlgebra`),
formal vertex superalgebra extensions (`order_one_superCommutator`, `evenFormalVertexAxioms`,
`ofInvolution`, and non-trivial `ExteriorAlgebra` witnesses), Heisenberg and Segal--Sugawara affine
VOAs ($V^k(\mathfrak{g})$, $L_k(\mathfrak{g})$), Neveu--Schwarz free fermions
(`FreeFermion.FermionFock`, CAR, order-$1$ super-locality, $c = d / 2$), `LatticeVOASpace`, and
`ofHolomorphicC24`, proved unconditionally under standard Lean axioms.
-/
public section
noncomputable section
open Finset VertexOperator PaperLib.VertexOperatorAlgebra.HolomorphicC24
open scoped DirectSum TensorProduct VertexOperator
/-! ### Section 1: Grading-Restricted Vertex Operator Algebras and Simple Quotients -/
/-- A **grading-restricted vertex operator algebra** over a field $K$ of characteristic zero. -/
structure VertexOperatorAlgebra (K V : Type*) [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] where
  /-- The underlying formal vertex algebra structure on $V$. -/
  va : TauCeti.FormalVertexAxioms K V
  /-- The conformal (Virasoro) vector $\omega \in V$. -/
  conformalVec : V
  /-- The central charge $c \in K$. -/
  centralCharge : K
  /-- The integer conformal weight grading $n \mapsto V_{(n)}$. -/
  weight : ℤ → Submodule K V
  /-- $\omega$ is a conformal vector of central charge $c$. -/
  isConformal : va.IsConformalVector conformalVec centralCharge
  /-- $(L_0, \mathrm{weight})$ is grading-restricted. -/
  isGradingRestricted : va.IsGradingRestricted (va.virasoroMode conformalVec 0) weight
namespace VertexOperatorAlgebra
section CoreAPI
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
/-- Extensionality for `VertexOperatorAlgebra`. -/
@[ext] theorem ext {A B : VertexOperatorAlgebra K V} (hva : A.va = B.va)
    (hω : A.conformalVec = B.conformalVec) (hc : A.centralCharge = B.centralCharge)
    (hw : A.weight = B.weight) : A = B := by cases A; cases B; simp_all
/-- On a nontrivial state space, a VOA is determined by `va` and `conformalVec`. -/
theorem ext_of_nontrivial [Nontrivial V] {A B : VertexOperatorAlgebra K V}
    (hva : A.va = B.va) (hω : A.conformalVec = B.conformalVec) : A = B :=
  ext hva hω (A.isConformal.eq_of_nontrivial (hva ▸ hω ▸ B.isConformal)) <| funext fun _ ↦
    SetLike.ext fun _ ↦ by
      rw [A.isGradingRestricted.mem_weight_iff, B.isGradingRestricted.mem_weight_iff, hva, hω]
variable (A : VertexOperatorAlgebra K V)
/-- The $n$-th Virasoro mode $L_n = \omega_{(n+1)} \in \mathrm{End}_K(V)$ of `A`. -/
def L (n : ℤ) : Module.End K V := A.va.virasoroMode A.conformalVec n
/-- Definitional equation for `VertexOperatorAlgebra.L`. -/
lemma L_def (n : ℤ) : A.L n = A.va.virasoroMode A.conformalVec n := by rw [L]
/-- Evaluation of `A.L n` on $v \in V$. -/
theorem L_apply (n : ℤ) (v : V) : A.L n v = ((A.va.field A.conformalVec)[[n + 1]]) v := by
  rw [L_def]; exact A.va.virasoroMode_apply A.conformalVec n v
/-- The Virasoro mode $L_{-1}$ equals translation $T$. -/
@[simp, grind =] theorem L_neg_one : A.L (-1) = A.va.translation := by
  rw [L_def]; exact A.isConformal.virasoroMode_neg_one_eq_translation
/-- The grading operator $L_0$ annihilates the vacuum vector. -/
@[simp, grind =] theorem L_zero_vacuum : A.L 0 A.va.vacuum = 0 := by
  rw [L_def]; exact A.isGradingRestricted.L0_vacuum
/-- On $V_{(n)}$, $L_0$ acts by scalar multiplication by $(n : K)$. -/
theorem L_zero_apply_of_mem {n : ℤ} {v : V} (hv : v ∈ A.weight n) :
    A.L 0 v = (n : K) • v := by rw [L_def]; exact A.isGradingRestricted.eigenspace n hv
/-- A state lies in $V_{(n)}$ if and only if $L_0 v = n v$. -/
theorem mem_weight_iff (n : ℤ) (v : V) :
    v ∈ A.weight n ↔ A.L 0 v = (n : K) • v := by
  rw [L_def]; exact A.isGradingRestricted.mem_weight_iff n v
/-- The vacuum vector lies in weight $0$. -/
@[simp] theorem vacuum_mem_weight_zero : A.va.vacuum ∈ A.weight 0 :=
  A.isGradingRestricted.vacuum_mem
/-- The conformal vector $\omega$ lies in weight $2$. -/
@[simp] theorem conformalVec_mem_weight_two : A.conformalVec ∈ A.weight 2 := by
  rw [A.mem_weight_iff, L_apply]; simpa using A.isConformal.ncoeff_one_apply_self
/-- Translation raises conformal weight by $+1$. -/
theorem translation_mem_weight {n : ℤ} {v : V} (hv : v ∈ A.weight n) :
    A.va.translation v ∈ A.weight (n + 1) := A.isGradingRestricted.translation_mem hv
/-- Mode weight shift: $u_{(k)} v \in V_{(m + n - k - 1)}$. -/
theorem ncoeff_mem_weight {m n : ℤ} (k : ℤ) {u v : V} (hu : u ∈ A.weight m)
    (hv : v ∈ A.weight n) : ((A.va.field u)[[k]]) v ∈ A.weight (m + n - k - 1) :=
  A.isGradingRestricted.ncoeff_mem k hu hv
/-- Virasoro mode weight shift: $L_m(V_{(n)}) \subseteq V_{(n - m)}$. -/
theorem L_mem_weight {n : ℤ} (m : ℤ) {v : V} (hv : v ∈ A.weight n) : A.L m v ∈ A.weight (n - m) :=
  by rw [L_apply]; simpa [show 2 + n - (m + 1) - 1 = n - m by omega] using
    A.ncoeff_mem_weight (m + 1) A.conformalVec_mem_weight_two hv
/-- **Virasoro commutation relations** in a vertex operator algebra. -/
theorem lie_L (m n : ℤ) : ⁅A.L m, A.L n⁆ = (m - n) • A.L (m + n) +
    if m + n = 0 then (((m : K) ^ 3 - m) / 12 * A.centralCharge) • (1 : Module.End K V)
    else 0 := by simp only [L_def]; exact A.isConformal.lie_virasoroMode_field m n
/-- **Borcherds identity** in a vertex operator algebra. -/
theorem borcherds_identity (a b c : V) (m n q : ℤ) :
    ∑ᶠ i : ℕ, Ring.choose m i • (((A.va.field (((A.va.field a)[[q + i]]) b))[[m + n - i]]) c) =
      (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i •
        ((A.va.field a)[[m + q - i]]) (((A.va.field b)[[n + i]]) c)) -
      ∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i • (q.negOnePow : ℤ) •
        ((A.va.field b)[[n + q - i]]) (((A.va.field a)[[m + i]]) c) :=
  A.va.borcherds_identity a b c m n q
/-- **Mode skew-symmetry** in a vertex operator algebra. -/
theorem skew_symmetry (a b : V) (n : ℤ) :
    ((A.va.field a)[[n]]) b = ∑ᶠ j : ℕ, ((n + j + 1).negOnePow : ℤ) • (j.factorial : K)⁻¹ •
      (A.va.translation ^ j) (((A.va.field b)[[n + j]]) a) := by
  simpa only [map_inv₀, map_natCast] using A.va.ncoeff_apply_eq_finsum_translation_pow a b n
/-- A VOA is of **CFT type** when $V_{(n)} = 0$ for $n < 0$ and $\dim_K V_{(0)} = 1$. -/
def IsCFTType : Prop := IsCFTTypeVOA A.va A.conformalVec A.centralCharge A.weight
/-- Characterization of `VertexOperatorAlgebra.IsCFTType`. -/
theorem isCFTType_iff :
    A.IsCFTType ↔ (∀ n < 0, A.weight n = ⊥) ∧ Module.finrank K (A.weight 0) = 1 := by
  rw [IsCFTType, isCFTTypeVOA_iff]
  exact ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩, fun h ↦ ⟨A.isConformal, A.isGradingRestricted, h.1, h.2⟩⟩
/-- In a CFT-type VOA, $V_{(0)}$ is spanned by the vacuum vector. -/
theorem IsCFTType.weight_zero_eq_span_vacuum {A : VertexOperatorAlgebra K V}
    (hCFT : A.IsCFTType) : A.weight 0 = Submodule.span K {A.va.vacuum} :=
  have hCFT' : IsCFTTypeVOA A.va A.conformalVec A.centralCharge A.weight := hCFT
  have := hCFT'.nontrivial; have := A.isGradingRestricted.finiteDim 0
  (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr A.vacuum_mem_weight_zero))
    (by rw [finrank_span_singleton A.va.vacuum_ne_zero, hCFT'.finrank_wt_zero])).symm
/-- A **graded vertex ideal** is a vertex ideal spanned by its homogeneous pieces. -/
def IsGradedVertexIdeal (I : Submodule K V) : Prop :=
  A.va.IsVertexIdeal I ∧ I ≤ ⨆ n : ℤ, I ⊓ A.weight n
/-- Characterization of `VertexOperatorAlgebra.IsGradedVertexIdeal`. -/
theorem isGradedVertexIdeal_iff {I : Submodule K V} :
    A.IsGradedVertexIdeal I ↔ A.va.IsVertexIdeal I ∧ I ≤ ⨆ n : ℤ, I ⊓ A.weight n := by
  rw [IsGradedVertexIdeal]
/-- Every vertex ideal of a grading-restricted VOA over a characteristic-zero field is graded. -/
theorem isGradedVertexIdeal_of_isVertexIdeal {I : Submodule K V} (hI : A.va.IsVertexIdeal I) :
    A.IsGradedVertexIdeal I := by
  classical
  have hsplit : ∀ (s : Finset ℤ) (c : ℤ → V), (∀ k ∈ s, c k ∈ A.weight k) →
      ∑ k ∈ s, c k ∈ I → ∀ k ∈ s, c k ∈ I := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact fun _ _ _ _ hk ↦ absurd hk (notMem_empty _)
    | insert k s hk ih =>
      intro c hc hsum
      have hL := I.sub_mem (show A.L 0 (∑ j ∈ insert k s, c j) ∈ I by
          rw [L_apply]; exact hI.ncoeff_right_mem A.conformalVec hsum 1)
        (I.smul_mem (k : K) hsum)
      rw [sum_insert hk, map_add, smul_add, add_sub_add_comm,
        A.L_zero_apply_of_mem (hc k (mem_insert_self k s)), sub_self, zero_add, map_sum,
        smul_sum, ← sum_sub_distrib] at hL
      have hsum_eq : ∑ j ∈ s, (A.L 0 (c j) - (k : K) • c j) =
          ∑ j ∈ s, ((j : K) - (k : K)) • c j := Finset.sum_congr rfl fun j hj ↦ by
        rw [A.L_zero_apply_of_mem (hc j (mem_insert_of_mem hj)), sub_smul]
      have h1 : ∑ j ∈ s, ((j : K) - (k : K)) • c j ∈ I := hsum_eq ▸ hL
      have hrest (j : ℤ) (hj : j ∈ s) : c j ∈ I := by
        have hne : (j : K) - (k : K) ≠ 0 :=
          sub_ne_zero.mpr <| (Int.cast_injective (α := K)).ne fun e ↦ hk (e ▸ hj)
        simpa [inv_smul_smul₀ hne] using I.smul_mem ((j : K) - (k : K))⁻¹
          (ih (fun j ↦ ((j : K) - (k : K)) • c j)
            (fun j hj ↦ (A.weight j).smul_mem _ (hc j (mem_insert_of_mem hj))) h1 j hj)
      intro m hm; rcases mem_insert.mp hm with rfl | hms
      · rw [sum_insert hk] at hsum; simpa using I.sub_mem hsum (Submodule.sum_mem I hrest)
      · exact hrest m hms
  refine ⟨hI, fun v hv ↦ ?_⟩
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap A.weight)
    A.isGradingRestricted.isInternal
  have hv_eq : ∑ k ∈ (e.symm v).support, ((e.symm v) k : V) = v := by
    have h1 : DirectSum.coeLinearMap A.weight (e.symm v) = v := e.apply_symm_apply v
    rwa [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum] at h1
  exact hv_eq ▸ Submodule.sum_mem _ fun m hm ↦ Submodule.mem_iSup_of_mem m
    ⟨hsplit _ (fun k ↦ ((e.symm v) k : V)) (fun k _ ↦ (e.symm v k).2) (hv_eq.symm ▸ hv) m hm,
      (e.symm v m).2⟩
/-- The **quotient vertex operator algebra** $V / I$ by a graded vertex ideal $I$. -/
def quotient {I : Submodule K V} (hI : A.IsGradedVertexIdeal I) :
    VertexOperatorAlgebra K (V ⧸ I) where
  va := hI.1.quotient; conformalVec := Submodule.Quotient.mk A.conformalVec
  centralCharge := A.centralCharge; weight n := (A.weight n).map I.mkQ
  isConformal := by
    have hq := hI.1; rw [hq.quotient.isConformalVector_iff_field]
    have hc := (A.va.isConformalVector_iff_field A.conformalVec A.centralCharge).mp A.isConformal
    refine ⟨LinearMap.ext fun x ↦ by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective I x
        rw [hq.ncoeff_quotient_field_mk, hq.quotient_translation_mk, hc.1],
      by rw [hq.ncoeff_quotient_field_mk, hc.2.1, Submodule.Quotient.mk_smul],
      by rw [hq.ncoeff_quotient_field_mk, hc.2.2.1, Submodule.Quotient.mk_zero],
      by rw [hq.ncoeff_quotient_field_mk, hc.2.2.2.1, Submodule.Quotient.mk_smul,
        hq.quotient_vacuum],
      fun j hj ↦ by rw [hq.ncoeff_quotient_field_mk, hc.2.2.2.2 j hj, Submodule.Quotient.mk_zero]⟩
  isGradingRestricted := by
    have hq := hI.1; let L0q := hq.quotient.virasoroMode (Submodule.Quotient.mk A.conformalVec) 0
    have heig (n : ℤ) {x : V ⧸ I} (hx : x ∈ (A.weight n).map I.mkQ) : L0q x = (n : K) • x := by
      rcases hx with ⟨v, hv, rfl⟩
      rw [show L0q (I.mkQ v) = Submodule.Quotient.mk (((A.va.field A.conformalVec)[[1]]) v) by
          simp [L0q, TauCeti.FormalVertexAxioms.virasoroMode_apply, hq.ncoeff_quotient_field_mk],
        show ((A.va.field A.conformalVec)[[1]]) v = (n : K) • v by
          simpa [A.L_apply 0 v] using A.L_zero_apply_of_mem hv]; rfl
    refine ⟨(DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨(L0q.eigenspaces_iSupIndep.comp (Int.cast_injective (α := K))).mono fun n _ hx ↦
          Module.End.mem_eigenspace_iff.mpr (heig n hx), by
          rw [← Submodule.map_iSup, A.isGradingRestricted.isInternal.submodule_iSup_eq_top,
            Submodule.map_top, LinearMap.range_eq_top.mpr I.mkQ_surjective]⟩,
      heig, let ⟨N, hN⟩ := A.isGradingRestricted.lowerTrunc
        ⟨N, fun n hn ↦ by rw [hN n hn, Submodule.map_bot]⟩,
      fun n ↦ Module.Finite.iff_fg.mpr
        ((Module.Finite.iff_fg.mp (A.isGradingRestricted.finiteDim n)).map I.mkQ),
      ⟨A.va.vacuum, A.vacuum_mem_weight_zero, hq.quotient_vacuum.symm⟩,
      fun {_ _} k {_ _} ⟨u, hu, hu'⟩ ⟨v, hv, hv'⟩ ↦ hu' ▸ hv' ▸ ⟨((A.va.field u)[[k]]) v,
        A.ncoeff_mem_weight k hu hv, (hq.ncoeff_quotient_field_mk u v k).symm⟩⟩
/-- Weight subspaces of `A.quotient hI`. -/
@[simp, grind =] theorem quotient_weight {I : Submodule K V} (hI : A.IsGradedVertexIdeal I)
    (n : ℤ) : (A.quotient hI).weight n = (A.weight n).map I.mkQ := by rw [quotient]
/-- Central charge of `A.quotient hI`. -/
@[simp, grind =] theorem quotient_centralCharge {I : Submodule K V}
    (hI : A.IsGradedVertexIdeal I) :
    (A.quotient hI).centralCharge = A.centralCharge := by rw [quotient]
/-- In a CFT-type VOA, every proper vertex ideal intersects $V_{(0)}$ trivially. -/
theorem IsCFTType.inf_weight_zero_eq_bot {A : VertexOperatorAlgebra K V} (hCFT : A.IsCFTType)
    {I : Submodule K V} (hI : A.va.IsVertexIdeal I) (hne : I ≠ ⊤) : I ⊓ A.weight 0 = ⊥ :=
  eq_bot_iff.mpr fun _ ⟨hxI, hx0⟩ ↦ by
    rcases Submodule.mem_span_singleton.mp (hCFT.weight_zero_eq_span_vacuum ▸ hx0) with ⟨r, rfl⟩
    exact (eq_or_ne r 0).elim (fun h ↦ by simp [h]) fun hr ↦ absurd
      (hI.vacuum_mem_iff_eq_top.mp (by simpa [inv_smul_smul₀ hr] using I.smul_mem r⁻¹ hxI)) hne
/-- The sum of all proper graded vertex ideals of `A`. -/
def maximalProperGradedIdeal : Submodule K V :=
  sSup {I : Submodule K V | A.IsGradedVertexIdeal I ∧ I ≠ ⊤}
/-- Definitional equation for `VertexOperatorAlgebra.maximalProperGradedIdeal`. -/
lemma maximalProperGradedIdeal_def :
    A.maximalProperGradedIdeal = sSup {I : Submodule K V | A.IsGradedVertexIdeal I ∧ I ≠ ⊤} := by
  rw [maximalProperGradedIdeal]
/-- For a CFT-type VOA, `A.maximalProperGradedIdeal` is a proper graded vertex ideal. -/
theorem isGradedVertexIdeal_maximalProperGradedIdeal (hCFT : A.IsCFTType) :
    A.IsGradedVertexIdeal A.maximalProperGradedIdeal ∧ A.maximalProperGradedIdeal ≠ ⊤ := by
  have hvid : A.va.IsVertexIdeal A.maximalProperGradedIdeal :=
    TauCeti.FormalVertexAxioms.isVertexIdeal_iff.mpr fun a x hx n ↦
      ⟨(sSup_le fun I hI _ hy ↦ le_sSup hI (hI.1.1.ncoeff_right_mem a hy n) :
          A.maximalProperGradedIdeal ≤ A.maximalProperGradedIdeal.comap ((A.va.field a)[[n]])) hx,
       (sSup_le fun I hI _ hy ↦ le_sSup hI (hI.1.1.ncoeff_left_mem hy a n) :
          A.maximalProperGradedIdeal ≤ A.maximalProperGradedIdeal.comap
            ((LinearMap.applyₗ (R := K) a).comp
              ((LinearMap.proj n).comp ((ncoeff (R := K) (V := V)).comp A.va.field)))) hx⟩
  refine ⟨A.isGradedVertexIdeal_of_isVertexIdeal hvid, fun htop ↦ ?_⟩
  have hle : A.maximalProperGradedIdeal ≤ ⨆ n : {n : ℤ // n ≠ 0}, A.weight n.1 :=
    sSup_le fun I ⟨⟨hId, hgr⟩, hne⟩ ↦ hgr.trans (iSup_le fun n ↦ if hn : n = 0 then by
      subst hn; rw [hCFT.inf_weight_zero_eq_bot hId hne]; exact bot_le
    else inf_le_right.trans (le_iSup (fun m : {m : ℤ // m ≠ 0} ↦ A.weight m.1) ⟨n, hn⟩))
  have hdisj : Disjoint (A.weight 0) (⨆ n : {n : ℤ // n ≠ 0}, A.weight n.1) := by
    simpa only [iSup_subtype] using A.isGradingRestricted.isInternal.submodule_iSupIndep 0
  have := (hCFT : IsCFTTypeVOA A.va A.conformalVec A.centralCharge A.weight).nontrivial
  exact A.va.vacuum_ne_zero (Submodule.disjoint_def.mp hdisj A.va.vacuum A.vacuum_mem_weight_zero
    (hle (htop.symm ▸ Submodule.mem_top)))
/-- Every proper vertex ideal of `A` is contained in `A.maximalProperGradedIdeal`. -/
theorem le_maximalProperGradedIdeal {I : Submodule K V} (hI : A.va.IsVertexIdeal I)
    (hne : I ≠ ⊤) : I ≤ A.maximalProperGradedIdeal :=
  le_sSup ⟨A.isGradedVertexIdeal_of_isVertexIdeal hI, hne⟩
/-- The canonical **simple CFT-type quotient** $L(V) = V / J(V)$ of a CFT-type VOA. -/
def simpleQuotient (hCFT : A.IsCFTType) :
    VertexOperatorAlgebra K (V ⧸ A.maximalProperGradedIdeal) :=
  A.quotient (A.isGradedVertexIdeal_maximalProperGradedIdeal hCFT).1
/-- The quotient $L(V) = V / J(V)$ of a CFT-type VOA is of CFT type. -/
theorem isCFTType_simpleQuotient (hCFT : A.IsCFTType) : (A.simpleQuotient hCFT).IsCFTType := by
  have hmax := A.isGradedVertexIdeal_maximalProperGradedIdeal hCFT
  have hCFT' : IsCFTTypeVOA A.va A.conformalVec A.centralCharge A.weight := hCFT
  rw [isCFTType_iff]; refine ⟨fun n hn ↦ by simp [simpleQuotient, hCFT'.wt_neg_eq_bot hn], ?_⟩
  rw [show (A.simpleQuotient hCFT).weight 0 = Submodule.span K
      {(Submodule.Quotient.mk A.va.vacuum : V ⧸ A.maximalProperGradedIdeal)} by
    rw [simpleQuotient, quotient_weight, hCFT.weight_zero_eq_span_vacuum, Submodule.map_span,
      Set.image_singleton]; rfl, finrank_span_singleton fun h0 ↦ hmax.2
        (hmax.1.1.vacuum_mem_iff_eq_top.mp ((Submodule.Quotient.mk_eq_zero _).mp h0))]
/-- The canonical quotient $L(V) = V / J(V)$ of any CFT-type VOA is simple. -/
theorem isSimple_simpleQuotient (hCFT : A.IsCFTType) : (A.simpleQuotient hCFT).va.IsSimple := by
  have hmax := A.isGradedVertexIdeal_maximalProperGradedIdeal hCFT
  have hqCFT : IsCFTTypeVOA (A.simpleQuotient hCFT).va _ _ _ := A.isCFTType_simpleQuotient hCFT
  rw [TauCeti.FormalVertexAxioms.isSimple_iff]; refine ⟨hqCFT.nontrivial, fun I' hI' ↦ ?_⟩
  let J := A.maximalProperGradedIdeal; let I : Submodule K V := I'.comap J.mkQ
  have hsurj : LinearMap.range J.mkQ = ⊤ := LinearMap.range_eq_top.mpr J.mkQ_surjective
  have hmc : I.map J.mkQ = I' := Submodule.map_comap_eq_self (hsurj.symm ▸ le_top)
  by_cases htop : I = ⊤
  · exact Or.inr (by rw [← hmc, htop, Submodule.map_top, hsurj])
  · left
    have hI_id : A.va.IsVertexIdeal I := by
      simpa only [I, hmax.1.1.mkHom_def] using
        TauCeti.FormalVertexHom.isVertexIdeal_comap hmax.1.1.mkHom hI'
    rw [← hmc, le_antisymm (A.le_maximalProperGradedIdeal hI_id htop) fun x hx ↦ by
      change J.mkQ x ∈ I'; rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero J).mpr hx]
      exact I'.zero_mem]
    exact eq_bot_iff.mpr fun _ ⟨_, hx, hy⟩ ↦ by
      rw [← hy, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero J).mpr hx]; rfl
end CoreAPI
end VertexOperatorAlgebra
/-! ### Section 2: Vertex Superalgebra Extensions, Involution Construction, and Witnesses -/
namespace VertexOperator
section SuperLocalityExt
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
/-- **Order-$1$ super-commutator identity**: if `A` and `B` are `(p, q)`-super-local of order `1`,
then `Superalgebra.supercommutator p q (A[[m]]) (B[[n]])` equals
`Superalgebra.supercommutator p q (A[[0]]) (B[[m + n]])`. -/
theorem IsSuperLocalOfOrder.order_one_superCommutator {p q : ZMod 2}
    {A B : VertexOperator R V} (h : A.IsSuperLocalOfOrder p q B 1) (m n : ℤ) :
    Superalgebra.supercommutator p q (A[[m]]) (B[[n]]) =
      Superalgebra.supercommutator p q (A[[0]]) (B[[m + n]]) := by
  have hmn := congrFun (congrFun h.superCommutatorDistribution_eq_sum_deltaTerm m) n
  simpa [TauCeti.FormalDistribution.residue_apply] using hmn
/-- **Order-$1$ odd-odd anticommutator**: $\{A_{(m)}, B_{(n)}\} = \{A_{(0)}, B_{(m+n)}\}$. -/
theorem IsSuperLocalOfOrder.order_one_anticommutator {A B : VertexOperator R V}
    (h : A.IsSuperLocalOfOrder 1 1 B 1) (m n : ℤ) :
    A[[m]] * B[[n]] + B[[n]] * A[[m]] = A[[0]] * B[[m + n]] + B[[m + n]] * A[[0]] := by
  simpa only [Superalgebra.supercommutator_one_one] using h.order_one_superCommutator m n
end SuperLocalityExt
end VertexOperator
namespace Superalgebra
namespace VertexSuperalgebra
section EvenSubalgebra
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {ℳ : ZMod 2 → Submodule R V} [DirectSum.Decomposition ℳ]
variable (A : VertexSuperalgebra R V ℳ)
private def evenMode (a : ℳ 0) (n : ℤ) : Module.End R (ℳ 0) where
  toFun b := ⟨((A.field a.1)[[n]]) b.1, by simpa using A.ncoeff_field_mem 0 0 n a.2 b.2⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
private def evenFieldAux (a : ℳ 0) : VertexOperator R (ℳ 0) :=
  PaperLib.Algebra.Vertex.VertexOperator.ofNcoeff (A.evenMode a) fun b ↦
    let ⟨N, hN⟩ := (A.field a.1).exists_forall_ncoeff_apply_eq_zero b.1
    ⟨N, fun n hn ↦ Subtype.ext (hN n hn)⟩
private lemma ncoeff_evenFieldAux (a : ℳ 0) (n : ℤ) :
    (A.evenFieldAux a)[[n]] = A.evenMode a n :=
  PaperLib.Algebra.Vertex.VertexOperator.ncoeff_ofNcoeff _ _ n
/-- The **even subalgebra** `ℳ 0` of any formal vertex superalgebra `A` carries a canonical
`TauCeti.FormalVertexAxioms R (ℳ 0)` structure whose modes agree with `A.field`. -/
def evenFormalVertexAxioms : TauCeti.FormalVertexAxioms R (ℳ 0) where
  field :=
    { toFun := A.evenFieldAux
      map_add' := fun _ _ ↦ VertexOperator.ext_ncoeff fun _ ↦ LinearMap.ext fun _ ↦
        Subtype.ext <| by simp [ncoeff_evenFieldAux, evenMode]
      map_smul' := fun _ _ ↦ VertexOperator.ext_ncoeff fun _ ↦ LinearMap.ext fun _ ↦
        Subtype.ext <| by simp [ncoeff_evenFieldAux, evenMode] }
  vacuum := ⟨A.vacuum, A.vacuum_mem⟩
  translation :=
    { toFun := fun a ↦ ⟨A.translation a.1, A.translation_mem 0 a.2⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  translation_vacuum := Subtype.ext A.translation_vacuum
  ncoeff_field_vacuum n := LinearMap.ext fun b ↦ Subtype.ext <| by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ncoeff_evenFieldAux, evenMode]
    change ((A.field A.vacuum)[[n]]) b.1 = _
    rw [A.ncoeff_field_vacuum n]; split_ifs <;> simp
  ncoeff_field_apply_vacuum_of_nonneg a n hn := Subtype.ext <| by
    simpa [ncoeff_evenFieldAux, evenMode] using A.ncoeff_field_apply_vacuum_of_nonneg a.1 n hn
  ncoeff_neg_one_field_apply_vacuum a := Subtype.ext <| by simp [ncoeff_evenFieldAux, evenMode]
  field_translation a := VertexOperator.ext_ncoeff fun n ↦ LinearMap.ext fun b ↦ Subtype.ext <| by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ncoeff_evenFieldAux, evenMode,
      VertexOperator.ncoeff_derivative]
    change ((A.field (A.translation a.1))[[n]]) b.1 = _
    rw [A.field_translation, VertexOperator.ncoeff_derivative]; simp
  lie_translation_ncoeff a n := LinearMap.ext fun b ↦ Subtype.ext <| by
    have h := LinearMap.congr_fun (A.lie_translation_ncoeff a.1 n) b.1
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      VertexOperator.ncoeff_derivative] at h
    simpa [Ring.lie_def, ncoeff_evenFieldAux, evenMode, VertexOperator.ncoeff_derivative] using h
  exists_isLocalOfOrder a b := by
    obtain ⟨N, hN⟩ := A.exists_isSuperLocalOfOrder 0 0 a.2 b.2
    exact ⟨N, PaperLib.Algebra.Vertex.VertexOperator.IsLocalOfOrder.of_injective
      (ℳ 0).injective_subtype (fun _ _ ↦ by simp [ncoeff_evenFieldAux, evenMode])
      (fun _ _ ↦ by simp [ncoeff_evenFieldAux, evenMode])
      (VertexOperator.isSuperLocalOfOrder_zero_left_iff.mp hN)⟩
/-- Coercion of modes on `A.evenFormalVertexAxioms` agrees with `A.field`. -/
@[simp, grind =] theorem coe_ncoeff_evenFormalVertexAxioms (a b : ℳ 0) (n : ℤ) :
    (((A.evenFormalVertexAxioms.field a)[[n]]) b : V) = ((A.field a.1)[[n]]) b.1 := by
  simp [evenFormalVertexAxioms, ncoeff_evenFieldAux, evenMode]
/-- The vacuum vector of `A.evenFormalVertexAxioms` coerces to `A.vacuum`. -/
@[simp, grind =] theorem coe_evenFormalVertexAxioms_vacuum :
    (A.evenFormalVertexAxioms.vacuum : V) = A.vacuum := by rw [evenFormalVertexAxioms]
/-- The translation of `A.evenFormalVertexAxioms` coerces to `A.translation`. -/
@[simp, grind =] theorem coe_evenFormalVertexAxioms_translation (a : ℳ 0) :
    (A.evenFormalVertexAxioms.translation a : V) = A.translation a.1 := by
  rw [evenFormalVertexAxioms]; rfl
end EvenSubalgebra
section InvolutionConstruction
variable {R V : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup V] [Module R V]
  (field : V →ₗ[R] VertexOperator R V) (vacuum : V) (translation : Module.End R V)
  (P : V ≃ₗ[R] V) (hP_sq : P.trans P = LinearEquiv.refl R V) (hP_vac : P vacuum = vacuum)
  (hP_trans : P.toLinearMap ∘ₗ translation = translation ∘ₗ P.toLinearMap)
  (hP_ncoeff : ∀ (a b : V) (n : ℤ), P (((field a)[[n]]) b) = ((field (P a))[[n]]) (P b))
  (hvac_trans : translation vacuum = 0)
  (hvac_field : ∀ n : ℤ, (field vacuum)[[n]] = if n = -1 then 1 else 0)
  (hcreate_nonneg : ∀ (a : V) (n : ℤ), 0 ≤ n → ((field a)[[n]]) vacuum = 0)
  (hcreate_neg_one : ∀ a : V, ((field a)[[-1]]) vacuum = a)
  (hfield_trans : ∀ a : V, field (translation a) = VertexOperator.derivative (field a))
  (hlie_trans : ∀ (a : V) (n : ℤ),
    ⁅translation, (field a)[[n]]⁆ = (VertexOperator.derivative (field a))[[n]])
  (hlocal : ∀ (p q : ZMod 2) {a b : V},
    a ∈ involutionGrading P.toLinearMap p → b ∈ involutionGrading P.toLinearMap q →
      ∃ N : ℕ, (field a).IsSuperLocalOfOrder p q (field b) N)
include hP_sq hP_vac hP_trans hP_ncoeff hvac_trans hvac_field hcreate_nonneg hcreate_neg_one
  hfield_trans hlie_trans hlocal in
/-- Construct a formal vertex superalgebra on `Superalgebra.involutionGrading P.toLinearMap` from
an involutive linear automorphism `P` when `2` is invertible in `R`. -/
def ofInvolution :
    let _ := decompositionInvolutionGrading (s := P.toLinearMap)
      (LinearMap.ext fun v ↦ DFunLike.congr_fun hP_sq v)
    VertexSuperalgebra R V (involutionGrading P.toLinearMap) :=
  let _ := decompositionInvolutionGrading (s := P.toLinearMap)
    (LinearMap.ext fun v ↦ DFunLike.congr_fun hP_sq v)
  have h0 {x : V} (hx : x ∈ involutionGrading P.toLinearMap 0) : P x = x :=
    mem_involutionGrading_zero_iff.mp hx
  have h1 {x : V} (hx : x ∈ involutionGrading P.toLinearMap 1) : P x = -x :=
    mem_involutionGrading_one_iff.mp hx
  { field := field, vacuum := vacuum, translation := translation
    vacuum_mem := mem_involutionGrading_zero_iff.mpr hP_vac
    translation_mem := fun p {a} ha ↦ by
      have ht : P (translation a) = translation (P a) := LinearMap.congr_fun hP_trans a
      rcases eq_zero_or_eq_one p with rfl | rfl
      · rw [mem_involutionGrading_zero_iff]; change P (translation a) = _; rw [ht, h0 ha]
      · rw [mem_involutionGrading_one_iff]; change P (translation a) = _; rw [ht, h1 ha, map_neg]
    ncoeff_field_mem := fun p q {a b} n ha hb ↦ by
      rcases eq_zero_or_eq_one p with rfl | rfl <;> rcases eq_zero_or_eq_one q with rfl | rfl
      · rw [zero_add, mem_involutionGrading_zero_iff]; change P (((field a)[[n]]) b) = _
        rw [hP_ncoeff, h0 ha, h0 hb]
      · rw [zero_add, mem_involutionGrading_one_iff]; change P (((field a)[[n]]) b) = _
        rw [hP_ncoeff, h0 ha, h1 hb, map_neg]
      · rw [add_zero, mem_involutionGrading_one_iff]; change P (((field a)[[n]]) b) = _
        rw [hP_ncoeff, h1 ha, h0 hb]; simp
      · rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_involutionGrading_zero_iff]
        change P (((field a)[[n]]) b) = _; rw [hP_ncoeff, h1 ha, h1 hb]; simp
    translation_vacuum := hvac_trans, ncoeff_field_vacuum := hvac_field
    ncoeff_field_apply_vacuum_of_nonneg := hcreate_nonneg
    ncoeff_neg_one_field_apply_vacuum := hcreate_neg_one, field_translation := hfield_trans
    lie_translation_ncoeff := hlie_trans, exists_isSuperLocalOfOrder := hlocal }
/-- The state-field map of `ofInvolution` coincides with `field`. -/
@[simp, grind =] theorem ofInvolution_field :
    @VertexSuperalgebra.field R V _ _ _ (involutionGrading P.toLinearMap)
      (decompositionInvolutionGrading (s := P.toLinearMap)
        (LinearMap.ext fun v ↦ DFunLike.congr_fun hP_sq v))
      (ofInvolution field vacuum translation P hP_sq hP_vac hP_trans hP_ncoeff hvac_trans
        hvac_field hcreate_nonneg hcreate_neg_one hfield_trans hlie_trans hlocal) = field := by
  rw [ofInvolution]
/-- The vacuum vector of `ofInvolution` coincides with `vacuum`. -/
@[simp, grind =] theorem ofInvolution_vacuum :
    @VertexSuperalgebra.vacuum R V _ _ _ (involutionGrading P.toLinearMap)
      (decompositionInvolutionGrading (s := P.toLinearMap)
        (LinearMap.ext fun v ↦ DFunLike.congr_fun hP_sq v))
      (ofInvolution field vacuum translation P hP_sq hP_vac hP_trans hP_ncoeff hvac_trans
        hvac_field hcreate_nonneg hcreate_neg_one hfield_trans hlie_trans hlocal) = vacuum := by
  rw [ofInvolution]
end InvolutionConstruction
section NonTrivialWitnesses
/-- Even subalgebra of `Superalgebra.exteriorVertexSuperalgebra ℚ ℚ` as a formal vertex algebra. -/
def exteriorEvenVertexAlgebra :
    TauCeti.FormalVertexAxioms ℚ ↥(CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ ℚ) 0) :=
  (exteriorVertexSuperalgebra ℚ ℚ).evenFormalVertexAxioms
/-- Non-vacuity of `exteriorEvenVertexAlgebra`: `ℳ 1 ≠ ⊥` and `vacuum = 1`. -/
theorem exteriorEvenVertexAlgebra_nontrivial_and_vacuum :
    CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ ℚ) 1 ≠ ⊥ ∧
      exteriorEvenVertexAlgebra.vacuum = 1 :=
  ⟨odd_exteriorAlgebra_self_ne_bot ℚ, Subtype.ext <| by
    rw [exteriorEvenVertexAlgebra, coe_evenFormalVertexAxioms_vacuum,
      exteriorVertexSuperalgebra_vacuum]; rfl⟩
/-- The parity involution `ExteriorAlgebra ℚ ℚ ≃ₗ[ℚ] ExteriorAlgebra ℚ ℚ`. -/
def exteriorParityEquiv : ExteriorAlgebra ℚ ℚ ≃ₗ[ℚ] ExteriorAlgebra ℚ ℚ :=
  parityInvolutionLinearEquiv (CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ ℚ))
/-- `exteriorParityEquiv` is an involutive linear automorphism (`P ∘ P = id`). -/
theorem exteriorParityEquiv_comp_self :
    exteriorParityEquiv.toLinearMap.comp exteriorParityEquiv.toLinearMap = LinearMap.id := by
  rw [exteriorParityEquiv]
  exact parityInvolution_comp_self (CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ ℚ))
/-- Concrete non-trivial `ofInvolution` vertex superalgebra on `ExteriorAlgebra ℚ ℚ`. -/
def exteriorInvolutionVertexSuperalgebra :
    let _ := decompositionInvolutionGrading exteriorParityEquiv_comp_self
    VertexSuperalgebra ℚ (ExteriorAlgebra ℚ ℚ)
      (involutionGrading exteriorParityEquiv.toLinearMap) :=
  ofInvolution (exteriorVertexSuperalgebra ℚ ℚ).field (exteriorVertexSuperalgebra ℚ ℚ).vacuum
    (exteriorVertexSuperalgebra ℚ ℚ).translation exteriorParityEquiv
    (by rw [exteriorParityEquiv]; exact LinearEquiv.ext (parityInvolution_involutive _))
    (by rw [exteriorParityEquiv, exteriorVertexSuperalgebra_vacuum]; exact parityInvolution_one _)
    (by rw [exteriorVertexSuperalgebra_translation]; exact LinearMap.ext fun _ ↦ by simp)
    (fun a b n ↦ by
      simp only [exteriorVertexSuperalgebra_field_apply, VertexOperator.ncoeff_constField]
      split_ifs
      · rw [exteriorParityEquiv]; exact parityInvolution_mul _ a b
      · exact map_zero _)
    (exteriorVertexSuperalgebra ℚ ℚ).translation_vacuum
    (exteriorVertexSuperalgebra ℚ ℚ).ncoeff_field_vacuum
    (exteriorVertexSuperalgebra ℚ ℚ).ncoeff_field_apply_vacuum_of_nonneg
    (exteriorVertexSuperalgebra ℚ ℚ).ncoeff_neg_one_field_apply_vacuum
    (exteriorVertexSuperalgebra ℚ ℚ).field_translation
    (exteriorVertexSuperalgebra ℚ ℚ).lie_translation_ncoeff
    fun p q {a b} ha hb ↦ by
      let 𝒜 := CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ ℚ)
      have hmem (r : ZMod 2) {x : ExteriorAlgebra ℚ ℚ}
          (hx : x ∈ involutionGrading exteriorParityEquiv.toLinearMap r) : x ∈ 𝒜 r := by
        rw [exteriorParityEquiv] at hx
        rcases eq_zero_or_eq_one r with rfl | rfl
        · exact (mem_zero_iff_parityInvolution_eq_self 𝒜).mpr (mem_involutionGrading_zero_iff.mp hx)
        · exact (mem_one_iff_parityInvolution_eq_neg 𝒜).mpr (mem_involutionGrading_one_iff.mp hx)
      exact (exteriorVertexSuperalgebra ℚ ℚ).exists_isSuperLocalOfOrder p q (hmem p ha) (hmem q hb)
/-- Even subalgebra of `exteriorInvolutionVertexSuperalgebra` as a formal vertex algebra. -/
def exteriorInvolutionEvenVertexAlgebra :
    TauCeti.FormalVertexAxioms ℚ ↥(involutionGrading exteriorParityEquiv.toLinearMap 0) :=
  let _ := decompositionInvolutionGrading exteriorParityEquiv_comp_self
  VertexSuperalgebra.evenFormalVertexAxioms exteriorInvolutionVertexSuperalgebra
/-- Non-vacuity of `exteriorInvolutionVertexSuperalgebra`: `ℳ 1 ≠ ⊥` and `vacuum = 1`. -/
theorem exteriorInvolutionVertexSuperalgebra_odd_ne_bot_and_vacuum :
    involutionGrading exteriorParityEquiv.toLinearMap 1 ≠ ⊥ ∧
      (exteriorInvolutionEvenVertexAlgebra.vacuum : ExteriorAlgebra ℚ ℚ) = 1 := by
  refine ⟨fun hbot ↦ ?_, ?_⟩
  · have hmem : dualGrassmannGen ℚ ∈ involutionGrading exteriorParityEquiv.toLinearMap 1 := by
      rw [mem_involutionGrading_one_iff, exteriorParityEquiv]
      exact parityInvolution_of_mem_one _ (dualGrassmannGen_mem_one ℚ)
    rw [hbot, Submodule.mem_bot] at hmem; exact dualGrassmannGen_ne_zero ℚ hmem
  · let _ := decompositionInvolutionGrading exteriorParityEquiv_comp_self
    rw [exteriorInvolutionEvenVertexAlgebra, coe_evenFormalVertexAxioms_vacuum,
      exteriorInvolutionVertexSuperalgebra, ofInvolution_vacuum, exteriorVertexSuperalgebra_vacuum]
end NonTrivialWitnesses
end VertexSuperalgebra
end Superalgebra
/-! ### Section 3: Heisenberg VOA, Universal Affine VOA $V^k(\mathfrak{g})$, and Sugawara -/
namespace VertexOperatorAlgebra
section VacuumGrading
open TauCeti.CurrentAlgebra
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
variable (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)
/-- Canonical integer conformal weight grading on `VacuumModule Φ hΦ hΦs a`. -/
def vacuumWeight (n : ℤ) : Submodule K (VacuumModule Φ hΦ hΦs a) :=
  if 0 ≤ n then (vacuumDegreeOperator Φ hΦ hΦs a).eigenspace (n : K) else ⊥
/-- Negative weight spaces of `vacuumWeight` vanish. -/
@[simp, grind =] theorem vacuumWeight_of_neg {n : ℤ} (hn : n < 0) :
    vacuumWeight Φ hΦ hΦs a n = ⊥ := by simp [vacuumWeight, not_le.mpr hn]
/-- Nonnegative weight spaces of `vacuumWeight` are the eigenspaces of `vacuumDegreeOperator`. -/
theorem vacuumWeight_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    vacuumWeight Φ hΦ hΦs a n = (vacuumDegreeOperator Φ hΦ hΦs a).eigenspace (n : K) := by
  simp [vacuumWeight, hn]
local notation "VM(" a ")" => VacuumModule Φ hΦ hΦs a
local notation "D₀(" a ")" => vacuumDegreeOperator Φ hΦ hΦs a
local notation "JF(" a ")" => vacuumCurrentField Φ hΦ hΦs a
local notation "VW(" a ")" => vacuumWeight Φ hΦ hΦs a
local notation "AV(" a ")" => affineVertexAlgebra Φ hΦ hΦs a
private def vacuumSpanNat [FiniteDimensional K L] : ℕ → Submodule K VM(a)
  | 0 => Submodule.span K {vacuum Φ hΦ hΦs a}
  | d + 1 => ⨆ (k : Fin (d + 1)) (i : Fin (Module.finrank K L)), (vacuumSpanNat k.1).map
      ((JF(a) (Module.finBasis K L i))[[(k.1 : ℤ) - ((d + 1 : ℕ) : ℤ)]])
termination_by d => d
local notation "VS(" a ")" => vacuumSpanNat Φ hΦ hΦs a
private lemma vacuumSpanNat_prop [FiniteDimensional K L] (d : ℕ) :
    VS(a) d ≤ D₀(a).eigenspace (d : K) ∧ (VS(a) d).FG := by
  induction d using Nat.strong_induction_on with
  | ind d ih => cases d with
    | zero => exact ⟨by rw [vacuumSpanNat, Submodule.span_le, Set.singleton_subset_iff]; simp,
        by rw [vacuumSpanNat]; exact Submodule.fg_span_singleton _⟩
    | succ d =>
      rw [vacuumSpanNat]
      refine ⟨iSup_le fun k ↦ iSup_le fun i ↦ Submodule.map_le_iff_le_comap.mpr fun v hv ↦ ?_,
        Submodule.fg_iSup _ fun k ↦ Submodule.fg_iSup _ fun _ ↦ (ih k.1 k.2).2.map _⟩
      have h := ncoeff_currentField_apply_mem_eigenspace_vacuumDegreeOperator (Φ := Φ) (hΦ := hΦ)
        (hΦs := hΦs) (a := a) (Module.finBasis K L i) ((k.1 : ℤ) - ((d + 1 : ℕ) : ℤ))
        ((ih k.1 k.2).1 hv)
      rw [← vacuumCurrentField_def] at h
      rwa [show (k.1 : K) - (((k.1 : ℤ) - ((d + 1 : ℕ) : ℤ) : ℤ) : K) = ((d + 1 : ℕ) : K) by
        push_cast; ring] at h
private lemma iSup_vacuumSpanNat_eq_top [FiniteDimensional K L] : ⨆ d : ℕ, VS(a) d = ⊤ := by
  let S : Submodule K VM(a) := ⨆ d : ℕ, VS(a) d
  rw [eq_top_iff, ← negModeSpan_vacuumCurrentField Φ hΦ hΦs a]
  refine VertexOperator.negModeSpan_le
    (Submodule.mem_iSup_of_mem 0 (by rw [vacuumSpanNat]; exact Submodule.subset_span rfl))
    fun x m v hv ↦ (iSup_le (a := S.comap ((JF(a) x)[[-(m : ℤ) - 1]])) fun d u hu ↦ ?_) hv
  change ((JF(a) x)[[-(m : ℤ) - 1]]) u ∈ S
  rw [((Module.finBasis K L).sum_repr x).symm, map_sum, map_sum, Finset.sum_apply,
    LinearMap.sum_apply]
  refine Submodule.sum_mem S fun i _ ↦ by
    rw [map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply]
    refine S.smul_mem _ (Submodule.mem_iSup_of_mem (d + m + 1) ?_); rw [vacuumSpanNat]
    refine Submodule.mem_iSup_of_mem ⟨d, by omega⟩ (Submodule.mem_iSup_of_mem i ⟨u, hu, ?_⟩)
    rw [show (d : ℤ) - ((d + m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 by push_cast; ring]
private lemma vacuumSpanNat_eq_eigenspace [CharZero K] [FiniteDimensional K L] (d : ℕ) :
    VS(a) d = D₀(a).eigenspace (d : K) := by
  refine le_antisymm (vacuumSpanNat_prop Φ hΦ hΦs a d).1 fun v hv ↦ ?_
  have htop : VS(a) d ⊔ ⨆ (n : ℕ) (_ : n ≠ d), VS(a) n = ⊤ := by
    rw [← iSup_vacuumSpanNat_eq_top Φ hΦ hΦs a]
    exact le_antisymm (sup_le (le_iSup _ d) (iSup₂_le fun n _ ↦ le_iSup _ n)) (iSup_le fun n ↦
      if h : n = d then h ▸ le_sup_left else le_sup_of_le_right (le_iSup₂_of_le n h le_rfl))
  rcases Submodule.mem_sup.mp (htop.symm ▸ Submodule.mem_top : v ∈ _) with ⟨w, hw, r, hr, rfl⟩
  have hdisj := ((D₀(a).eigenspaces_iSupIndep.comp (Nat.cast_injective (R := K))) d).mono_right
    (iSup₂_le fun n hn ↦ (vacuumSpanNat_prop Φ hΦ hΦs a n).1.trans (le_iSup₂_of_le n hn le_rfl))
  have hr' : r ∈ D₀(a).eigenspace (d : K) := by
    simpa [add_sub_cancel_left] using
      (D₀(a).eigenspace (d : K)).sub_mem hv ((vacuumSpanNat_prop Φ hΦ hΦs a d).1 hw)
  simpa [Submodule.disjoint_def.mp hdisj r hr' hr] using hw
/-- Any conformal vector $\omega$ in `affineVertexAlgebra Φ hΦ hΦs a` with
$L_0 = \mathrm{vacuumDegreeOperator}$ makes `VacuumModule` a CFT-type `VertexOperatorAlgebra`. -/
def affineVOAOfConformal [CharZero K] [FiniteDimensional K L] (ω : VacuumModule Φ hΦ hΦs a)
    (c : K) (hω : (affineVertexAlgebra Φ hΦ hΦs a).IsConformalVector ω c)
    (hL0 : (affineVertexAlgebra Φ hΦ hΦs a).virasoroMode ω 0 = vacuumDegreeOperator Φ hΦ hΦs a) :
    VertexOperatorAlgebra K (VacuumModule Φ hΦ hΦs a) where
  va := AV(a); conformalVec := ω; centralCharge := c; weight := VW(a); isConformal := hω
  isGradingRestricted := by
    rw [hL0]
    have htop0 : (⨆ d : ℕ, D₀(a).eigenspace (d : K)) = ⊤ := by
      simpa only [← vacuumSpanNat_eq_eigenspace Φ hΦ hΦs a] using
        iSup_vacuumSpanNat_eq_top Φ hΦ hΦs a
    have heig (n : ℤ) {v : VM(a)} (hv : v ∈ VW(a) n) : D₀(a) v = (n : K) • v := by
      by_cases hn : 0 ≤ n
      · exact Module.End.mem_eigenspace_iff.mp (vacuumWeight_of_nonneg Φ hΦ hΦs a hn ▸ hv)
      · simp [(Submodule.mem_bot K).mp (vacuumWeight_of_neg Φ hΦ hΦs a (not_le.mp hn) ▸ hv)]
    refine ⟨(DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨(D₀(a).eigenspaces_iSupIndep.comp (Int.cast_injective (α := K))).mono fun n _ hx ↦
          Module.End.mem_eigenspace_iff.mpr (heig n hx), eq_top_iff.mpr <| htop0 ▸ iSup_le fun d ↦
          (by rw [vacuumWeight_of_nonneg Φ hΦ hΦs a (Int.natCast_nonneg d), Int.cast_natCast] :
            _ ≤ VW(a) d).trans (le_iSup VW(a) (d : ℤ))⟩,
      heig, ⟨0, fun n hn ↦ vacuumWeight_of_neg Φ hΦ hΦs a hn⟩, fun n ↦ by
        by_cases hn : 0 ≤ n
        · rw [vacuumWeight_of_nonneg Φ hΦ hΦs a hn,
            show (n : K) = (n.toNat : K) by rw [← Int.cast_natCast, Int.toNat_of_nonneg hn],
            ← vacuumSpanNat_eq_eigenspace Φ hΦ hΦs a n.toNat]
          exact Module.Finite.iff_fg.mpr (vacuumSpanNat_prop Φ hΦ hΦs a n.toNat).2
        · rw [vacuumWeight_of_neg Φ hΦ hΦs a (not_le.mp hn)]
          exact Module.Finite.iff_fg.mpr Submodule.fg_bot,
      by rw [affineVertexAlgebra_vacuum, vacuumWeight_of_nonneg Φ hΦ hΦs a (le_refl 0)]; simp,
      fun {m n} k {u v} hu hv ↦ ?_⟩
    have hres := (TauCeti.FormalVertexAxioms.hasConformalWeight_iff.mpr
      (hL0.symm ▸ heig m hu)).ncoeff_apply hω
      (TauCeti.FormalVertexAxioms.hasConformalWeight_iff.mpr (hL0.symm ▸ heig n hv)) k
    rw [TauCeti.FormalVertexAxioms.hasConformalWeight_iff, hL0,
      show (n : K) + (m : K) - (k : K) - 1 = ((m + n - k - 1 : ℤ) : K) by push_cast; ring] at hres
    by_cases hmnk : 0 ≤ m + n - k - 1
    · rw [vacuumWeight_of_nonneg Φ hΦ hΦs a hmnk]; exact Module.End.mem_eigenspace_iff.mpr hres
    · rw [vacuumWeight_of_neg Φ hΦ hΦs a (not_le.mp hmnk), Submodule.mem_bot]
      have hdisj : Disjoint (D₀(a).eigenspace ((m + n - k - 1 : ℤ) : K)) ⊤ := htop0 ▸
        (D₀(a).eigenspaces_iSupIndep _).mono_right (iSup_le fun d ↦ le_iSup₂_of_le (d : K)
          (by rw [← Int.cast_natCast]; exact Int.cast_injective.ne (by omega)) le_rfl)
      exact (Submodule.mem_bot K).mp
        ((disjoint_top.mp hdisj) ▸ Module.End.mem_eigenspace_iff.mpr hres)
section AffineConfCor
variable [CharZero K] [FiniteDimensional K L] (ω : VacuumModule Φ hΦ hΦs a) (c : K)
variable (hω : (affineVertexAlgebra Φ hΦ hΦs a).IsConformalVector ω c)
variable (hL0 : (affineVertexAlgebra Φ hΦ hΦs a).virasoroMode ω 0 =
  vacuumDegreeOperator Φ hΦ hΦs a)
/-- Central charge of `affineVOAOfConformal`. -/
@[simp, grind =] theorem affineVOAOfConformal_centralCharge :
    (affineVOAOfConformal Φ hΦ hΦs a ω c hω hL0).centralCharge = c := by
  rw [affineVOAOfConformal]
/-- Weight subspaces of `affineVOAOfConformal`. -/
@[simp, grind =] theorem affineVOAOfConformal_weight (n : ℤ) :
    (affineVOAOfConformal Φ hΦ hΦs a ω c hω hL0).weight n = vacuumWeight Φ hΦ hΦs a n := by
  rw [affineVOAOfConformal]
/-- Every `affineVOAOfConformal` is of CFT type. -/
theorem isCFTType_affineVOAOfConformal :
    (affineVOAOfConformal Φ hΦ hΦs a ω c hω hL0).IsCFTType := by
  rw [isCFTType_iff]
  refine ⟨fun n hn ↦ by rw [affineVOAOfConformal_weight, vacuumWeight_of_neg Φ hΦ hΦs a hn], ?_⟩
  rw [affineVOAOfConformal_weight, vacuumWeight_of_nonneg Φ hΦ hΦs a (le_refl 0),
    show ((0 : ℤ) : K) = ((0 : ℕ) : K) by simp, ← vacuumSpanNat_eq_eigenspace Φ hΦ hΦs a 0,
    vacuumSpanNat, finrank_span_singleton (vacuum_ne_zero Φ hΦ hΦs a)]
end AffineConfCor
private lemma eq_of_agree_on_negModeSpan {R H V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (vac : V) (F : H → VertexOperator R V) (hspan : negModeSpan vac F = ⊤)
    {S T : Module.End R V} (hvac : S vac = T vac)
    (hcomm : ∀ (x : H) (k : ℕ), ⁅S, (F x)[[-(k : ℤ) - 1]]⁆ = ⁅T, (F x)[[-(k : ℤ) - 1]]⁆) :
    S = T :=
  LinearMap.ext fun v ↦ negModeSpan_induction (by rw [hspan]; trivial : v ∈ _)
    (p := fun w ↦ S w = T w) hvac (by simp) (fun _ _ hx hy ↦ by simp [hx, hy])
    (fun _ _ hx ↦ by simp [hx]) fun x k w hw ↦ by
      have hc := LinearMap.congr_fun (hcomm x k) w
      rwa [Ring.lie_def, Ring.lie_def, LinearMap.sub_apply, LinearMap.sub_apply,
        mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
        hw, sub_left_inj] at hc
end VacuumGrading
section HeisenbergVOA
open TauCeti.CurrentAlgebra
variable {K H ι : Type*} [Field K] [CharZero K] [LieRing H] [LieAlgebra K H] [IsLieAbelian H]
variable (Φ : LinearMap.BilinForm K H) (hΦ : Φ.lieInvariant H) (hΦs : Φ.IsSymm) (a : K)
variable [Fintype ι] (e f : ι → H)
variable (hdual : ∀ x : H, ∑ i, (-a * Φ x (e i)) • f i = x)
variable (hnorm : ∀ i : ι, -a * Φ (e i) (f i) = 1)
include hdual in
private lemma heisenberg_L0_eq :
    (affineVertexAlgebra Φ hΦ hΦs a).virasoroMode (heisenbergConformalVector Φ hΦ hΦs a e f) 0 =
      vacuumDegreeOperator Φ hΦ hΦs a :=
  eq_of_agree_on_negModeSpan (vacuum Φ hΦ hΦs a) (vacuumCurrentField Φ hΦ hΦs a)
    (negModeSpan_vacuumCurrentField ..) (by
      rw [vacuumDegreeOperator_vacuum, ← affineVertexAlgebra_vacuum Φ hΦ hΦs a]
      exact (affineVertexAlgebra Φ hΦ hΦs a).virasoroMode_apply_vacuum_of_ge_neg_one _ (by omega))
    fun x k ↦ by
      rw [lie_virasoroMode_heisenbergConformalVector_vacuumCurrentField Φ hΦ hΦs a e f hdual
        x 0 (-(k : ℤ) - 1), Int.zero_add, vacuumCurrentField_def,
        lie_vacuumDegreeOperator_ncoeff_currentField]
include hdual hnorm in
/-- The **Heisenberg VOA** $M(1)$ of central charge $c = \lvert \iota \rvert$. -/
def heisenbergVOA : VertexOperatorAlgebra K (VacuumModule Φ hΦ hΦs a) :=
  have : FiniteDimensional K H := finite_of_heisenberg_dual Φ a hdual
  affineVOAOfConformal Φ hΦ hΦs a (heisenbergConformalVector Φ hΦ hΦs a e f) (Fintype.card ι : K)
    (isConformalVector_heisenbergConformalVector Φ hΦ hΦs a e f hdual hnorm)
    (heisenberg_L0_eq Φ hΦ hΦs a e f hdual)
/-- The central charge of `heisenbergVOA` equals $\lvert \iota \rvert$. -/
@[simp, grind =] theorem heisenbergVOA_centralCharge :
    (heisenbergVOA Φ hΦ hΦs a e f hdual hnorm).centralCharge = (Fintype.card ι : K) := by
  have : FiniteDimensional K H := finite_of_heisenberg_dual Φ a hdual
  rw [heisenbergVOA, affineVOAOfConformal_centralCharge]
/-- Every `heisenbergVOA` is of CFT type. -/
theorem isCFTType_heisenbergVOA : (heisenbergVOA Φ hΦ hΦs a e f hdual hnorm).IsCFTType :=
  have : FiniteDimensional K H := finite_of_heisenberg_dual Φ a hdual
  isCFTType_affineVOAOfConformal Φ hΦ hΦs a _ _ _ (heisenberg_L0_eq Φ hΦ hΦs a e f hdual)
end HeisenbergVOA
section RatHeisenbergVOA
open TauCeti.CurrentAlgebra
/-- Concrete rank-$d$ rational **Heisenberg VOA** of central charge $c = d$ over $\mathbb{Q}$. -/
def ratHeisenbergVOA (d : ℕ) : VertexOperatorAlgebra ℚ (VacuumModule (ratHeisenbergBilin d)
      (lieInvariant_of_isLieAbelian (ratHeisenbergBilin d)) (ratHeisenbergBilin_isSymm d) (-1)) :=
  heisenbergVOA (ratHeisenbergBilin d) (lieInvariant_of_isLieAbelian (ratHeisenbergBilin d))
    (ratHeisenbergBilin_isSymm d) (-1 : ℚ) (ratHeisenbergGen d) (ratHeisenbergGen d)
    sum_ratHeisenbergGen_dual ratHeisenbergGen_norm
/-- The rank-$d$ rational Heisenberg VOA has central charge $d$ and is of CFT type. -/
theorem ratHeisenbergVOA_centralCharge_and_cft (d : ℕ) :
    (ratHeisenbergVOA d).centralCharge = (d : ℚ) ∧ (ratHeisenbergVOA d).IsCFTType :=
  ⟨by simp [ratHeisenbergVOA], isCFTType_heisenbergVOA _ _ _ _ _ _ _ _⟩
end RatHeisenbergVOA
section AffineSugawara
open TauCeti.CurrentAlgebra
variable {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype ι]
variable (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (e f : ι → L)
local notation "AV(" a ")" => affineVertexAlgebra Φ hΦ hΦs a
local notation "JF(" a ")" => vacuumCurrentField Φ hΦ hΦs a
/-- The **Sugawara conformal vector**
$\frac{1}{2(k+h^\vee)} \sum_i (e_i)_{(-1)}(f_i)_{(-1)}|0\rangle$. -/
def sugawaraConformalVector (k hDual : K) : VacuumModule Φ hΦ hΦs (-k) :=
  (2 * (k + hDual))⁻¹ • ∑ i, ((vacuumCurrentField Φ hΦ hΦs (-k) (e i))[[-1]])
    (((vacuumCurrentField Φ hΦ hΦs (-k) (f i))[[-1]]) (vacuum Φ hΦ hΦs (-k)))
/-- Definitional equation for `VertexOperatorAlgebra.sugawaraConformalVector`. -/
lemma sugawaraConformalVector_def (k hDual : K) :
    sugawaraConformalVector Φ hΦ hΦs e f k hDual =
      (2 * (k + hDual))⁻¹ • ∑ i, ((vacuumCurrentField Φ hΦ hΦs (-k) (e i))[[-1]])
        (((vacuumCurrentField Φ hΦ hΦs (-k) (f i))[[-1]]) (vacuum Φ hΦ hΦs (-k))) := by
  rw [sugawaraConformalVector]
private lemma dual_swap_sum {P : Type*} [AddCommGroup P] [Module K P] (hΦs : Φ.IsSymm)
    (hdual : ∀ x : L, ∑ i, Φ x (e i) • f i = x) (B : L →ₗ[K] L →ₗ[K] P) :
    ∑ i, B (e i) (f i) = ∑ i, B (f i) (e i) := by
  calc ∑ i, B (e i) (f i) = ∑ i, ∑ j, Φ (e i) (e j) • B (f j) (f i) := sum_congr rfl fun i _ ↦
        by conv_lhs => rw [← hdual (e i)]; simp [map_sum, LinearMap.sum_apply, map_smul]
    _ = ∑ j, ∑ i, Φ (e i) (e j) • B (f j) (f i) := sum_comm
    _ = ∑ j, B (f j) (e j) := sum_congr rfl fun j _ ↦ by
        have h2 : ∑ i, Φ (e i) (e j) • f i = e j := by simp_rw [hΦs.eq _ (e j)]; exact hdual (e j)
        conv_rhs => rw [← h2]; simp [map_sum, map_smul]
private lemma sum_lie_dual_eq_zero [CharZero K] (hΦs : Φ.IsSymm)
    (hdual : ∀ x : L, ∑ i, Φ x (e i) • f i = x) : ∑ i, ⁅e i, f i⁆ = 0 := by
  let B : L →ₗ[K] L →ₗ[K] L := LinearMap.mk₂ K (fun x y ↦ ⁅x, y⁆)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have hsw : ∑ i, ⁅e i, f i⁆ = ∑ i, ⁅f i, e i⁆ := dual_swap_sum Φ e f hΦs hdual B
  exact (smul_eq_zero.mp (show (2 : K) • ∑ i, ⁅e i, f i⁆ = 0 by
    rw [two_smul]; nth_rw 2 [hsw]
    rw [show ∑ i, ⁅f i, e i⁆ = -∑ i, ⁅e i, f i⁆ by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ (lie_skew _ _).symm,
      add_neg_cancel])).resolve_left two_ne_zero
private lemma sum_apply_lie_dual_add_eq_zero {P : Type*} [AddCommGroup P] [Module K P]
    (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (hdual : ∀ x : L, ∑ i, Φ x (e i) • f i = x)
    (B : L →ₗ[K] L →ₗ[K] P) (z : L) : ∑ i, (B ⁅z, e i⁆ (f i) + B (e i) ⁅z, f i⁆) = 0 := by
  have hdl : ∀ x : L, ∑ i, Φ x (f i) • e i = x := by
    simpa using sum_heisenberg_dual_left hΦs (-1 : K) (by simpa using hdual)
  rw [sum_add_distrib, show ∑ i, B ⁅z, e i⁆ (f i) = -∑ j, B (e j) ⁅z, f j⁆ from calc
    ∑ i, B ⁅z, e i⁆ (f i) = ∑ i, ∑ j, Φ ⁅z, e i⁆ (f j) • B (e j) (f i) := sum_congr rfl fun i _ ↦
      by conv_lhs => rw [← hdl ⁅z, e i⁆]; simp [map_sum, LinearMap.sum_apply, map_smul]
    _ = ∑ j, ∑ i, (-Φ ⁅z, f j⁆ (e i)) • B (e j) (f i) := by
      rw [sum_comm]; exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by
        have hi := hΦ z (e i) (f j); rw [hΦs.eq (e i) ⁅z, f j⁆] at hi; rw [hi]
    _ = -∑ j, B (e j) (∑ i, Φ ⁅z, f j⁆ (e i) • f i) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ ↦ by
        rw [map_sum, ← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by rw [map_smul, neg_smul]
    _ = -∑ j, B (e j) ⁅z, f j⁆ := congrArg (-·) (sum_congr rfl fun j _ ↦ by rw [hdual ⁅z, f j⁆]),
    neg_add_cancel]
include hΦ hΦs in
private lemma isConformalVector_sugawara_of_generic [CharZero K] {V : Type*} [AddCommGroup V]
    [Module K V] (A : TauCeti.FormalVertexAxioms K V) (J : L →ₗ[K] VertexOperator K V)
    (emb : L →ₗ[K] V) (ω : V) {k hDual : K}
    (hω : ω = (2 * (k + hDual))⁻¹ • ∑ i, ((J (e i))[[-1]]) (((J (f i))[[-1]]) A.vacuum))
    (hspan : negModeSpan A.vacuum J = ⊤) (hemb : ∀ x, emb x = ((J x)[[-1]]) A.vacuum)
    (hfield : ∀ x, A.field (emb x) = J x)
    (hJvac : ∀ (x : L) {n : ℤ}, 0 ≤ n → ((J x)[[n]]) A.vacuum = 0)
    (hJlie : ∀ (x y : L) (m n : ℤ), ⁅(J x)[[m]], (J y)[[n]]⁆ = (J ⁅x, y⁆)[[m + n]] +
      algebraMap K (Module.End K V) (if m + n = 0 then (-k) * (n : K) * Φ x y else 0))
    (hJtrans : ∀ (x : L) (m : ℤ), ⁅A.translation, (J x)[[m]]⁆ = -((m : K) • (J x)[[m - 1]]))
    (hdual : ∀ x : L, ∑ i, Φ x (e i) • f i = x) (hnorm : ∀ i : ι, Φ (e i) (f i) = 1)
    (hCas : ∀ x : L, ∑ i, ⁅e i, ⁅f i, x⁆⁆ = (2 * hDual) • x) (hnc : k + hDual ≠ 0) :
    A.IsConformalVector ω (k * (Fintype.card ι : K) / (k + hDual)) ∧
    ∀ (z : L) (r m : ℤ), ⁅A.virasoroMode ω r, (J z)[[m]]⁆ = -((m : K) • (J z)[[r + m]]) := by
  have hsum0 : ∑ i, ⁅e i, f i⁆ = 0 := sum_lie_dual_eq_zero Φ e f hΦs hdual
  have hdl : ∀ x : L, ∑ i, Φ x (f i) • e i = x := by
    simpa using sum_heisenberg_dual_left hΦs (-1 : K) (by simpa using hdual)
  have hJstep (x y : L) (n : ℤ) (u : V) : ((J x)[[n]]) (((J y)[[-1]]) u) =
      ((J y)[[-1]]) (((J x)[[n]]) u) + ((J ⁅x, y⁆)[[n - 1]]) u +
        if n = 1 then (k * Φ x y) • u else 0 := by
    have hc := LinearMap.congr_fun (hJlie x y n (-1)) u
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      LinearMap.add_apply, Module.algebraMap_end_apply, sub_eq_iff_eq_add] at hc
    rw [hc, show n + -1 = n - 1 by omega]
    have hite : (if n - 1 = 0 then (-k) * ((-1 : ℤ) : K) * Φ x y else 0) • u =
        if n = 1 then (k * Φ x y) • u else 0 := by
      split_ifs with h1 h2 <;> first | omega | (congr 1; simp)
    rw [hite, add_comm (((J y)[[-1]]) _)]; abel_nf
  have hLcomm (z : L) (r m : ℤ) :
      ⁅A.virasoroMode ω r, (J z)[[m]]⁆ = -((m : K) • (J z)[[r + m]]) := by
    have hcas : ∑ i, ⁅⁅z, e i⁆, f i⁆ = (2 * hDual) • z := by
      have hrew (i : ι) : ⁅⁅z, e i⁆, f i⁆ = ⁅f i, ⁅e i, z⁆⁆ := by
        rw [← lie_skew (f i), ← lie_skew (e i), neg_lie, neg_neg]
      simp_rw [hrew]
      exact (dual_swap_sum Φ e f hΦs hdual (LinearMap.mk₂ K (fun x y ↦ ⁅x, ⁅y, z⁆⁆)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp))).symm.trans (hCas z)
    have hcon {g h : ι → L} (hgh : ∀ x, ∑ i, Φ x (g i) • h i = x) :
        ∑ i, (k * Φ z (g i)) • (((J (h i))[[-1]]) A.vacuum) = k • (((J z)[[-1]]) A.vacuum) := by
      simp_rw [mul_smul, ← smul_sum]; congr 1
      calc ∑ i, Φ z (g i) • (((J (h i))[[-1]]) A.vacuum)
          = ((J (∑ i, Φ z (g i) • h i))[[-1]]) A.vacuum := by
            simp only [map_sum, map_smul, Finset.sum_apply, LinearMap.sum_apply,
              Pi.smul_apply, LinearMap.smul_apply]
        _ = ((J z)[[-1]]) A.vacuum := by rw [hgh z]
    have hge2 (j : ℕ) (hj : 2 ≤ j) (i : ι) :
        ((J z)[[j]]) (((J (e i))[[-1]]) (((J (f i))[[-1]]) A.vacuum)) =
          if j = 2 then (k * Φ z ⁅e i, f i⁆) • A.vacuum else 0 := by
      rw [hJstep, hJstep, hJstep, hJvac z (by omega), hJvac ⁅z, f i⁆ (by omega),
        hJvac ⁅z, e i⁆ (by omega), hJvac ⁅⁅z, e i⁆, f i⁆ (by omega)]
      simp only [show (j : ℤ) ≠ 1 by omega, ↓reduceIte, map_zero, zero_add, add_zero]
      split_ifs <;> first | omega | rfl |
        (congr 2; rw [← lie_skew, map_neg, LinearMap.neg_apply, hΦ, neg_neg])
    have hJ (j : ℕ) : ((J z)[[j]]) ω = if j = 1 then emb z else 0 := by
      rw [hω, map_smul, map_sum]; match j with
      | 0 =>
        simp only [Nat.cast_zero, zero_ne_one, ↓reduceIte]; refine smul_eq_zero_of_right _ ?_
        have hB := sum_apply_lie_dual_add_eq_zero Φ e f hΦ hΦs hdual
          (LinearMap.mk₂ K (fun x y ↦ ((J x)[[-1]]) (((J y)[[-1]]) A.vacuum))
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
            (fun _ _ _ ↦ by simp)) z
        refine (sum_congr rfl fun i _ ↦ ?_).trans hB
        rw [hJstep, hJstep, hJvac z (le_refl 0), map_zero, zero_add]
        simp only [show (0 : ℤ) ≠ 1 by omega, show (0 : ℤ) - 1 = -1 by omega, ↓reduceIte,
          add_zero, LinearMap.mk₂_apply]
        exact add_comm _ _
      | 1 =>
        simp only [Nat.cast_one, ↓reduceIte]
        have hterm (i : ι) : ((J z)[[1]]) (((J (e i))[[-1]]) (((J (f i))[[-1]]) A.vacuum)) =
            (k * Φ z (f i)) • (((J (e i))[[-1]]) A.vacuum) +
              ((J ⁅⁅z, e i⁆, f i⁆)[[-1]]) A.vacuum +
              (k * Φ z (e i)) • (((J (f i))[[-1]]) A.vacuum) := by
          rw [hJstep, hJstep, hJstep, hJvac z (by omega), hJvac ⁅z, f i⁆ (by omega),
            hJvac ⁅z, e i⁆ (by omega)]
          simp only [show (1 : ℤ) - 1 = 0 by omega, show (0 : ℤ) - 1 = -1 by omega,
            show (0 : ℤ) ≠ 1 by omega, ↓reduceIte, map_zero, zero_add, add_zero, map_smul]
        simp_rw [hterm, sum_add_distrib]
        rw [hcon hdl, hcon hdual, show ∑ i, ((J ⁅⁅z, e i⁆, f i⁆)[[-1]]) A.vacuum =
            (2 * hDual) • (((J z)[[-1]]) A.vacuum) by
            rw [show ∑ i, ((J ⁅⁅z, e i⁆, f i⁆)[[-1]]) A.vacuum =
                ((J (∑ i, ⁅⁅z, e i⁆, f i⁆))[[-1]]) A.vacuum by simp, hcas, map_smul]
            rfl,
          ← add_smul, ← add_smul, smul_smul,
          show (2 * (k + hDual))⁻¹ * (k + 2 * hDual + k) = 1 by field_simp [hnc]; ring,
          one_smul, hemb]
      | j + 2 =>
        simp only [show j + 2 ≠ 1 by omega, ↓reduceIte]; refine smul_eq_zero_of_right _ ?_
        simp_rw [hge2 (j + 2) (by omega)]; split_ifs
        · simp_rw [← sum_smul, ← mul_sum, ← map_sum, hsum0, map_zero, mul_zero, zero_smul]
        · simp
    rw [← neg_inj, neg_neg]
    have hcomm : ⁅(J z)[[m]], A.virasoroMode ω r⁆ = (m : K) • (J z)[[r + m]] := by
      ext v
      rw [TauCeti.FormalVertexAxioms.virasoroMode_def, ← hfield z, A.lie_ncoeff_apply_eq_finsum,
        finsum_eq_single _ 1]
      · simp only [hfield z, hJ 1, ↓reduceIte, Ring.choose_one_right,
          show m + (r + 1) - (1 : ℕ) = r + m by omega, ← Int.cast_smul_eq_zsmul K,
          LinearMap.smul_apply]
      · intro j hj; simp only [hfield z, hJ j, hj, ↓reduceIte, map_zero, Pi.zero_apply,
          LinearMap.zero_apply, smul_zero]
    rw [← hcomm, Ring.lie_def, Ring.lie_def, neg_sub]
  refine ⟨?_, hLcomm⟩
  let Lv := A.virasoroMode ω
  have hquad (r : ℤ) (hr : 0 ≤ r) (y z : L) :
      Lv r (((J y)[[-1]]) (((J z)[[-1]]) A.vacuum)) =
        ((J y)[[r - 1]]) (((J z)[[-1]]) A.vacuum) +
          ((J y)[[-1]]) (((J z)[[r - 1]]) A.vacuum) := by
    have hstep (x : L) (u : V) :
        Lv r (((J x)[[-1]]) u) = ((J x)[[-1]]) (Lv r u) + ((J x)[[r - 1]]) u := by
      have hc := LinearMap.congr_fun (hLcomm x r (-1)) u
      rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        LinearMap.neg_apply, LinearMap.smul_apply, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
        neg_neg, show r + -1 = r - 1 by omega, sub_eq_iff_eq_add] at hc; rw [hc, add_comm]
    rw [hstep y, hstep z, A.virasoroMode_apply_vacuum_of_ge_neg_one ω (by omega), map_zero,
      zero_add]; abel
  have hpos (r : ℤ) (hr : 1 ≤ r) : Lv r ω = (2 * (k + hDual))⁻¹ • ∑ i,
      (((J ⁅e i, f i⁆)[[r - 2]]) A.vacuum +
        if r - 1 = 1 then (k * Φ (e i) (f i)) • A.vacuum else 0) := by
    conv_lhs => arg 2; rw [hω]
    rw [map_smul, map_sum]; congr 1; refine sum_congr rfl fun i _ ↦ ?_
    rw [hquad r (by omega), hJvac (f i) (by omega : 0 ≤ r - 1), map_zero, add_zero, hJstep,
      hJvac (e i) (by omega : 0 ≤ r - 1), map_zero, zero_add, show r - 1 - 1 = r - 2 by omega]
  rw [A.isConformalVector_iff_field]; refine ⟨?_, ?_, ?_, ?_, fun j hj ↦ ?_⟩
  · rw [show (A.field ω)[[0]] = Lv (-1) by
      dsimp only [Lv]; rw [TauCeti.FormalVertexAxioms.virasoroMode_def]; rfl]
    exact eq_of_agree_on_negModeSpan A.vacuum J hspan
      (by rw [A.virasoroMode_apply_vacuum_of_ge_neg_one ω (le_refl _), A.translation_vacuum])
      fun x m ↦ by rw [hLcomm x (-1), hJtrans x,
        show (-1 : ℤ) + (-(m : ℤ) - 1) = -(m : ℤ) - 1 - 1 by omega]
  · rw [show (1 : ℤ) = 0 + 1 by rfl, ← A.virasoroMode_apply ω 0 ω]; conv_lhs => arg 2; rw [hω]
    conv_rhs => rw [hω]
    rw [map_smul, map_sum, smul_comm (2 : K) (2 * (k + hDual))⁻¹]; congr 1; rw [smul_sum]
    exact sum_congr rfl fun _ _ ↦ by
      rw [hquad 0 (le_refl 0), show (0 : ℤ) - 1 = -1 by omega, ← two_smul K]
  · rw [show (2 : ℤ) = 1 + 1 by rfl, ← A.virasoroMode_apply ω 1 ω, hpos 1 (le_refl 1)]
    simp only [show (1 : ℤ) - 1 ≠ 1 by omega, ↓reduceIte, add_zero,
      show (1 : ℤ) - 2 = -1 by omega, show ∑ i, ((J ⁅e i, f i⁆)[[-1]]) A.vacuum =
        ((J (∑ i, ⁅e i, f i⁆))[[-1]]) A.vacuum by simp,
      hsum0, map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero]
  · rw [show (3 : ℤ) = 2 + 1 by rfl, ← A.virasoroMode_apply ω 2 ω, hpos 2 (by omega)]
    have hterm (i : ι) : ((J ⁅e i, f i⁆)[[2 - 2]]) A.vacuum +
        (if (2 : ℤ) - 1 = 1 then (k * Φ (e i) (f i)) • A.vacuum else 0) = k • A.vacuum := by
      rw [show (2 : ℤ) - 2 = 0 by omega, hJvac _ (le_refl 0), zero_add,
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, hnorm i, mul_one]
    simp only [hterm, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul]
    congr 1; field_simp [hnc]
  · rw [show j = (j - 1) + 1 by omega, ← A.virasoroMode_apply ω (j - 1) ω,
      hpos (j - 1) (by omega)]
    exact smul_eq_zero_of_right _ (sum_eq_zero fun i _ ↦ by
      rw [hJvac _ (by omega), ite_eq_right_iff.mpr fun _ ↦ by omega, add_zero])
section SugawaraMain
variable [CharZero K] {k hDual : K} (hdual : ∀ x : L, ∑ i, Φ x (e i) • f i = x)
variable (hnorm : ∀ i : ι, Φ (e i) (f i) = 1)
variable (hCas : ∀ x : L, ∑ i, ⁅e i, ⁅f i, x⁆⁆ = (2 * hDual) • x) (hnc : k + hDual ≠ 0)
include hdual hnorm hCas hnc in
private lemma sugawara_hgen :
    (affineVertexAlgebra Φ hΦ hΦs (-k)).IsConformalVector
      (sugawaraConformalVector Φ hΦ hΦs e f k hDual)
      (k * (Fintype.card ι : K) / (k + hDual)) ∧
    ∀ (z : L) (r m : ℤ), ⁅(affineVertexAlgebra Φ hΦ hΦs (-k)).virasoroMode
      (sugawaraConformalVector Φ hΦ hΦs e f k hDual) r,
      (vacuumCurrentField Φ hΦ hΦs (-k) z)[[m]]⁆ =
      -((m : K) • (vacuumCurrentField Φ hΦ hΦs (-k) z)[[r + m]]) := by
  have hvac := affineVertexAlgebra_vacuum Φ hΦ hΦs (-k)
  have htr : ∀ (x : L) (m : ℤ), ⁅AV(-k).translation, (JF(-k) x)[[m]]⁆ =
      -((m : K) • (JF(-k) x)[[m - 1]]) := fun x m ↦ by
    have hT := TauCeti.CurrentAlgebra.lie_vacuumTranslation_ncoeff_currentField
      (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := -k) x m
    rw [← vacuumCurrentField_def] at hT
    exact (affineVertexAlgebra_translation Φ hΦ hΦs (-k)).symm ▸ hT
  exact isConformalVector_sugawara_of_generic Φ hΦ hΦs e f AV(-k) JF(-k)
    (affineStateEmbedding Φ hΦ hΦs (-k)) (sugawaraConformalVector Φ hΦ hΦs e f k hDual)
    (k := k) (hDual := hDual)
    (hvac.symm ▸ sugawaraConformalVector_def Φ hΦ hΦs e f k hDual)
    (hvac.symm ▸ negModeSpan_vacuumCurrentField Φ hΦ hΦs (-k))
    (fun x ↦ hvac.symm ▸ affineStateEmbedding_apply Φ hΦ hΦs (-k) x)
    (affineVertexAlgebra_field_affineStateEmbedding Φ hΦ hΦs (-k))
    (by
      intro x n hn
      exact hvac.symm ▸ ncoeff_vacuumCurrentField_vacuum_eq_zero Φ hΦ hΦs (-k) x hn)
    (lie_ncoeff_vacuumCurrentField Φ hΦ hΦs (-k)) htr hdual hnorm hCas hnc
include hdual hnorm hCas hnc in
/-- **Segal--Sugawara theorem**: at non-critical level $k + h^\vee \ne 0$, $\omega_{\mathrm{Sug}}$
is a conformal vector of central charge $k \dim_K L / (k + h^\vee)$ with $L_0 = D_0$. -/
theorem isConformalVector_sugawaraConformalVector :
    (affineVertexAlgebra Φ hΦ hΦs (-k)).IsConformalVector
      (sugawaraConformalVector Φ hΦ hΦs e f k hDual)
      (k * (Module.finrank K L : K) / (k + hDual)) ∧
    (affineVertexAlgebra Φ hΦ hΦs (-k)).virasoroMode
      (sugawaraConformalVector Φ hΦ hΦs e f k hDual) 0 =
      vacuumDegreeOperator Φ hΦ hΦs (-k) := by
  have hgen := sugawara_hgen Φ hΦ hΦs e f hdual hnorm hCas hnc
  refine ⟨?_, ?_⟩
  · rw [show Module.finrank K L = Fintype.card ι by
      simpa using finrank_eq_card_of_heisenberg_dual hΦs (-1 : K) (by simpa using hdual)
        (by simpa using hnorm)]
    exact hgen.1
  · refine eq_of_agree_on_negModeSpan (vacuum Φ hΦ hΦs (-k)) (vacuumCurrentField Φ hΦ hΦs (-k))
      (negModeSpan_vacuumCurrentField Φ hΦ hΦs (-k)) ?_ fun x m ↦ ?_
    · rw [vacuumDegreeOperator_vacuum, ← affineVertexAlgebra_vacuum Φ hΦ hΦs (-k)]
      exact AV(-k).virasoroMode_apply_vacuum_of_ge_neg_one _ (by omega)
    · have hdeg := TauCeti.CurrentAlgebra.lie_vacuumDegreeOperator_ncoeff_currentField
        (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := -k) x (-(m : ℤ) - 1)
      rw [← vacuumCurrentField_def] at hdeg
      refine (hgen.2 x 0 (-(m : ℤ) - 1)).trans (Eq.trans ?_ hdeg.symm)
      exact congrArg (fun n : ℤ ↦ -(((-(m : ℤ) - 1 : ℤ) : K) • (JF(-k) x)[[n]]))
        (Int.zero_add _)
include hdual hnorm hCas hnc in
/-- The **universal affine VOA** $V^k(\mathfrak{g})$ at non-critical level $k + h^\vee \ne 0$. -/
def affineVOA : VertexOperatorAlgebra K (VacuumModule Φ hΦ hΦs (-k)) :=
  have : FiniteDimensional K L := finite_of_heisenberg_dual Φ (-1 : K) (by simpa using hdual)
  have hS := isConformalVector_sugawaraConformalVector Φ hΦ hΦs e f hdual hnorm hCas hnc
  affineVOAOfConformal Φ hΦ hΦs (-k) (sugawaraConformalVector Φ hΦ hΦs e f k hDual)
    (k * (Module.finrank K L : K) / (k + hDual)) hS.1 hS.2
/-- **Sugawara central charge**: $c(V^k(\mathfrak{g})) = k \dim_K \mathfrak{g} / (k + h^\vee)$. -/
@[simp, grind =] theorem affineVOA_centralCharge :
    (affineVOA Φ hΦ hΦs e f hdual hnorm hCas hnc).centralCharge =
      k * (Module.finrank K L : K) / (k + hDual) := by
  have : FiniteDimensional K L := finite_of_heisenberg_dual Φ (-1 : K) (by simpa using hdual)
  rw [affineVOA, affineVOAOfConformal_centralCharge]
/-- The universal affine VOA $V^k(\mathfrak{g})$ is of CFT type. -/
theorem isCFTType_affineVOA : (affineVOA Φ hΦ hΦs e f hdual hnorm hCas hnc).IsCFTType :=
  have : FiniteDimensional K L := finite_of_heisenberg_dual Φ (-1 : K) (by simpa using hdual)
  have hS := isConformalVector_sugawaraConformalVector Φ hΦ hΦs e f hdual hnorm hCas hnc
  isCFTType_affineVOAOfConformal Φ hΦ hΦs (-k) _ _ hS.1 hS.2
/-- The **simple affine VOA** $L_k(\mathfrak{g}) = V^k(\mathfrak{g}) / J_k$. -/
def simpleAffineVOA : VertexOperatorAlgebra K (VacuumModule Φ hΦ hΦs (-k) ⧸
      (affineVOA Φ hΦ hΦs e f hdual hnorm hCas hnc).maximalProperGradedIdeal) :=
  (affineVOA Φ hΦ hΦs e f hdual hnorm hCas hnc).simpleQuotient
    (isCFTType_affineVOA Φ hΦ hΦs e f hdual hnorm hCas hnc)
/-- $L_k(\mathfrak{g})$ is a simple CFT-type VOA of central charge $c(k)$. -/
theorem isSimple_simpleAffineVOA :
    (simpleAffineVOA Φ hΦ hΦs e f hdual hnorm hCas hnc).va.IsSimple ∧
    (simpleAffineVOA Φ hΦ hΦs e f hdual hnorm hCas hnc).IsCFTType ∧
    (simpleAffineVOA Φ hΦ hΦs e f hdual hnorm hCas hnc).centralCharge =
      k * (Module.finrank K L : K) / (k + hDual) :=
  ⟨isSimple_simpleQuotient _ _, isCFTType_simpleQuotient _ _, by
    rw [simpleAffineVOA, simpleQuotient, quotient_centralCharge, affineVOA_centralCharge]⟩
end SugawaraMain
end AffineSugawara
end VertexOperatorAlgebra
/-! ### Section 4: Free Fermion Fock Space, Lattice VOA State Space, and $c = 24$ Bridge -/
namespace FreeFermion
section FreeFermion
variable (d : ℕ) (K : Type*) [Field K]
/-- The **rank-$d$ Neveu--Schwarz free fermion Fock space**. -/
abbrev FermionFock : Type _ := Finset (Fin d × ℕ) →₀ K
/-- The free fermion vacuum vector $\lvert 0 \rangle = \delta_\emptyset$. -/
def fermionVacuum : FermionFock d K := Finsupp.single ∅ 1

private def fermionKey (p : Fin d × ℕ) : ℕ := d * p.2 + p.1.1
private lemma fermionKey_injective : Function.Injective (fermionKey d) := fun p q h ↦ by
  dsimp [fermionKey] at h; have hd : 0 < d := Fin.pos p.1
  have h2 : p.2 = q.2 := by
    have := congrArg (· / d) h
    rwa [Nat.mul_add_div hd, Nat.mul_add_div hd, Nat.div_eq_of_lt p.1.2, Nat.div_eq_of_lt q.1.2,
      add_zero, add_zero] at this
  exact Prod.ext (Fin.ext (Nat.add_left_cancel (h2 ▸ h))) h2
private def fermionSign (p : Fin d × ℕ) (S : Finset (Fin d × ℕ)) : K :=
  (-1 : K) ^ (S.filter fun q ↦ fermionKey d q < fermionKey d p).card
local notation "σ(" p ", " S ")" => fermionSign d K p S
local notation "sg(" S ", " c ")" => Finsupp.single S c
private lemma fermionSign_sq (p : Fin d × ℕ) (S : Finset (Fin d × ℕ)) : σ(p, S) * σ(p, S) = 1 :=
  by simp only [fermionSign, ← mul_pow, show (-1 : K) * (-1) = 1 by ring, one_pow]
private lemma fermionSign_erase_self (p : Fin d × ℕ) (S : Finset (Fin d × ℕ)) :
    σ(p, S.erase p) = σ(p, S) := by
  simp only [fermionSign]; congr 2; ext q; simp only [mem_filter, mem_erase]
  exact ⟨fun ⟨⟨_, hq⟩, h⟩ ↦ ⟨hq, h⟩, fun ⟨hq, h⟩ ↦ ⟨⟨fun e ↦ by subst e; omega, hq⟩, h⟩⟩
private lemma fermionSign_insert_ne {p q : Fin d × ℕ} {S : Finset (Fin d × ℕ)} (hqS : q ∉ S) :
    σ(p, insert q S) = (if fermionKey d q < fermionKey d p then (-1 : K) else 1) * σ(p, S) := by
  simp only [fermionSign, filter_insert]; split_ifs
  · rw [card_insert_of_notMem (by simp [hqS]), pow_succ, mul_comm]
  · simp
private lemma fermionSign_erase_ne {p q : Fin d × ℕ} {S : Finset (Fin d × ℕ)} (hqS : q ∈ S) :
    σ(p, S.erase q) = (if fermionKey d q < fermionKey d p then (-1 : K) else 1) * σ(p, S) := by
  have h1 := fermionSign_insert_ne d K (p := p) (notMem_erase q S)
  rw [insert_erase hqS] at h1; rw [h1, ← mul_assoc]; split_ifs <;> simp
private lemma fermionSign_pair_cancel {p q : Fin d × ℕ} (hpq : p ≠ q) (a b : K) :
    (if fermionKey d q < fermionKey d p then (-1 : K) else 1) * a * b +
      (if fermionKey d p < fermionKey d q then (-1 : K) else 1) * b * a = 0 := by
  rcases lt_or_gt_of_ne ((fermionKey_injective d).ne hpq) with h | h <;>
    simp [h, not_lt.mpr (le_of_lt h)] <;> ring
/-- Odd creation operator $\psi^i_{(-k-1)}$ on `FermionFock d K`. -/
def fermionCreate (i : Fin d) (k : ℕ) : Module.End K (FermionFock d K) :=
  Finsupp.lsum K fun S ↦
    if (i, k) ∈ S then 0 else σ((i, k), S) • Finsupp.lsingle (insert (i, k) S)
/-- Odd annihilation operator $\psi^i_{(k)}$ on `FermionFock d K`. -/
def fermionAnnihil (i : Fin d) (k : ℕ) : Module.End K (FermionFock d K) :=
  Finsupp.lsum K fun S ↦ if (i, k) ∈ S then σ((i, k), S) • Finsupp.lsingle (S.erase (i, k)) else 0
/-- The $n$-th Neveu--Schwarz free fermion mode $\psi^i_{(n)}$ on `FermionFock d K`. -/
def fermionMode (i : Fin d) (n : ℤ) : Module.End K (FermionFock d K) :=
  if 0 ≤ n then fermionAnnihil d K i n.toNat else fermionCreate d K i (-n - 1).toNat
local notation "FC(" i ", " k ")" => fermionCreate d K i k
local notation "FA(" i ", " k ")" => fermionAnnihil d K i k
local notation "ψ(" i ", " n ")" => fermionMode d K i n
local notation "v₀" => fermionVacuum d K
private lemma fermionCreate_single (i : Fin d) (k : ℕ) (S : Finset (Fin d × ℕ)) (c : K) :
    FC(i, k) sg(S, c) = if (i, k) ∈ S then 0 else sg(insert (i, k) S, σ((i, k), S) * c) := by
  simp only [fermionCreate, Finsupp.lsum_single]; split_ifs <;> simp
private lemma fermionAnnihil_single (i : Fin d) (k : ℕ) (S : Finset (Fin d × ℕ)) (c : K) :
    FA(i, k) sg(S, c) = if (i, k) ∈ S then sg(S.erase (i, k), σ((i, k), S) * c) else 0 := by
  simp only [fermionAnnihil, Finsupp.lsum_single]; split_ifs <;> simp
/-- **CAR**: $\{\psi^i_{(m)}, \psi^j_{(n)}\} = \delta_{i, j} \delta_{m + n, -1} \cdot 1$. -/
theorem fermionMode_anticomm (i j : Fin d) (m n : ℤ) :
    fermionMode d K i m * fermionMode d K j n +
      fermionMode d K j n * fermionMode d K i m = if i = j ∧ m + n = -1 then 1 else 0 := by
  have hext {A B C : Module.End K (FermionFock d K)}
      (h : ∀ S, A (B sg(S, 1)) + B (A sg(S, 1)) = C sg(S, 1)) : A * B + B * A = C :=
    Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring <| by simpa [mul_apply_eq_comp] using h S
  have hcc (a b : Fin d) (k l : ℕ) : FC(a, k) * FC(b, l) + FC(b, l) * FC(a, k) = 0 :=
    hext fun S ↦ by
      simp only [LinearMap.zero_apply, fermionCreate_single]; by_cases hpq : (a, k) = (b, l)
      · cases hpq; split_ifs <;> simp [fermionCreate_single]
      · if hi : (a, k) ∈ S then split_ifs <;> simp [hi, fermionCreate_single]
        else if hj : (b, l) ∈ S then simp [hi, hj, fermionCreate_single]
        else
          simp only [hi, hj, ↓reduceIte, fermionCreate_single, mem_insert, hpq, Ne.symm hpq,
            or_false, mul_one]
          rw [insert_comm, fermionSign_insert_ne d K hj, fermionSign_insert_ne d K hi,
            ← Finsupp.single_add, fermionSign_pair_cancel d K hpq, Finsupp.single_zero]
  have haa (a b : Fin d) (k l : ℕ) : FA(a, k) * FA(b, l) + FA(b, l) * FA(a, k) = 0 :=
    hext fun S ↦ by
      simp only [LinearMap.zero_apply, fermionAnnihil_single]; by_cases hpq : (a, k) = (b, l)
      · cases hpq; split_ifs <;> simp [fermionAnnihil_single]
      · if hi : (a, k) ∈ S then if hj : (b, l) ∈ S then
          simp only [hi, hj, ↓reduceIte, fermionAnnihil_single, mem_erase, hpq, Ne.symm hpq,
            ne_eq, not_false_eq_true, and_self, mul_one]
          rw [erase_right_comm, fermionSign_erase_ne d K hj, fermionSign_erase_ne d K hi,
            ← Finsupp.single_add, fermionSign_pair_cancel d K hpq, Finsupp.single_zero]
        else simp [hi, hj, fermionAnnihil_single]
        else split_ifs <;> simp [hi, fermionAnnihil_single]
  have hca (a b : Fin d) (k l : ℕ) :
      FC(a, k) * FA(b, l) + FA(b, l) * FC(a, k) = if a = b ∧ k = l then 1 else 0 :=
    hext fun S ↦ by
      by_cases hpq : (a, k) = (b, l)
      · rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, one_apply_eq_self, fermionCreate_single,
          fermionAnnihil_single]; by_cases hi : (a, k) ∈ S
        · simp [hi, fermionCreate_single, insert_erase hi, fermionSign_erase_self, fermionSign_sq]
        · simp [hi, fermionAnnihil_single, erase_insert hi, fermionSign, filter_insert, ← mul_pow]
      · simp only [show ¬ (a = b ∧ k = l) from fun ⟨h1, h2⟩ ↦ hpq (Prod.ext h1 h2), ↓reduceIte,
          LinearMap.zero_apply, fermionCreate_single, fermionAnnihil_single]
        if hi : (a, k) ∈ S then split_ifs <;> simp [hi, fermionCreate_single, hpq]
        else if hj : (b, l) ∈ S then
          simp only [hi, hj, ↓reduceIte, fermionCreate_single, fermionAnnihil_single, mem_erase,
            mem_insert, Ne.symm hpq, and_false, or_true, mul_one]
          rw [show insert (a, k) (S.erase (b, l)) = (insert (a, k) S).erase (b, l) by
              ext x; simp only [mem_insert, mem_erase]; exact ⟨by rintro (rfl | ⟨_, _⟩) <;> tauto,
                fun ⟨h1, h2⟩ ↦ h2.elim Or.inl fun h ↦ Or.inr ⟨h1, h⟩⟩,
            fermionSign_erase_ne d K hj, fermionSign_insert_ne d K hi, ← Finsupp.single_add,
            fermionSign_pair_cancel d K hpq, Finsupp.single_zero]
        else simp [hi, hj, fermionAnnihil_single, Ne.symm hpq]
  simp only [fermionMode]; by_cases hm : 0 ≤ m <;> by_cases hn : 0 ≤ n
  · simp only [hm, hn, ↓reduceIte, haa, show ¬ (i = j ∧ m + n = -1) by omega]
  · simp only [hm, hn, ↓reduceIte]; rw [add_comm, hca]; congr 1
    exact propext ⟨fun ⟨h, _⟩ ↦ ⟨h.symm, by omega⟩, fun ⟨h, _⟩ ↦ ⟨h.symm, by omega⟩⟩
  · simp only [hm, hn, ↓reduceIte, hca]; congr 1
    exact propext ⟨fun ⟨h, _⟩ ↦ ⟨h, by omega⟩, fun ⟨h, _⟩ ↦ ⟨h, by omega⟩⟩
  · simp only [hm, hn, ↓reduceIte, hcc, show ¬ (i = j ∧ m + n = -1) by omega]
private lemma fermionMode_swap (i j : Fin d) (m n : ℤ) (w : FermionFock d K) :
    ψ(i, m) (ψ(j, n) w) = (if i = j ∧ m + n = -1 then w else 0) - ψ(j, n) (ψ(i, m) w) := by
  have hc := LinearMap.congr_fun (fermionMode_anticomm d K i j m n) w
  rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp] at hc
  split_ifs at hc ⊢ <;> simp only [one_apply_eq_self, LinearMap.zero_apply] at hc <;>
    exact eq_sub_of_add_eq hc
private lemma fermionMode_single_zero (i : Fin d) (S : Finset (Fin d × ℕ)) (c : K) {r : ℤ}
    (hr : S.sup Prod.snd + 1 ≤ r) : ψ(i, r) sg(S, c) = 0 := by
  rw [fermionMode, ite_eq_left_iff.mpr (fun _ ↦ by omega), fermionAnnihil_single,
    ite_eq_right_iff.mpr fun hmem ↦ by have := le_sup (f := Prod.snd) hmem; omega]
private lemma fermionMode_vac_zero (i : Fin d) {r : ℤ} (hr : 0 ≤ r) : ψ(i, r) v₀ = 0 := by
  simp [fermionMode, hr, fermionVacuum, fermionAnnihil_single]
/-- The **free fermion field** $\psi^i(z) = \sum_{n \in \mathbb{Z}} \psi^i_{(n)} z^{-n-1}$. -/
def fermionField (i : Fin d) : VertexOperator K (FermionFock d K) :=
  PaperLib.Algebra.Vertex.VertexOperator.ofNcoeff (fermionMode d K i) fun v ↦
    ⟨v.support.sup (fun S ↦ S.sup Prod.snd) + 1, fun n hn ↦ by
      rw [← Finsupp.sum_single v, Finsupp.sum, map_sum]
      exact sum_eq_zero fun S hS ↦ fermionMode_single_zero d K i S (v S) <| by
        have := le_sup (f := fun T : Finset (Fin d × ℕ) ↦ T.sup Prod.snd) hS; omega⟩
/-- Mode extraction for `fermionField`. -/
@[simp, grind =] theorem ncoeff_fermionField (i : Fin d) (n : ℤ) :
    (fermionField d K i)[[n]] = fermionMode d K i n :=
  PaperLib.Algebra.Vertex.VertexOperator.ncoeff_ofNcoeff _ _ n
/-- **Order-$1$ super-locality (odd parities $(1, 1)$)** of the free fermion fields. -/
theorem isSuperLocalOfOrder_fermionField (i j : Fin d) :
    VertexOperator.IsSuperLocalOfOrder 1 1 (fermionField d K i) (fermionField d K j) 1 := by
  rw [VertexOperator.isSuperLocalOfOrder_one_one_iff]
  intro m n
  rw [show HasAntidiagonal.antidiagonal 1 = {(1, 0), (0, 1)} by decide, sum_pair (by decide)]
  simp only [Nat.choose_self, Nat.choose_zero_right, one_smul, pow_zero, pow_one, Nat.cast_one,
    Nat.cast_zero, add_zero, ncoeff_fermionField, neg_one_zsmul]
  rw [fermionMode_anticomm, fermionMode_anticomm]
  by_cases h : i = j ∧ m + 1 + n = -1
  · simp only [h, show i = j ∧ m + (n + 1) = -1 from ⟨h.1, by omega⟩]; abel
  · have h' : ¬ (i = j ∧ m + (n + 1) = -1) := fun ⟨h1, h2⟩ ↦ h ⟨h1, by omega⟩
    simp only [h, h', ↓reduceIte]; abel
/-- **Failure of ordinary locality**: `fermionField` is not ordinarily self-local of order $1$. -/
theorem not_isLocalOfOrder_one_fermionField [CharZero K] (i : Fin d) :
    ¬ (fermionField d K i).IsLocalOfOrder (fermionField d K i) 1 := fun hloc ↦ by
  have h := LinearMap.congr_fun (VertexOperator.isLocalOfOrder_iff.mp hloc (-1) (-1)) v₀
  rw [show HasAntidiagonal.antidiagonal 1 = {(1, 0), (0, 1)} by decide, sum_pair (by decide)] at h
  simp only [Nat.choose_self, Nat.choose_zero_right, one_smul, pow_zero, pow_one, Nat.cast_one,
    Nat.cast_zero, add_zero, neg_add_cancel, ncoeff_fermionField, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.zero_apply, mul_apply_eq_comp] at h
  rw [fermionMode_vac_zero d K i (le_refl 0), map_zero, sub_zero,
    fermionMode_swap d K i i 0 (-1), fermionMode_vac_zero d K i (le_refl 0), map_zero,
    sub_zero] at h
  have hs : (-1 : ℤ) • (ψ(i, -1) * ψ(i, 0) - ψ(i, 0) * ψ(i, -1)) =
      ψ(i, 0) * ψ(i, -1) - ψ(i, -1) * ψ(i, 0) := by rw [neg_one_zsmul]; abel
  rw [hs] at h
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, fermionMode_vac_zero d K i (le_refl 0),
    map_zero, sub_zero, fermionMode_swap d K i i 0 (-1), and_self,
    show (0 : ℤ) + -1 = -1 by omega, ↓reduceIte] at h
  rw [← two_smul K] at h
  have hv0 : v₀ ≠ 0 := fun h0 ↦ by have h1 := DFunLike.congr_fun h0 ∅; simp [fermionVacuum] at h1
  exact (smul_eq_zero.mp h).elim two_ne_zero hv0
/-- **Odd non-commutativity**: $\{\psi^i_{(-1)}, \psi^i_{(0)}\} = 1$ with non-commuting modes. -/
theorem fermionMode_neg_one_zero_ne_swap (i : Fin d) :
    fermionMode d K i (-1) * fermionMode d K i 0 +
      fermionMode d K i 0 * fermionMode d K i (-1) = 1 ∧
    fermionMode d K i (-1) * fermionMode d K i 0 ≠
      fermionMode d K i 0 * fermionMode d K i (-1) :=
  ⟨by simpa using fermionMode_anticomm d K i i (-1) 0, fun heq ↦ by
    have h1 := LinearMap.congr_fun heq v₀
    simp only [mul_apply_eq_comp, fermionMode_vac_zero d K i (le_refl 0), map_zero,
      fermionMode_swap d K i i 0 (-1), and_self, show (0 : ℤ) + -1 = -1 by omega, ↓reduceIte,
      sub_zero] at h1
    have hv0 : v₀ ≠ 0 := fun h0 ↦ by
      have h2 := DFunLike.congr_fun h0 ∅; simp [fermionVacuum] at h2
    exact hv0 h1.symm⟩
/-- The $\mathbb{Z}/2\mathbb{Z}$ parity involution on `FermionFock d K`. -/
def fermionParity : FermionFock d K ≃ₗ[K] FermionFock d K :=
  LinearEquiv.ofInvolutive (Finsupp.lsum K fun S ↦ ((-1 : K) ^ S.card) • Finsupp.lsingle S)
    fun v ↦ by
      rw [← Finsupp.sum_single v, Finsupp.sum, map_sum, map_sum]
      exact sum_congr rfl fun _ _ ↦ by simp [← mul_assoc, ← mul_pow]
/-- Every free fermion mode $\psi^i_{(n)}$ anticommutes with `fermionParity`. -/
theorem fermionParity_fermionMode (i : Fin d) (n : ℤ) (v : FermionFock d K) :
    fermionParity d K (fermionMode d K i n v) = -fermionMode d K i n (fermionParity d K v) := by
  have hP (T : Finset (Fin d × ℕ)) (c : K) :
      fermionParity d K sg(T, c) = sg(T, ((-1 : K) ^ T.card) * c) := by
    change (Finsupp.lsum K fun U ↦ ((-1 : K) ^ U.card) • Finsupp.lsingle U) sg(T, c) = _; simp
  exact LinearMap.congr_fun (Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring <| by
    change fermionParity d K (ψ(i, n) sg(S, 1)) = -ψ(i, n) (fermionParity d K sg(S, 1))
    simp only [fermionMode]; split_ifs
    · simp only [fermionAnnihil_single, hP]; split_ifs with hmem
      · simp only [hP, ← Finsupp.single_neg]; congr 1
        rw [← card_erase_add_one hmem, pow_succ]; ring
      · simp
    · simp only [fermionCreate_single, hP]; split_ifs with hmem
      · simp
      · simp only [hP, ← Finsupp.single_neg]; congr 1
        rw [card_insert_of_notMem hmem, pow_succ]; ring :
    (fermionParity d K).toLinearMap ∘ₗ ψ(i, n) = -(ψ(i, n) ∘ₗ (fermionParity d K).toLinearMap)) v
/-- Free fermion conformal vector $\frac{1}{2}\sum_i \psi^i_{(-2)}\psi^i_{(-1)}|0\rangle$. -/
def fermionConformalVec : FermionFock d K :=
  (2 : K)⁻¹ • ∑ i : Fin d, fermionMode d K i (-2) (fermionMode d K i (-1) (fermionVacuum d K))
/-- Normal-ordered bilinear Virasoro mode $L_m$ on `FermionFock d K`. -/
def fermionVirasoroMode (m : ℤ) : Module.End K (FermionFock d K) :=
  Finsupp.lsum K fun S ↦
    (2 : K)⁻¹ • ∑ i : Fin d, ∑ r ∈ range (S.sup Prod.snd + m.natAbs + 3), ((r : K) + (2 : K)⁻¹) •
      ((ψ(i, -(r : ℤ) - 1) * ψ(i, m + r) + ψ(i, m - r - 1) * ψ(i, r)) ∘ₗ Finsupp.lsingle S)
local notation "Lᶠ(" m ")" => fermionVirasoroMode d K m
private lemma fermionVirasoroMode_single (m : ℤ) (S : Finset (Fin d × ℕ)) (c : K) (M : ℕ)
    (hM : ∀ (i : Fin d) (r : ℕ), M ≤ r → ψ(i, r) sg(S, c) = 0 ∧ ψ(i, m + r) sg(S, c) = 0) :
    Lᶠ(m) sg(S, c) = (2 : K)⁻¹ • ∑ i : Fin d, ∑ r ∈ range M, ((r : K) + (2 : K)⁻¹) •
      (ψ(i, -(r : ℤ) - 1) (ψ(i, m + r) sg(S, c)) + ψ(i, m - r - 1) (ψ(i, r) sg(S, c))) := by
  simp only [fermionVirasoroMode, Finsupp.lsum_single, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.add_apply, mul_apply_eq_comp, Finsupp.lsingle_apply]
  congr 1; refine sum_congr rfl fun i _ ↦ Eq.trans
    (sum_subset (range_mono (le_max_left _ M)) fun r _ hr ↦ by
      rw [mem_range, not_lt] at hr; rw [fermionMode_single_zero d K i S c (by omega),
        fermionMode_single_zero d K i S c (by omega), map_zero, map_zero, add_zero, smul_zero])
    (sum_subset (range_mono (le_max_right _ M)) fun r _ hr ↦ by
      rw [mem_range, not_lt] at hr; obtain ⟨h1, h2⟩ := hM i r hr
      rw [h1, h2, map_zero, map_zero, add_zero, smul_zero]).symm
/-- **Free fermion conformal weight operator** $L_0$ on basis occupation subsets $S$. -/
theorem fermionVirasoroMode_zero_single [CharZero K] (S : Finset (Fin d × ℕ)) (c : K) :
    fermionVirasoroMode d K 0 (Finsupp.single S c) =
      (∑ p ∈ S, ((p.2 : K) + (2 : K)⁻¹)) • Finsupp.single S c := by
  let M : ℕ := S.sup Prod.snd + 1
  rw [fermionVirasoroMode_single d K 0 S c M fun i r hr ↦
    ⟨fermionMode_single_zero d K i S c (by omega), fermionMode_single_zero d K i S c (by omega)⟩]
  have hnum (i : Fin d) (r : ℕ) : ψ(i, -(r : ℤ) - 1) (ψ(i, r) sg(S, c)) =
      if (i, r) ∈ S then sg(S, c) else 0 := by
    simp only [fermionMode, Int.natCast_nonneg, ↓reduceIte, show ¬ (0 ≤ -(r : ℤ) - 1) by omega,
      Int.toNat_natCast, show (-(-(r : ℤ) - 1) - 1).toNat = r by omega, fermionAnnihil_single]
    split_ifs with hr
    · simp [fermionCreate_single, insert_erase hr, fermionSign_erase_self, ← mul_assoc,
        fermionSign_sq]
    · simp
  have hin (i : Fin d) : ∑ r ∈ range M, ((r : K) + (2 : K)⁻¹) •
        (ψ(i, -(r : ℤ) - 1) (ψ(i, 0 + r) sg(S, c)) + ψ(i, (0 : ℤ) - r - 1) (ψ(i, r) sg(S, c))) =
      (2 : K) • ∑ r ∈ range M, if (i, r) ∈ S then ((r : K) + (2 : K)⁻¹) • sg(S, c) else 0 := by
    rw [smul_sum]; refine sum_congr rfl fun r _ ↦ ?_
    rw [zero_add, zero_sub, hnum, ← two_smul K, smul_comm]; split_ifs <;> simp
  simp_rw [hin]
  rw [← smul_sum, smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0), one_smul, sum_smul,
    ← sum_product' (s := univ) (t := range M), ← sum_filter]
  congr 1; ext ⟨i, r⟩; simp only [mem_filter, mem_product, mem_univ, true_and, mem_range,
    and_iff_right_iff_imp]; intro hr; have := le_sup (f := Prod.snd) hr; omega
/-- **Free fermion central charge $c = d / 2$**: $L_{-2}|0\rangle = \omega_{\mathrm{ferm}}$,
$L_0\omega_{\mathrm{ferm}} = 2\omega_{\mathrm{ferm}}$, $L_2\omega_{\mathrm{ferm}} =
\frac{d/2}{2}|0\rangle$. -/
theorem fermionVirasoroMode_centralCharge [CharZero K] :
    fermionVirasoroMode d K (-2) (fermionVacuum d K) = fermionConformalVec d K ∧
    fermionVirasoroMode d K 0 (fermionConformalVec d K) = (2 : K) • fermionConformalVec d K ∧
    fermionVirasoroMode d K 2 (fermionConformalVec d K) =
      (((d : K) / 2) / 2) • fermionVacuum d K := by
  let u (i : Fin d) := ψ(i, -2) (ψ(i, -1) v₀)
  have hact (i j : Fin d) (r : ℤ) (hr : 0 ≤ r) : ψ(j, r) (u i) =
      (if j = i ∧ r = 1 then ψ(i, -1) v₀ else 0) -
        (if j = i ∧ r = 0 then ψ(i, -2) v₀ else 0) := by
    dsimp only [u]; rw [fermionMode_swap d K j i r (-2), fermionMode_swap d K j i r (-1),
      fermionMode_vac_zero d K j hr, map_zero, sub_zero, apply_ite (ψ(i, -2)), map_zero]
    congr 1 <;> (congr 1; exact propext ⟨fun ⟨h, _⟩ ↦ ⟨h, by omega⟩, fun ⟨h, _⟩ ↦ ⟨h, by omega⟩⟩)
  have hkill (i j : Fin d) {r : ℤ} (hr : 2 ≤ r) : ψ(j, r) (u i) = 0 := by
    rw [hact i j r (by omega)]; simp [show r ≠ 1 by omega, show r ≠ 0 by omega]
  have hstate (i : Fin d) : u i = sg({(i, 1), (i, 0)}, -1) := by
    have hlt : fermionKey d (i, 0) < fermionKey d (i, 1) := by
      have := Fin.pos i; dsimp [fermionKey]; omega
    simp [u, fermionMode, fermionVacuum, fermionCreate_single, fermionSign, filter_singleton, hlt]
  refine ⟨?_, ?_, ?_⟩
  · rw [fermionVacuum, fermionVirasoroMode_single d K (-2) ∅ 1 2 fun i r _ ↦
        ⟨fermionMode_vac_zero d K i (Int.natCast_nonneg r),
          fermionMode_vac_zero d K i (by omega)⟩, ← fermionVacuum, fermionConformalVec]
    congr 1; refine sum_congr rfl fun i _ ↦ ?_; rw [sum_range_succ, sum_range_one]
    have hsw : ψ(i, -1) (ψ(i, -2) v₀) = -u i := by
      rw [fermionMode_swap d K i i (-1) (-2), ite_eq_right_iff.mpr fun _ ↦ by omega, zero_sub]
    simp only [Nat.cast_zero, Nat.cast_one, fermionMode_vac_zero d K i (le_refl 0),
      fermionMode_vac_zero d K i (by omega : (0 : ℤ) ≤ 1), map_zero, add_zero,
      show -(0 : ℤ) - 1 = -1 by omega, show (-2 : ℤ) + 0 = -2 by omega,
      show -(1 : ℤ) - 1 = -2 by omega, show (-2 : ℤ) + 1 = -1 by omega, hsw, smul_neg, ← neg_smul]
    change (-(0 + (2 : K)⁻¹)) • u i + (1 + (2 : K)⁻¹) • u i = u i
    rw [← add_smul, show -(0 + (2 : K)⁻¹) + (1 + (2 : K)⁻¹) = 1 by ring, one_smul]
  · rw [fermionConformalVec, map_smul, map_sum, smul_comm (2 : K) (2 : K)⁻¹]; congr 1
    rw [smul_sum]; refine sum_congr rfl fun i _ ↦ ?_
    rw [show ψ(i, -2) (ψ(i, -1) v₀) = u i from rfl, hstate i, fermionVirasoroMode_zero_single,
      sum_pair (by intro h; cases (Prod.mk.inj h).2)]; congr 1; norm_num
  · rw [fermionConformalVec, map_smul, map_sum]
    have hterm_i (i : Fin d) : Lᶠ(2) (u i) = (2 : K)⁻¹ • v₀ := by
      rw [hstate i, fermionVirasoroMode_single d K 2 {(i, 1), (i, 0)} (-1) 2 fun j r hr ↦ by
        rw [← hstate i]; exact ⟨hkill i j (by omega), hkill i j (by omega)⟩]
      simp_rw [← hstate i]
      have hin (j : Fin d) : ∑ r ∈ range 2, ((r : K) + (2 : K)⁻¹) •
            (ψ(j, -(r : ℤ) - 1) (ψ(j, 2 + r) (u i)) + ψ(j, 2 - r - 1) (ψ(j, r) (u i))) =
          if j = i then v₀ else 0 := by
        rw [sum_range_succ, sum_range_one, hkill i j (r := 2 + (0 : ℕ)) (by omega),
          hkill i j (r := 2 + (1 : ℕ)) (by omega)]; by_cases hji : j = i
        · subst hji; simp only [↓reduceIte, map_zero, zero_add, Nat.cast_zero, Nat.cast_one,
            sub_zero, show (2 : ℤ) - 1 = 1 by omega, show (1 : ℤ) - 1 = 0 by omega,
            hact j j 0 (le_refl 0), hact j j 1 (by omega), and_self, one_ne_zero, zero_ne_one,
            and_false, zero_sub, map_neg, fermionMode_swap d K j j 1 (-2),
            fermionMode_swap d K j j 0 (-1), fermionMode_vac_zero d K j (le_refl 0),
            fermionMode_vac_zero d K j (by omega : (0 : ℤ) ≤ 1), show (1 : ℤ) + -2 = -1 by omega,
            show (0 : ℤ) + -1 = -1 by omega, smul_neg, ← neg_smul, ← add_smul]
          rw [show -(2 : K)⁻¹ + (1 + (2 : K)⁻¹) = 1 by ring, one_smul]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji]
          simp only [Nat.cast_zero, Nat.cast_one, hact i j 0 (le_refl 0), hact i j 1 (by omega),
            hji, false_and, ↓reduceIte, sub_self, map_zero, add_zero, smul_zero]
      rw [sum_congr rfl fun j _ ↦ hin j, sum_ite_eq' univ i,
        ite_eq_left_iff.mpr fun h ↦ absurd (mem_univ i) h]
    simp_rw [show ∀ i, ψ(i, -2) (ψ(i, -1) v₀) = u i from fun _ ↦ rfl, hterm_i]
    rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K, smul_smul, smul_smul]
    congr 1; ring
end FreeFermion
end FreeFermion
namespace VertexOperatorAlgebra
section LatticeVOASpace
open PaperLib.EllipticBoson
variable {L : Type*} [AddCommGroup L]
/-- Half-squared-norm $Q(\alpha) = \lfloor B(\alpha, \alpha)/2 \rfloor$ for $B \ge 0$. -/
def latticeHalfNorm (B : L →+ L →+ ℤ) (hNonneg : ∀ α : L, 0 ≤ B α α) (α : L) : ℕ :=
  (⟨B α α / 2, Int.ediv_nonneg (hNonneg α) (by decide)⟩ : {n : ℤ // 0 ≤ n}).1.toNat
/-- Exact cast of `latticeHalfNorm` to `ℤ` without truncation. -/
@[simp, grind =] theorem coe_latticeHalfNorm {B : L →+ L →+ ℤ} (hNonneg : ∀ α : L, 0 ≤ B α α)
    (α : L) : (latticeHalfNorm B hNonneg α : ℤ) = B α α / 2 :=
  Int.toNat_of_nonneg (Int.ediv_nonneg (hNonneg α) (by decide))
/-- For an even positive semidefinite bilinear form, $2 Q(\alpha) = B(\alpha, \alpha)$. -/
theorem two_mul_latticeHalfNorm {B : L →+ L →+ ℤ} (hEven : ∀ α : L, Even (B α α))
    (hNonneg : ∀ α : L, 0 ≤ B α α) (α : L) : 2 * (latticeHalfNorm B hNonneg α : ℤ) = B α α := by
  obtain ⟨k, hk⟩ := hEven α
  rw [coe_latticeHalfNorm, hk, ← two_mul, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
variable (d : ℕ) (B : L →+ L →+ ℤ) (hNonneg : ∀ α : L, 0 ≤ B α α) (ε : L → L → ℂˣ)
  [IsLatticeCocycle ε]
local notation "Q(" α ")" => latticeHalfNorm B hNonneg α
local notation "eL(" α ")" => latticeGen (𝕜 := ℂ) ε α
/-- The **lattice VOA state space** $V_L = M(1) \otimes \mathbb{C}_\varepsilon[L]$. -/
abbrev LatticeVOASpace : Type _ := MultiFock (Fin d) ℂ ⊗[ℂ] TwistedLatticeAlg ℂ L ε
/-- Lattice momentum-norm endomorphism $e^\alpha \mapsto Q(\alpha) e^\alpha$. -/
def latticeNormOp : Module.End ℂ (TwistedLatticeAlg ℂ L ε) :=
  (TauCeti.TwistedMonoidAlgebra.basis ℂ (Multiplicative L)
    (latticeCocycleToFactorSet ε)).constr ℂ fun g ↦
      (Q(Multiplicative.toAdd g) : ℂ) • eL(Multiplicative.toAdd g)
/-- Action of `latticeNormOp` on each twisted lattice generator $e^\alpha$. -/
@[simp, grind =] theorem latticeNormOp_latticeGen (α : L) :
    latticeNormOp B hNonneg ε (latticeGen (𝕜 := ℂ) ε α) =
      (latticeHalfNorm B hNonneg α : ℂ) • latticeGen (𝕜 := ℂ) ε α := by
  rw [latticeNormOp, latticeGen_def, ← TauCeti.TwistedMonoidAlgebra.basis_apply ℂ (Multiplicative L)
    (latticeCocycleToFactorSet ε) (Multiplicative.ofAdd α), Module.Basis.constr_basis,
    latticeGen_def, TauCeti.TwistedMonoidAlgebra.basis_apply]; rfl
/-- Conformal weight operator $L_0 = D_{\mathrm{Fock}} \otimes 1 + 1 \otimes Q$. -/
def latticeL0 : Module.End ℂ (LatticeVOASpace d ε) :=
  TensorProduct.map (degOp (ι := Fin d) (𝕜 := ℂ)) LinearMap.id +
    TensorProduct.map LinearMap.id (latticeNormOp B hNonneg ε)
/-- Action of `latticeL0` on homogeneous pure tensors $v \otimes e^\alpha$. -/
theorem latticeL0_tmul {m : ℕ} {v : MultiFock (Fin d) ℂ} (hv : v ∈ multiFockDeg (Fin d) ℂ m)
    (α : L) : latticeL0 d B hNonneg ε (v ⊗ₜ[ℂ] latticeGen (𝕜 := ℂ) ε α) =
      ((m + latticeHalfNorm B hNonneg α : ℕ) : ℂ) • (v ⊗ₜ[ℂ] latticeGen (𝕜 := ℂ) ε α) := by
  simp only [latticeL0, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    degOp_apply_of_mem_multiFockDeg hv, latticeNormOp_latticeGen, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, Nat.cast_add, add_smul]
/-- The **weight-$n$ subspace** of `LatticeVOASpace d ε`. -/
def latticeWeight (n : ℤ) : Submodule ℂ (LatticeVOASpace d ε) :=
  if 0 ≤ n then ⨆ (α : {α : L // Q(α) ≤ n.toNat}),
    (multiFockDeg (Fin d) ℂ (n.toNat - Q(α.1))).map ((TensorProduct.mk ℂ _ _).flip eL(α.1)) else ⊥
/-- Negative weight spaces of `LatticeVOASpace` vanish. -/
@[simp, grind =] theorem latticeWeight_of_neg {n : ℤ} (hn : n < 0) :
    latticeWeight d B hNonneg ε n = ⊥ := by simp [latticeWeight, not_le.mpr hn]
/-- On `latticeWeight d B hNonneg ε n`, `latticeL0` acts by $(n : \mathbb{C})$. -/
theorem latticeL0_apply_of_mem_latticeWeight {n : ℤ} {x : LatticeVOASpace d ε}
    (hx : x ∈ latticeWeight d B hNonneg ε n) : latticeL0 d B hNonneg ε x = (n : ℂ) • x := by
  by_cases hn : 0 ≤ n
  · rw [latticeWeight, ite_eq_left_iff.mpr fun h ↦ absurd hn h] at hx
    have hle : (⨆ α : {α : L // Q(α) ≤ n.toNat}, (multiFockDeg (Fin d) ℂ (n.toNat - Q(α.1))).map
          ((TensorProduct.mk ℂ (MultiFock (Fin d) ℂ) (TwistedLatticeAlg ℂ L ε)).flip eL(α.1))) ≤
        @Module.End.eigenspace ℂ (LatticeVOASpace d ε) _ _ _ (latticeL0 d B hNonneg ε) (n : ℂ) :=
      iSup_le fun α ↦ Submodule.map_le_iff_le_comap.mpr fun v hv ↦ by
        rw [Submodule.mem_comap, Module.End.mem_eigenspace_iff]
        change latticeL0 d B hNonneg ε (v ⊗ₜ[ℂ] eL(α.1)) = (n : ℂ) • (v ⊗ₜ[ℂ] eL(α.1))
        rw [latticeL0_tmul d B hNonneg ε hv α.1, Nat.sub_add_cancel α.2, ← Int.cast_natCast,
          Int.toNat_of_nonneg hn]
    exact Module.End.mem_eigenspace_iff.mp (hle hx)
  · simp [(Submodule.mem_bot ℂ).mp (latticeWeight_of_neg d B hNonneg ε (not_le.mp hn) ▸ hx)]
/-- `LatticeVOASpace d ε` is the internal direct sum of `latticeWeight d B hNonneg ε n`. -/
theorem isInternal_latticeWeight : DirectSum.IsInternal (latticeWeight d B hNonneg ε) := by
  let Bε := TauCeti.TwistedMonoidAlgebra.basis ℂ (Multiplicative L) (latticeCocycleToFactorSet ε)
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨((latticeL0 d B hNonneg ε).eigenspaces_iSupIndep.comp (Int.cast_injective (α := ℂ))).mono
      fun _ _ hx ↦ Module.End.mem_eigenspace_iff.mpr
        (latticeL0_apply_of_mem_latticeWeight d B hNonneg ε hx),
    eq_top_iff.mpr fun (x : LatticeVOASpace d ε) _ ↦ ?_⟩
  refine TensorProduct.inductionOn x (fun v w ↦ ?_) (fun _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2)
  rw [← Finsupp.sum_single v, Finsupp.sum, TensorProduct.sum_tmul]
  refine Submodule.sum_mem _ fun β _ ↦ ?_
  rw [← Bε.linearCombination_repr w, Finsupp.linearCombination_apply, Finsupp.sum,
    TensorProduct.tmul_sum]
  refine Submodule.sum_mem _ fun g _ ↦ by
    rw [TensorProduct.tmul_smul]; refine Submodule.smul_mem _ _ ?_
    let α : L := Multiplicative.toAdd g; let n : ℕ := fockDeg β + Q(α)
    refine Submodule.mem_iSup_of_mem (n : ℤ) ?_
    rw [latticeWeight, ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg n) h]
    exact Submodule.mem_iSup_of_mem ⟨α, by rw [Int.toNat_natCast]; exact Nat.le_add_left _ _⟩
      ⟨Finsupp.single β (v β), single_mem_multiFockDeg
        (show fockDeg β = ((n : ℤ).toNat - Q(α)) by rw [Int.toNat_natCast]; omega) (v β),
        by simp [α, Bε, latticeGen_def, TauCeti.TwistedMonoidAlgebra.basis_apply]⟩
/-- Every weight space `latticeWeight d B hNonneg ε n` is finite-dimensional for finite shells. -/
theorem finite_latticeWeight (hTheta : ∀ m : ℕ, {α : L | latticeHalfNorm B hNonneg α ≤ m}.Finite)
    (n : ℤ) : Module.Finite ℂ (latticeWeight d B hNonneg ε n) := by
  by_cases hn : 0 ≤ n
  · rw [latticeWeight, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    have : Finite {α : L // Q(α) ≤ n.toNat} := (hTheta n.toNat).to_subtype
    exact Module.Finite.iff_fg.mpr (Submodule.fg_iSup _ fun _ ↦
      (Module.Finite.iff_fg.mp (instModuleFiniteMultiFockDeg (ι := Fin d) (𝕜 := ℂ) _)).map _)
  · rw [latticeWeight_of_neg d B hNonneg ε (not_le.mp hn)]
    exact Module.Finite.iff_fg.mpr Submodule.fg_bot
/-- When $B$ is even and positive-definite, `latticeWeight d B hNonneg ε 0` is 1-dimensional. -/
theorem finrank_latticeWeight_zero (hEven : ∀ α : L, Even (B α α))
    (hPos : ∀ α : L, α ≠ 0 → 0 < B α α) : Module.finrank ℂ (latticeWeight d B hNonneg ε 0) = 1 := by
  let Bε := TauCeti.TwistedMonoidAlgebra.basis ℂ (Multiplicative L) (latticeCocycleToFactorSet ε)
  have hzero (α : L) : Q(α) ≤ 0 ↔ α = 0 := ⟨fun hle ↦ by
    by_contra hne; have h2 := two_mul_latticeHalfNorm hEven hNonneg α; linarith [hPos α hne],
    fun h ↦ by subst h; simp [latticeHalfNorm]⟩
  have hw0 : latticeWeight d B hNonneg ε 0 = Submodule.span ℂ {vacuum (Fin d) ℂ ⊗ₜ[ℂ] eL(0)} := by
    rw [latticeWeight, ite_eq_left_iff.mpr fun h ↦ absurd (le_refl (0 : ℤ)) h]
    refine le_antisymm (iSup_le fun ⟨α, hα⟩ ↦ Submodule.map_le_iff_le_comap.mpr fun v hv ↦ ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.mem_iSup_of_mem
        ⟨0, by simp [latticeHalfNorm]⟩
        ⟨vacuum (Fin d) ℂ, single_mem_multiFockDeg (by simp) 1, rfl⟩)))
    obtain rfl : α = 0 := (hzero α).mp hα
    have hv0 : v = v 0 • vacuum (Fin d) ℂ := by
      ext β; by_cases hβ : β = 0
      · subst hβ; simp [vacuum_apply_zero]
      · simp only [Finsupp.coe_smul, Pi.smul_apply, vacuum_apply_of_ne hβ, smul_zero]
        by_contra hne; exact fockDeg_eq_zero_iff.not.mpr hβ <| by
          simpa [latticeHalfNorm] using mem_multiFockDeg_iff.mp hv β hne
    rw [Submodule.mem_comap]; dsimp only [LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [hv0, ← TensorProduct.smul_tmul']; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hne : vacuum (Fin d) ℂ ⊗ₜ[ℂ] eL(0) ≠ 0 := fun h0 ↦ by
    have hval := congrArg (LinearMap.mul' ℂ ℂ ∘ₗ
      TensorProduct.map (Finsupp.lapply (M := ℂ) 0) (Bε.coord (Multiplicative.ofAdd 0))) h0
    have h2 : Bε.coord (Multiplicative.ofAdd 0) eL(0) = 1 := by
      rw [latticeGen_def, ← TauCeti.TwistedMonoidAlgebra.basis_apply ℂ (Multiplicative L)
        (latticeCocycleToFactorSet ε) (Multiplicative.ofAdd 0)]
      change (Bε.repr (Bε (Multiplicative.ofAdd 0))) (Multiplicative.ofAdd 0) = 1
      rw [Bε.repr_self, Finsupp.single_eq_same]
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
      Finsupp.lapply_apply, vacuum_apply_zero, h2, mul_one, map_zero, one_ne_zero] at hval
  rw [hw0, finrank_span_singleton hne]
end LatticeVOASpace
section HolomorphicC24Bridge
/-- Canonical bridge from any holomorphic $c = 24$ VOA to `VertexOperatorAlgebra ℂ`. -/
def ofHolomorphicC24 (H : HolomorphicC24VOA) :
    VertexOperatorAlgebra ℂ H where
  va := H.va; conformalVec := H.ω; centralCharge := 24; weight := H.wt
  isConformal := H.isHolomorphic.isCFTTypeVOA.isConformalVector
  isGradingRestricted := H.isHolomorphic.isCFTTypeVOA.isGradingRestricted
/-- The central charge of `ofHolomorphicC24 H` is $24$. -/
@[simp, grind =] theorem ofHolomorphicC24_centralCharge
    (H : HolomorphicC24VOA) :
    (ofHolomorphicC24 H).centralCharge = 24 := by rw [ofHolomorphicC24]
/-- Every `ofHolomorphicC24 H` is of CFT type and simple, with trivial maximal graded ideal. -/
theorem ofHolomorphicC24_isCFTType_and_simple (H : HolomorphicC24VOA) :
    (ofHolomorphicC24 H).IsCFTType ∧ (ofHolomorphicC24 H).va.IsSimple ∧
    (ofHolomorphicC24 H).maximalProperGradedIdeal = ⊥ :=
  have hCFT : (ofHolomorphicC24 H).IsCFTType := H.isHolomorphic.isCFTTypeVOA
  have hmax := (ofHolomorphicC24 H).isGradedVertexIdeal_maximalProperGradedIdeal hCFT
  ⟨hCFT, H.isHolomorphic.isSimple,
    (H.isHolomorphic.isSimple.eq_bot_or_eq_top hmax.1.1).resolve_right hmax.2⟩
end HolomorphicC24Bridge
end VertexOperatorAlgebra
