module

public import PaperLib.Algebra.CharP.Two
public import PaperLib.Topology.VectorBundle.Equivariant
public import Mathlib.Topology.LocallyConstant.Basic

import TauCeti.Topology.LocallyConstant.Preconnected

/-!
# Linear Involution Trace Formulas and Locally Constant Eigenbundles

Whenever `2` is invertible in a commutative ring `R`, a linear involution `τ : Module.End R M`
(`τ ^ 2 = 1`) splits `M` into `τ.eigenspace 1` and `τ.eigenspace (-1)` via `Module.End.evenProj τ`
and `Module.End.oddProj τ`. This module establishes rank additivity and trace-difference formulas
for linear involutions (together with a sharpness witness on `ℚ × ℚ` for linear-independence rank
without rank-nullity), local constancy equivalence and characteristic-zero trace recovery for
eigenbundle dimensions, global constancy over preconnected and irreducible spaces and subsets,
specialization to `Γ`-equivariant fiber families over fixed-point loci `B^τ`, and a disconnected
sign-jump witness on `Bool`.

## Main declarations

* `Module.End.involutionEigenspaceProdEquiv`, `Module.End.conj_involutionEigenspaceProdEquiv`:
  `R`-linear splitting `M ≃ₗ[R] ↥(τ.eigenspace 1) × ↥(τ.eigenspace (-1))` conjugating `τ` to
  `id × (-id)`.
* `Module.End.rank_eigenspace_one_add_neg_one`, `Module.End.finrank_eigenspace_one_add_neg_one`,
  `Module.End.trace_eq_finrank_eigenspace_one_sub_neg_one_of_free`,
  `Module.End.trace_eq_finrank_eigenspace_one_sub_neg_one`,
  `Module.End.prodRatFlipInvolution`, `Module.End.ratProdFlipInvolution`: rank additivity,
  trace-difference formulas, non-domain cardinal-rank sharpness witness, and active field witness
  on `ℚ × ℚ`.
* `Bundle.isLocallyConstant_finrank_eigenspace_one_iff_neg_one`, `Bundle.isLocallyConstant_trace`,
  `Bundle.isLocallyConstant_finrank_eigenspace_one_of_trace`,
  `Bundle.isLocallyConstant_finrank_eigenspace_neg_one_of_trace`: local constancy equivalence and
  characteristic-zero recovery of `±1`-eigenspace ranks from total rank and trace.
* `Bundle.finrank_eigenspace_neg_one_eq_on_isPreconnected`, `Bundle.trace_eq_on_isPreconnected`,
  `Bundle.IsEquivariantFiberFamily.finrank_eigenspace_one_fiberEnd_eq_on_fixedPoints`,
  `Bundle.IsEquivariantFiberFamily.finrank_eigenspace_neg_one_fiberEnd_eq_on_fixedPoints`,
  `Bundle.IsEquivariantFiberFamily.trace_fiberEnd_eq_on_fixedPoints`,
  `Bundle.boolSignInvolution`: constancy on preconnected sets and fixed-point loci, contrasted with
  disconnected sign jumps on `Bool`.
-/

@[expose] public section

open Filter Set Topology

namespace Module.End

section EigenspaceKer

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The `+1`-eigenspace `τ.eigenspace 1` coincides with `LinearMap.ker (τ - 1)`. -/
theorem eigenspace_one_eq_ker_sub_one (τ : Module.End R M) :
    τ.eigenspace 1 = LinearMap.ker (τ - 1) := by rw [eigenspace_def, one_smul]

/-- The `-1`-eigenspace `τ.eigenspace (-1)` coincides with `LinearMap.ker (τ + 1)`. -/
theorem eigenspace_neg_one_eq_ker_add_one (τ : Module.End R M) :
    τ.eigenspace (-1) = LinearMap.ker (τ + 1) := by
  rw [eigenspace_def, neg_one_smul, sub_neg_eq_add]

private lemma mem_eigenspace_one_iff {τ : Module.End R M} {m : M} :
    m ∈ τ.eigenspace 1 ↔ τ m = m := by rw [mem_eigenspace_iff, one_smul]

private lemma mem_eigenspace_neg_one_iff {τ : Module.End R M} {m : M} :
    m ∈ τ.eigenspace (-1) ↔ τ m = -m := by rw [mem_eigenspace_iff, neg_one_smul]

end EigenspaceKer

section InvolutionSplitting

universe u v

variable {R : Type u} {M : Type v} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]
  {τ : Module.End R M}

/-- Explicit `R`-linear splitting `M ≃ₗ[R] ↥(τ.eigenspace 1) × ↥(τ.eigenspace (-1))` for `τ ^ 2 = 1`
when `2` is invertible in `R`. -/
def involutionEigenspaceProdEquiv (hτ : τ ^ 2 = 1) :
    M ≃ₗ[R] ↥(τ.eigenspace 1) × ↥(τ.eigenspace (-1)) where
  toFun m := (⟨evenProj τ m, (eigenspace_one_eq_ker_sub_one τ) ▸ evenProj_mem_ker_sub_one hτ m⟩,
    ⟨oddProj τ m, (eigenspace_neg_one_eq_ker_add_one τ) ▸ oddProj_mem_ker_add_one hτ m⟩)
  map_add' x y := by ext <;> simp only [Prod.mk_add_mk, Submodule.coe_add, map_add]
  map_smul' r x := by
    ext <;> simp only [Prod.smul_mk, Submodule.coe_smul_of_tower, map_smul, RingHom.id_apply]
  invFun p := (p.1 : M) + (p.2 : M)
  left_inv m := evenProj_add_oddProj_apply τ m
  right_inv := by
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have h := (involutionEigenspaceEquiv hτ).right_inv
      (⟨u, (eigenspace_one_eq_ker_sub_one τ) ▸ hu⟩,
        ⟨v, (eigenspace_neg_one_eq_ker_add_one τ) ▸ hv⟩)
    exact Prod.ext (Subtype.ext (congrArg (fun q ↦ (q.1 : M)) h))
      (Subtype.ext (congrArg (fun q ↦ (q.2 : M)) h))

/-- Definitional formula for `Module.End.involutionEigenspaceProdEquiv`. -/
theorem involutionEigenspaceProdEquiv_def (hτ : τ ^ 2 = 1) (m : M) :
    involutionEigenspaceProdEquiv hτ m =
      (⟨evenProj τ m, (eigenspace_one_eq_ker_sub_one τ) ▸ evenProj_mem_ker_sub_one hτ m⟩,
        ⟨oddProj τ m, (eigenspace_neg_one_eq_ker_add_one τ) ▸ oddProj_mem_ker_add_one hτ m⟩) := rfl

/-- First component of `Module.End.involutionEigenspaceProdEquiv` in `M` equals `evenProj τ m`. -/
@[simp, grind =] theorem coe_fst_involutionEigenspaceProdEquiv (hτ : τ ^ 2 = 1) (m : M) :
    ((involutionEigenspaceProdEquiv hτ m).1 : M) = evenProj τ m := rfl

/-- Second component of `Module.End.involutionEigenspaceProdEquiv` in `M` equals `oddProj τ m`. -/
@[simp, grind =] theorem coe_snd_involutionEigenspaceProdEquiv (hτ : τ ^ 2 = 1) (m : M) :
    ((involutionEigenspaceProdEquiv hτ m).2 : M) = oddProj τ m := rfl

/-- Inverse of `Module.End.involutionEigenspaceProdEquiv`, adding the `±1`-eigenspace components. -/
@[simp, grind =] theorem involutionEigenspaceProdEquiv_symm_apply (hτ : τ ^ 2 = 1)
    (p : ↥(τ.eigenspace 1) × ↥(τ.eigenspace (-1))) :
    (involutionEigenspaceProdEquiv hτ).symm p = (p.1 : M) + (p.2 : M) := rfl

/-- Conjugating `τ` (`τ ^ 2 = 1`) by `involutionEigenspaceProdEquiv hτ` yields `id × (-id)`. -/
theorem conj_involutionEigenspaceProdEquiv (hτ : τ ^ 2 = 1) :
    (involutionEigenspaceProdEquiv hτ).conj τ = LinearMap.prodMap LinearMap.id (-LinearMap.id) := by
  refine LinearMap.ext fun p ↦ (involutionEigenspaceProdEquiv hτ).symm.injective ?_
  rcases p with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, involutionEigenspaceProdEquiv_symm_apply,
    map_add, mem_eigenspace_one_iff.mp hu, mem_eigenspace_neg_one_iff.mp hv]
  rfl

/-- Over nontrivial `R` with `2` invertible, `rank E_1(τ) + rank E_{-1}(τ) ≤ rank M`. -/
theorem rank_eigenspace_one_add_neg_one_le [Nontrivial R] (hτ : τ ^ 2 = 1) :
    Module.rank R (τ.eigenspace 1) + Module.rank R (τ.eigenspace (-1)) ≤ Module.rank R M :=
  (rank_add_rank_le_rank_prod R (τ.eigenspace 1)).trans_eq
    (involutionEigenspaceProdEquiv hτ).symm.rank_eq

/-- Under `HasRankNullity` (domains and fields) with `2` invertible, cardinal eigenspace ranks sum
to `Module.rank R M`. -/
theorem rank_eigenspace_one_add_neg_one [HasRankNullity.{v} R] (hτ : τ ^ 2 = 1) :
    Module.rank R (τ.eigenspace 1) + Module.rank R (τ.eigenspace (-1)) = Module.rank R M := by
  have hc : IsCompl (τ.eigenspace 1) (τ.eigenspace (-1)) := by
    rw [eigenspace_one_eq_ker_sub_one, eigenspace_neg_one_eq_ker_add_one]
    exact isCompl_ker_sub_one_ker_add_one hτ
  have h := Submodule.rank_sup_add_rank_inf_eq (τ.eigenspace 1) (τ.eigenspace (-1))
  rw [hc.sup_eq_top, hc.inf_eq_bot, rank_top, rank_bot, add_zero] at h
  exact h.symm

/-- Over nontrivial `R` with `2` invertible, free `±1`-eigenspaces have cardinal ranks summing to
`Module.rank R M`. -/
theorem rank_eigenspace_one_add_neg_one_of_free [Nontrivial R] (hτ : τ ^ 2 = 1)
    [Module.Free R ↥(τ.eigenspace 1)] [Module.Free R ↥(τ.eigenspace (-1))] :
    Module.rank R (τ.eigenspace 1) + Module.rank R (τ.eigenspace (-1)) = Module.rank R M := by
  rw [← rank_prod', (involutionEigenspaceProdEquiv hτ).rank_eq]

end InvolutionSplitting

section FreeFiniteInvolution

variable {R M : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]
  {τ : Module.End R M}

/-- Freeness of `M` when `2` is invertible, `τ ^ 2 = 1`, and both `±1`-eigenspaces are free. -/
theorem free_of_free_eigenspace_of_sq_eq_one (hτ : τ ^ 2 = 1)
    [Module.Free R ↥(τ.eigenspace 1)] [Module.Free R ↥(τ.eigenspace (-1))] : Module.Free R M :=
  Module.Free.of_equiv (involutionEigenspaceProdEquiv hτ).symm

/-- Finite generation of `M` when `2` is invertible, `τ ^ 2 = 1`, and `±1`-eigenspaces are finite.
-/
theorem finite_of_finite_eigenspace_of_sq_eq_one (hτ : τ ^ 2 = 1)
    [Module.Finite R ↥(τ.eigenspace 1)] [Module.Finite R ↥(τ.eigenspace (-1))] :
    Module.Finite R M := Module.Finite.equiv (involutionEigenspaceProdEquiv hτ).symm

/-- Trace formula `tr_R(τ) = finrank E_1(τ) - finrank E_{-1}(τ)` for finite free eigenspaces. -/
theorem trace_eq_finrank_eigenspace_one_sub_neg_one_of_free (hτ : τ ^ 2 = 1)
    [Module.Free R ↥(τ.eigenspace 1)] [Module.Finite R ↥(τ.eigenspace 1)]
    [Module.Free R ↥(τ.eigenspace (-1))] [Module.Finite R ↥(τ.eigenspace (-1))] :
    LinearMap.trace R M τ =
      (Module.finrank R (τ.eigenspace 1) : R) - (Module.finrank R (τ.eigenspace (-1)) : R) := by
  rw [← LinearMap.trace_conj' τ (involutionEigenspaceProdEquiv hτ),
    conj_involutionEigenspaceProdEquiv hτ, LinearMap.trace_prodMap', LinearMap.trace_id,
    map_neg, LinearMap.trace_id, sub_eq_add_neg]

variable [Nontrivial R]

/-- Finite-rank additivity for an involution `τ` when both `±1`-eigenspaces are finite and free. -/
theorem finrank_eigenspace_one_add_neg_one_of_free (hτ : τ ^ 2 = 1)
    [Module.Free R ↥(τ.eigenspace 1)] [Module.Finite R ↥(τ.eigenspace 1)]
    [Module.Free R ↥(τ.eigenspace (-1))] [Module.Finite R ↥(τ.eigenspace (-1))] :
    Module.finrank R (τ.eigenspace 1) + Module.finrank R (τ.eigenspace (-1)) =
      Module.finrank R M := by
  rw [← Module.finrank_prod, (involutionEigenspaceProdEquiv hτ).finrank_eq]

/-- Subtraction formula `finrank E_{-1}(τ) = finrank M - finrank E_1(τ)` for finite free
eigenspaces. -/
theorem finrank_eigenspace_neg_one_eq_sub_of_free (hτ : τ ^ 2 = 1)
    [Module.Free R ↥(τ.eigenspace 1)] [Module.Finite R ↥(τ.eigenspace 1)]
    [Module.Free R ↥(τ.eigenspace (-1))] [Module.Finite R ↥(τ.eigenspace (-1))] :
    Module.finrank R (τ.eigenspace (-1)) =
      Module.finrank R M - Module.finrank R (τ.eigenspace 1) := by
  rw [← finrank_eigenspace_one_add_neg_one_of_free hτ, Nat.add_sub_cancel_left]

end FreeFiniteInvolution

section FieldInvolution

variable {k M : Type*} [Field k] [NeZero (2 : k)] [AddCommGroup M] [Module k M] [Module.Finite k M]
  {τ : Module.End k M}

/-- Over a field `k` with `(2 : k) ≠ 0`, `finrank E_1(τ) + finrank E_{-1}(τ) = finrank k M`. -/
theorem finrank_eigenspace_one_add_neg_one (hτ : τ ^ 2 = 1) :
    Module.finrank k (τ.eigenspace 1) + Module.finrank k (τ.eigenspace (-1)) =
      Module.finrank k M := by
  let : Invertible (2 : k) := invertibleOfNonzero (NeZero.ne (2 : k))
  exact finrank_eigenspace_one_add_neg_one_of_free hτ

/-- Over a field `k` with `(2 : k) ≠ 0`, `finrank E_{-1}(τ) = finrank k M - finrank E_1(τ)`. -/
theorem finrank_eigenspace_neg_one_eq_sub (hτ : τ ^ 2 = 1) :
    Module.finrank k (τ.eigenspace (-1)) = Module.finrank k M - Module.finrank k (τ.eigenspace 1) :=
  by rw [← finrank_eigenspace_one_add_neg_one hτ, Nat.add_sub_cancel_left]

/-- Over a field `k` with `(2 : k) ≠ 0`, `finrank E_1(τ) = finrank k M - finrank E_{-1}(τ)`. -/
theorem finrank_eigenspace_one_eq_sub (hτ : τ ^ 2 = 1) :
    Module.finrank k (τ.eigenspace 1) =
      Module.finrank k M - Module.finrank k (τ.eigenspace (-1)) := by
  rw [← finrank_eigenspace_one_add_neg_one hτ, Nat.add_sub_cancel_right]

/-- Over a field `k` with `(2 : k) ≠ 0`, `tr_k(τ) = (finrank E_1(τ) : k) - (finrank E_{-1}(τ) : k)`.
-/
theorem trace_eq_finrank_eigenspace_one_sub_neg_one (hτ : τ ^ 2 = 1) :
    LinearMap.trace k M τ =
      (Module.finrank k (τ.eigenspace 1) : k) - (Module.finrank k (τ.eigenspace (-1)) : k) := by
  let : Invertible (2 : k) := invertibleOfNonzero (NeZero.ne (2 : k))
  exact trace_eq_finrank_eigenspace_one_sub_neg_one_of_free hτ

end FieldInvolution

section RankCounterexamples

/-- Multiplication by `(1, -1)` on `ℚ × ℚ`, viewed as a `(ℚ × ℚ)`-linear involution. -/
def prodRatFlipInvolution : Module.End (ℚ × ℚ) (ℚ × ℚ) :=
  LinearMap.lsmul (ℚ × ℚ) (ℚ × ℚ) (1, -1)

/-- Definitional formula for `Module.End.prodRatFlipInvolution`. -/
theorem prodRatFlipInvolution_def :
    prodRatFlipInvolution = LinearMap.lsmul (ℚ × ℚ) (ℚ × ℚ) (1, -1) := rfl

/-- Pointwise evaluation of `Module.End.prodRatFlipInvolution` on `ℚ × ℚ`. -/
@[simp, grind =] theorem prodRatFlipInvolution_apply (p : ℚ × ℚ) :
    prodRatFlipInvolution p = (p.1, -p.2) := by
  ext <;> simp [prodRatFlipInvolution]

/-- `Module.End.prodRatFlipInvolution` satisfies `τ ^ 2 = 1`. -/
theorem prodRatFlipInvolution_sq : prodRatFlipInvolution ^ 2 = 1 :=
  LinearMap.ext fun ⟨_, _⟩ ↦ by simp [prodRatFlipInvolution, sq, mul_apply_eq_comp]

/-- Counterexample over `R = ℚ × ℚ`: `2 = (2, 2)` is invertible and `prodRatFlipInvolution ^ 2 = 1`,
yet both `±1`-eigenspaces have `Module.rank` equal to `0` while `Module.rank (ℚ × ℚ) (ℚ × ℚ) = 1`.
-/
theorem rank_eigenspace_one_add_neg_one_prodRatFlipInvolution_ne :
    Nonempty (Invertible (2 : ℚ × ℚ)) ∧ prodRatFlipInvolution ^ 2 = 1 ∧
      Module.rank (ℚ × ℚ) (prodRatFlipInvolution.eigenspace 1) +
          Module.rank (ℚ × ℚ) (prodRatFlipInvolution.eigenspace (-1)) ≠
        Module.rank (ℚ × ℚ) (ℚ × ℚ) := by
  refine ⟨⟨⟨(2⁻¹, 2⁻¹), by ext <;> norm_num, by ext <;> norm_num⟩⟩, prodRatFlipInvolution_sq, ?_⟩
  have hr1 : Module.rank (ℚ × ℚ) (prodRatFlipInvolution.eigenspace 1) = 0 := by
    rw [rank_eq_zero_iff]
    rintro ⟨⟨a, b⟩, h⟩
    have hb : b = 0 := by
      have h' := congrArg Prod.snd (mem_eigenspace_one_iff.mp h)
      simp only [prodRatFlipInvolution, LinearMap.lsmul_apply, smul_eq_mul, Prod.snd_mul] at h'
      linarith
    exact ⟨((0 : ℚ), (1 : ℚ)), fun h0 ↦ one_ne_zero (congrArg Prod.snd h0),
      Subtype.ext (by ext <;> simp [hb])⟩
  have hr2 : Module.rank (ℚ × ℚ) (prodRatFlipInvolution.eigenspace (-1)) = 0 := by
    rw [rank_eq_zero_iff]
    rintro ⟨⟨a, b⟩, h⟩
    have ha : a = 0 := by
      have h' := congrArg Prod.fst (mem_eigenspace_neg_one_iff.mp h)
      simp only [prodRatFlipInvolution, LinearMap.lsmul_apply, smul_eq_mul, Prod.fst_mul,
        Prod.fst_neg] at h'
      linarith
    exact ⟨((1 : ℚ), (0 : ℚ)), fun h0 ↦ one_ne_zero (congrArg Prod.fst h0),
      Subtype.ext (by ext <;> simp [ha])⟩
  rw [hr1, hr2, add_zero, rank_self]
  exact zero_ne_one

end RankCounterexamples

section FieldWitness

/-- Linear reflection `(a, b) ↦ (a, -b)` on `ℚ × ℚ` over the field `ℚ`. -/
def ratProdFlipInvolution : Module.End ℚ (ℚ × ℚ) :=
  LinearMap.prodMap LinearMap.id (-LinearMap.id)

/-- Definitional formula for `Module.End.ratProdFlipInvolution`. -/
theorem ratProdFlipInvolution_def :
    ratProdFlipInvolution = LinearMap.prodMap LinearMap.id (-LinearMap.id) := rfl

/-- Pointwise evaluation of `Module.End.ratProdFlipInvolution` on `ℚ × ℚ`. -/
@[simp, grind =] theorem ratProdFlipInvolution_apply (p : ℚ × ℚ) :
    ratProdFlipInvolution p = (p.1, -p.2) := rfl

/-- `Module.End.ratProdFlipInvolution` satisfies `τ ^ 2 = 1`. -/
theorem ratProdFlipInvolution_sq : ratProdFlipInvolution ^ 2 = 1 :=
  LinearMap.ext fun ⟨_, _⟩ ↦ by simp [sq, mul_apply_eq_comp]

/-- The `+1`-eigenspace of `Module.End.ratProdFlipInvolution` is nontrivial, witnessed by `(1, 0)`.
-/
theorem nontrivial_eigenspace_one_ratProdFlipInvolution :
    Nontrivial (ratProdFlipInvolution.eigenspace 1) :=
  nontrivial_of_ne (⟨(1, 0), by simp⟩ : ratProdFlipInvolution.eigenspace 1) 0 (by simp)

/-- The `-1`-eigenspace of `Module.End.ratProdFlipInvolution` is nontrivial, witnessed by `(0, 1)`.
-/
theorem nontrivial_eigenspace_neg_one_ratProdFlipInvolution :
    Nontrivial (ratProdFlipInvolution.eigenspace (-1)) :=
  nontrivial_of_ne (⟨(0, 1), by simp⟩ : ratProdFlipInvolution.eigenspace (-1)) 0 (by simp)

/-- The `+1`-eigenspace of `Module.End.ratProdFlipInvolution` has `ℚ`-dimension `1`. -/
theorem finrank_eigenspace_one_ratProdFlipInvolution :
    Module.finrank ℚ (ratProdFlipInvolution.eigenspace 1) = 1 := by
  have heq : ratProdFlipInvolution.eigenspace 1 = LinearMap.range (LinearMap.inl ℚ ℚ ℚ) := by
    ext ⟨a, b⟩
    simp only [mem_eigenspace_one_iff, ratProdFlipInvolution_apply, Prod.mk.injEq,
      LinearMap.mem_range, LinearMap.inl_apply]
    exact ⟨fun ⟨_, hb⟩ ↦ ⟨a, rfl, by linarith⟩, fun ⟨_, _, hb⟩ ↦ ⟨trivial, by linarith⟩⟩
  rw [heq, LinearMap.finrank_range_of_inj (fun _ _ h ↦ congrArg Prod.fst h), Module.finrank_self]

/-- The `-1`-eigenspace of `Module.End.ratProdFlipInvolution` has `ℚ`-dimension `1`. -/
theorem finrank_eigenspace_neg_one_ratProdFlipInvolution :
    Module.finrank ℚ (ratProdFlipInvolution.eigenspace (-1)) = 1 := by
  rw [finrank_eigenspace_neg_one_eq_sub ratProdFlipInvolution_sq,
    finrank_eigenspace_one_ratProdFlipInvolution, Module.finrank_prod, Module.finrank_self]

/-- The `ℚ`-trace of `Module.End.ratProdFlipInvolution` is `0`, by the eigenspace trace formula. -/
theorem trace_ratProdFlipInvolution :
    LinearMap.trace ℚ (ℚ × ℚ) ratProdFlipInvolution = 0 := by
  rw [trace_eq_finrank_eigenspace_one_sub_neg_one ratProdFlipInvolution_sq,
    finrank_eigenspace_one_ratProdFlipInvolution,
    finrank_eigenspace_neg_one_ratProdFlipInvolution, sub_self]

end FieldWitness

end Module.End

namespace Bundle

section GeneralEigenspaceConstancy

variable {X k : Type*} [TopologicalSpace X] [Field k]
  {W : X → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module k (W x)]
  {τ : ∀ x : X, Module.End k (W x)} {μ : k}

/-- Locally constant `μ`-eigenspace `finrank` is constant on any preconnected subset `s ⊆ X`. -/
theorem finrank_eigenspace_eq_on_isPreconnected {s : Set X} (hs : IsPreconnected s)
    (hμ : IsLocallyConstant fun x : X ↦ Module.finrank k ((τ x).eigenspace μ))
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    Module.finrank k ((τ x).eigenspace μ) = Module.finrank k ((τ y).eigenspace μ) :=
  hs.apply_eq_of_eventually_eq
    (fun t _ ↦ nhdsWithin_le_nhds ((IsLocallyConstant.iff_eventually_eq _).mp hμ t)) hx hy

/-- Locally constant `μ`-eigenspace `finrank` is constant over a preconnected space `X`. -/
theorem finrank_eigenspace_eq_of_preconnected [PreconnectedSpace X]
    (hμ : IsLocallyConstant fun x : X ↦ Module.finrank k ((τ x).eigenspace μ)) (x y : X) :
    Module.finrank k ((τ x).eigenspace μ) = Module.finrank k ((τ y).eigenspace μ) :=
  hμ.apply_eq_of_preconnectedSpace x y

/-- Locally constant `μ`-eigenspace `finrank` is constant over an irreducible space `X`. -/
theorem finrank_eigenspace_eq_of_irreducible [IrreducibleSpace X]
    (hμ : IsLocallyConstant fun x : X ↦ Module.finrank k ((τ x).eigenspace μ)) (x y : X) :
    Module.finrank k ((τ x).eigenspace μ) = Module.finrank k ((τ y).eigenspace μ) :=
  finrank_eigenspace_eq_of_preconnected hμ x y

variable [∀ x, Module.Finite k (W x)]

/-- Along `hs : IsPreconnected s`, locally constant `finrank E_μ(τ_x)` implies constant `rank`. -/
theorem rank_eigenspace_eq_on_isPreconnected {s : Set X} (hs : IsPreconnected s)
    (hμ : IsLocallyConstant fun x : X ↦ Module.finrank k ((τ x).eigenspace μ))
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    Module.rank k ((τ x).eigenspace μ) = Module.rank k ((τ y).eigenspace μ) := by
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank,
    finrank_eigenspace_eq_on_isPreconnected hs hμ hx hy]

/-- Over preconnected `X` with finite fibers, locally constant `finrank` implies constant `rank`. -/
theorem rank_eigenspace_eq_of_preconnected [PreconnectedSpace X]
    (hμ : IsLocallyConstant fun x : X ↦ Module.finrank k ((τ x).eigenspace μ)) (x y : X) :
    Module.rank k ((τ x).eigenspace μ) = Module.rank k ((τ y).eigenspace μ) := by
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank,
    finrank_eigenspace_eq_of_preconnected hμ x y]

/-- Over irreducible `X` with finite fibers, locally constant `finrank` implies constant `rank`. -/
theorem rank_eigenspace_eq_of_irreducible [IrreducibleSpace X]
    (hμ : IsLocallyConstant fun x : X ↦ Module.finrank k ((τ x).eigenspace μ)) (x y : X) :
    Module.rank k ((τ x).eigenspace μ) = Module.rank k ((τ y).eigenspace μ) :=
  rank_eigenspace_eq_of_preconnected hμ x y

end GeneralEigenspaceConstancy

section InvolutionRankAndTraceConstancy

variable {X k : Type*} [TopologicalSpace X] [Field k] [NeZero (2 : k)]
  {W : X → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module k (W x)]
  [∀ x, Module.Finite k (W x)] {τ : ∀ x : X, Module.End k (W x)}

/-- Local constancy of `finrank E_{-1}(τ_x)` from `finrank (W x)` and `finrank E_1(τ_x)`. -/
theorem isLocallyConstant_finrank_eigenspace_neg_one (hτ : ∀ x : X, (τ x) ^ 2 = 1)
    (hrank : IsLocallyConstant fun x : X ↦ Module.finrank k (W x))
    (hplus : IsLocallyConstant fun x : X ↦ Module.finrank k ((τ x).eigenspace 1)) :
    IsLocallyConstant fun x : X ↦ Module.finrank k ((τ x).eigenspace (-1)) := by
  have heq : (fun x : X ↦ Module.finrank k ((τ x).eigenspace (-1))) =
      fun x : X ↦ Module.finrank k (W x) - Module.finrank k ((τ x).eigenspace 1) :=
    funext fun x ↦ Module.End.finrank_eigenspace_neg_one_eq_sub (hτ x)
  exact heq ▸ hrank.comp₂ hplus (· - ·)

/-- Local constancy of `finrank E_1(τ_x)` from `finrank (W x)` and `finrank E_{-1}(τ_x)`. -/
theorem isLocallyConstant_finrank_eigenspace_one (hτ : ∀ x : X, (τ x) ^ 2 = 1)
    (hrank : IsLocallyConstant fun x : X ↦ Module.finrank k (W x))
    (hminus : IsLocallyConstant fun x : X ↦ Module.finrank k ((τ x).eigenspace (-1))) :
    IsLocallyConstant fun x : X ↦ Module.finrank k ((τ x).eigenspace 1) := by
  have heq : (fun x : X ↦ Module.finrank k ((τ x).eigenspace 1)) =
      fun x : X ↦ Module.finrank k (W x) - Module.finrank k ((τ x).eigenspace (-1)) :=
    funext fun x ↦ Module.End.finrank_eigenspace_one_eq_sub (hτ x)
  exact heq ▸ hrank.comp₂ hminus (· - ·)

/-- Given locally constant fiber rank, local constancy of `finrank E_1` and `finrank E_{-1}` are
equivalent. -/
theorem isLocallyConstant_finrank_eigenspace_one_iff_neg_one (hτ : ∀ x : X, (τ x) ^ 2 = 1)
    (hrank : IsLocallyConstant fun x : X ↦ Module.finrank k (W x)) :
    IsLocallyConstant (fun x : X ↦ Module.finrank k ((τ x).eigenspace 1)) ↔
      IsLocallyConstant (fun x : X ↦ Module.finrank k ((τ x).eigenspace (-1))) :=
  ⟨isLocallyConstant_finrank_eigenspace_neg_one hτ hrank,
    isLocallyConstant_finrank_eigenspace_one hτ hrank⟩

/-- Local constancy of the integer trace `finrank E_1(τ_x) - finrank E_{-1}(τ_x) : ℤ`. -/
theorem isLocallyConstant_intTrace (hτ : ∀ x : X, (τ x) ^ 2 = 1)
    (hrank : IsLocallyConstant fun x : X ↦ Module.finrank k (W x))
    (hplus : IsLocallyConstant fun x : X ↦ Module.finrank k ((τ x).eigenspace 1)) :
    IsLocallyConstant fun x : X ↦
      (Module.finrank k ((τ x).eigenspace 1) : ℤ) -
        (Module.finrank k ((τ x).eigenspace (-1)) : ℤ) :=
  (hplus.comp Int.ofNat).sub
    ((isLocallyConstant_finrank_eigenspace_neg_one hτ hrank hplus).comp Int.ofNat)

/-- Local constancy of the field-valued trace `x ↦ LinearMap.trace k (W x) (τ x)`. -/
theorem isLocallyConstant_trace (hτ : ∀ x : X, (τ x) ^ 2 = 1)
    (hrank : IsLocallyConstant fun x : X ↦ Module.finrank k (W x))
    (hplus : IsLocallyConstant fun x : X ↦ Module.finrank k ((τ x).eigenspace 1)) :
    IsLocallyConstant fun x : X ↦ LinearMap.trace k (W x) (τ x) := by
  have heq : (fun x : X ↦ LinearMap.trace k (W x) (τ x)) = fun x : X ↦
      (((Module.finrank k ((τ x).eigenspace 1) : ℤ) -
        (Module.finrank k ((τ x).eigenspace (-1)) : ℤ) : ℤ) : k) := by
    ext x
    rw [Module.End.trace_eq_finrank_eigenspace_one_sub_neg_one (hτ x), Int.cast_sub,
      Int.cast_natCast, Int.cast_natCast]
  exact heq ▸ (isLocallyConstant_intTrace hτ hrank hplus).comp Int.cast

/-- Constancy of `-1`-eigenspace `finrank` along a preconnected subset `s ⊆ X`. -/
theorem finrank_eigenspace_neg_one_eq_on_isPreconnected {s : Set X} (hs : IsPreconnected s)
    (hτ : ∀ x : X, (τ x) ^ 2 = 1) (hrank : IsLocallyConstant fun x : X ↦ Module.finrank k (W x))
    (hplus : IsLocallyConstant fun x : X ↦ Module.finrank k ((τ x).eigenspace 1))
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    Module.finrank k ((τ x).eigenspace (-1)) = Module.finrank k ((τ y).eigenspace (-1)) :=
  finrank_eigenspace_eq_on_isPreconnected hs
    (isLocallyConstant_finrank_eigenspace_neg_one hτ hrank hplus) hx hy

/-- Constancy of `-1`-eigenspace cardinal `Module.rank` along a preconnected subset `s ⊆ X`. -/
theorem rank_eigenspace_neg_one_eq_on_isPreconnected {s : Set X} (hs : IsPreconnected s)
    (hτ : ∀ x : X, (τ x) ^ 2 = 1) (hrank : IsLocallyConstant fun x : X ↦ Module.finrank k (W x))
    (hplus : IsLocallyConstant fun x : X ↦ Module.finrank k ((τ x).eigenspace 1))
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    Module.rank k ((τ x).eigenspace (-1)) = Module.rank k ((τ y).eigenspace (-1)) :=
  rank_eigenspace_eq_on_isPreconnected hs
    (isLocallyConstant_finrank_eigenspace_neg_one hτ hrank hplus) hx hy

/-- Constancy of `LinearMap.trace k (W x) (τ x)` along a preconnected subset `s ⊆ X`. -/
theorem trace_eq_on_isPreconnected {s : Set X} (hs : IsPreconnected s)
    (hτ : ∀ x : X, (τ x) ^ 2 = 1) (hrank : IsLocallyConstant fun x : X ↦ Module.finrank k (W x))
    (hplus : IsLocallyConstant fun x : X ↦ Module.finrank k ((τ x).eigenspace 1))
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    LinearMap.trace k (W x) (τ x) = LinearMap.trace k (W y) (τ y) :=
  hs.apply_eq_of_eventually_eq
    (fun t _ ↦ nhdsWithin_le_nhds
      ((IsLocallyConstant.iff_eventually_eq _).mp (isLocallyConstant_trace hτ hrank hplus) t))
    hx hy

/-- Constancy of `-1`-eigenspace `finrank` over a preconnected space `X`. -/
theorem finrank_eigenspace_neg_one_eq_of_preconnected [PreconnectedSpace X]
    (hτ : ∀ x : X, (τ x) ^ 2 = 1) (hrank : IsLocallyConstant fun x : X ↦ Module.finrank k (W x))
    (hplus : IsLocallyConstant fun x : X ↦ Module.finrank k ((τ x).eigenspace 1)) (x y : X) :
    Module.finrank k ((τ x).eigenspace (-1)) = Module.finrank k ((τ y).eigenspace (-1)) :=
  (isLocallyConstant_finrank_eigenspace_neg_one hτ hrank hplus).apply_eq_of_preconnectedSpace x y

/-- Constancy of `-1`-eigenspace cardinal `Module.rank` over a preconnected space `X`. -/
theorem rank_eigenspace_neg_one_eq_of_preconnected [PreconnectedSpace X]
    (hτ : ∀ x : X, (τ x) ^ 2 = 1) (hrank : IsLocallyConstant fun x : X ↦ Module.finrank k (W x))
    (hplus : IsLocallyConstant fun x : X ↦ Module.finrank k ((τ x).eigenspace 1)) (x y : X) :
    Module.rank k ((τ x).eigenspace (-1)) = Module.rank k ((τ y).eigenspace (-1)) :=
  rank_eigenspace_eq_of_preconnected
    (isLocallyConstant_finrank_eigenspace_neg_one hτ hrank hplus) x y

/-- Constancy of `LinearMap.trace k (W x) (τ x)` over a preconnected space `X`. -/
theorem trace_eq_of_preconnected [PreconnectedSpace X] (hτ : ∀ x : X, (τ x) ^ 2 = 1)
    (hrank : IsLocallyConstant fun x : X ↦ Module.finrank k (W x))
    (hplus : IsLocallyConstant fun x : X ↦ Module.finrank k ((τ x).eigenspace 1)) (x y : X) :
    LinearMap.trace k (W x) (τ x) = LinearMap.trace k (W y) (τ y) :=
  (isLocallyConstant_trace hτ hrank hplus).apply_eq_of_preconnectedSpace x y

/-- Constancy of `-1`-eigenspace `finrank` over an irreducible space `X`. -/
theorem finrank_eigenspace_neg_one_eq_of_irreducible [IrreducibleSpace X]
    (hτ : ∀ x : X, (τ x) ^ 2 = 1) (hrank : IsLocallyConstant fun x : X ↦ Module.finrank k (W x))
    (hplus : IsLocallyConstant fun x : X ↦ Module.finrank k ((τ x).eigenspace 1)) (x y : X) :
    Module.finrank k ((τ x).eigenspace (-1)) = Module.finrank k ((τ y).eigenspace (-1)) :=
  finrank_eigenspace_neg_one_eq_of_preconnected hτ hrank hplus x y

/-- Constancy of `LinearMap.trace k (W x) (τ x)` over an irreducible space `X`. -/
theorem trace_eq_of_irreducible [IrreducibleSpace X] (hτ : ∀ x : X, (τ x) ^ 2 = 1)
    (hrank : IsLocallyConstant fun x : X ↦ Module.finrank k (W x))
    (hplus : IsLocallyConstant fun x : X ↦ Module.finrank k ((τ x).eigenspace 1)) (x y : X) :
    LinearMap.trace k (W x) (τ x) = LinearMap.trace k (W y) (τ y) :=
  trace_eq_of_preconnected hτ hrank hplus x y

end InvolutionRankAndTraceConstancy

section CharZeroTraceRecovery

variable {X k : Type*} [TopologicalSpace X] [Field k] [CharZero k]
  {W : X → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module k (W x)]
  [∀ x, Module.Finite k (W x)] {τ : ∀ x : X, Module.End k (W x)}

/-- In characteristic zero, locally constant total rank and trace recover locally constant
`+1`-eigenspace dimension. -/
theorem isLocallyConstant_finrank_eigenspace_one_of_trace (hτ : ∀ x : X, (τ x) ^ 2 = 1)
    (hrank : IsLocallyConstant fun x : X ↦ Module.finrank k (W x))
    (htrace : IsLocallyConstant fun x : X ↦ LinearMap.trace k (W x) (τ x)) :
    IsLocallyConstant fun x : X ↦ Module.finrank k ((τ x).eigenspace 1) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x₀
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hrank x₀,
    (IsLocallyConstant.iff_eventually_eq _).mp htrace x₀] with x hx_rank hx_tr
  have hsum_x := Module.End.finrank_eigenspace_one_add_neg_one (hτ x)
  have hsum_x₀ := Module.End.finrank_eigenspace_one_add_neg_one (hτ x₀)
  have hdiff :
      (Module.finrank k ((τ x).eigenspace 1) : ℤ) -
          (Module.finrank k ((τ x).eigenspace (-1)) : ℤ) =
        (Module.finrank k ((τ x₀).eigenspace 1) : ℤ) -
          (Module.finrank k ((τ x₀).eigenspace (-1)) : ℤ) :=
    Int.cast_injective (α := k) <| by
      simpa only [Module.End.trace_eq_finrank_eigenspace_one_sub_neg_one (hτ x),
        Module.End.trace_eq_finrank_eigenspace_one_sub_neg_one (hτ x₀), Int.cast_sub,
        Int.cast_natCast] using hx_tr
  omega

/-- In characteristic zero, locally constant total rank and trace recover locally constant
`-1`-eigenspace dimension. -/
theorem isLocallyConstant_finrank_eigenspace_neg_one_of_trace (hτ : ∀ x : X, (τ x) ^ 2 = 1)
    (hrank : IsLocallyConstant fun x : X ↦ Module.finrank k (W x))
    (htrace : IsLocallyConstant fun x : X ↦ LinearMap.trace k (W x) (τ x)) :
    IsLocallyConstant fun x : X ↦ Module.finrank k ((τ x).eigenspace (-1)) :=
  isLocallyConstant_finrank_eigenspace_neg_one hτ hrank
    (isLocallyConstant_finrank_eigenspace_one_of_trace hτ hrank htrace)

/-- In characteristic zero, given locally constant fiber rank, local constancy of trace and of
`+1`-eigenspace dimension are equivalent. -/
theorem isLocallyConstant_trace_iff_finrank_eigenspace_one (hτ : ∀ x : X, (τ x) ^ 2 = 1)
    (hrank : IsLocallyConstant fun x : X ↦ Module.finrank k (W x)) :
    IsLocallyConstant (fun x : X ↦ LinearMap.trace k (W x) (τ x)) ↔
      IsLocallyConstant (fun x : X ↦ Module.finrank k ((τ x).eigenspace 1)) :=
  ⟨isLocallyConstant_finrank_eigenspace_one_of_trace hτ hrank,
    isLocallyConstant_trace hτ hrank⟩

end CharZeroTraceRecovery

section FixedPointLocus

variable {Γ B k H : Type*} [Monoid Γ] [MulAction Γ B] [Field k]
  [AddCommGroup H] [Module k H] [DistribMulAction Γ H] [SMulCommClass Γ k H]
  {V : B → Submodule k H} {τ : Γ}

private lemma restrict_toLinearMap_sq_eq_one (hτ : τ ^ 2 = 1)
    (hV : ∀ b : B, τ • b = b → ∀ v ∈ V b, τ • v ∈ V b)
    (x : Function.fixedPoints (fun b : B ↦ τ • b)) :
    ((DistribSMul.toLinearMap k H τ).restrict (hV x.1 x.2) : Module.End k (V x.1)) ^ 2 = 1 := by
  refine LinearMap.ext fun v ↦ Subtype.ext ?_
  change τ • (τ • (v : H)) = (v : H)
  rw [← mul_smul, ← sq, hτ, one_smul]

variable [TopologicalSpace B] (hV : ∀ b : B, τ • b = b → ∀ v ∈ V b, τ • v ∈ V b)

/-- Constancy of `+1`-eigenspace `finrank` of `τ|_{V_x}` over preconnected `B^τ`. -/
theorem finrank_eigenspace_one_restrict_eq_on_fixedPoints
    [PreconnectedSpace (Function.fixedPoints (fun b : B ↦ τ • b))]
    (hplus : IsLocallyConstant fun x : Function.fixedPoints (fun b : B ↦ τ • b) ↦
      Module.finrank k
        (Module.End.eigenspace ((DistribSMul.toLinearMap k H τ).restrict (hV x.1 x.2)) 1))
    (x y : Function.fixedPoints (fun b : B ↦ τ • b)) :
    Module.finrank k
        (Module.End.eigenspace ((DistribSMul.toLinearMap k H τ).restrict (hV x.1 x.2)) 1) =
      Module.finrank k
        (Module.End.eigenspace ((DistribSMul.toLinearMap k H τ).restrict (hV y.1 y.2)) 1) :=
  finrank_eigenspace_eq_of_preconnected hplus x y

/-- Constancy of `+1`-eigenspace cardinal `Module.rank` of `τ|_{V_x}` over preconnected `B^τ`. -/
theorem rank_eigenspace_one_restrict_eq_on_fixedPoints
    [∀ x : Function.fixedPoints (fun b : B ↦ τ • b), Module.Finite k (V x.1)]
    [PreconnectedSpace (Function.fixedPoints (fun b : B ↦ τ • b))]
    (hplus : IsLocallyConstant fun x : Function.fixedPoints (fun b : B ↦ τ • b) ↦
      Module.finrank k
        (Module.End.eigenspace ((DistribSMul.toLinearMap k H τ).restrict (hV x.1 x.2)) 1))
    (x y : Function.fixedPoints (fun b : B ↦ τ • b)) :
    Module.rank k
        (Module.End.eigenspace ((DistribSMul.toLinearMap k H τ).restrict (hV x.1 x.2)) 1) =
      Module.rank k
        (Module.End.eigenspace ((DistribSMul.toLinearMap k H τ).restrict (hV y.1 y.2)) 1) :=
  rank_eigenspace_eq_of_preconnected hplus x y

variable [NeZero (2 : k)] [∀ x : Function.fixedPoints (fun b : B ↦ τ • b), Module.Finite k (V x.1)]

/-- Constancy of `-1`-eigenspace `finrank` of `τ|_{V_x}` over preconnected `B^τ`. -/
theorem finrank_eigenspace_neg_one_restrict_eq_on_fixedPoints (hτ : τ ^ 2 = 1)
    [PreconnectedSpace (Function.fixedPoints (fun b : B ↦ τ • b))]
    (hrank : IsLocallyConstant fun x : Function.fixedPoints (fun b : B ↦ τ • b) ↦
      Module.finrank k (V x.1))
    (hplus : IsLocallyConstant fun x : Function.fixedPoints (fun b : B ↦ τ • b) ↦
      Module.finrank k
        (Module.End.eigenspace ((DistribSMul.toLinearMap k H τ).restrict (hV x.1 x.2)) 1))
    (x y : Function.fixedPoints (fun b : B ↦ τ • b)) :
    Module.finrank k
        (Module.End.eigenspace ((DistribSMul.toLinearMap k H τ).restrict (hV x.1 x.2)) (-1)) =
      Module.finrank k
        (Module.End.eigenspace ((DistribSMul.toLinearMap k H τ).restrict (hV y.1 y.2)) (-1)) :=
  finrank_eigenspace_neg_one_eq_of_preconnected (restrict_toLinearMap_sq_eq_one hτ hV) hrank hplus
    x y

/-- Constancy of `-1`-eigenspace cardinal `Module.rank` of `τ|_{V_x}` over preconnected `B^τ`. -/
theorem rank_eigenspace_neg_one_restrict_eq_on_fixedPoints (hτ : τ ^ 2 = 1)
    [PreconnectedSpace (Function.fixedPoints (fun b : B ↦ τ • b))]
    (hrank : IsLocallyConstant fun x : Function.fixedPoints (fun b : B ↦ τ • b) ↦
      Module.finrank k (V x.1))
    (hplus : IsLocallyConstant fun x : Function.fixedPoints (fun b : B ↦ τ • b) ↦
      Module.finrank k
        (Module.End.eigenspace ((DistribSMul.toLinearMap k H τ).restrict (hV x.1 x.2)) 1))
    (x y : Function.fixedPoints (fun b : B ↦ τ • b)) :
    Module.rank k
        (Module.End.eigenspace ((DistribSMul.toLinearMap k H τ).restrict (hV x.1 x.2)) (-1)) =
      Module.rank k
        (Module.End.eigenspace ((DistribSMul.toLinearMap k H τ).restrict (hV y.1 y.2)) (-1)) :=
  rank_eigenspace_neg_one_eq_of_preconnected (restrict_toLinearMap_sq_eq_one hτ hV) hrank hplus x y

/-- Constancy of `LinearMap.trace k (V x.1) (τ|_{V_x})` over preconnected `B^τ`. -/
theorem trace_restrict_eq_on_fixedPoints (hτ : τ ^ 2 = 1)
    [PreconnectedSpace (Function.fixedPoints (fun b : B ↦ τ • b))]
    (hrank : IsLocallyConstant fun x : Function.fixedPoints (fun b : B ↦ τ • b) ↦
      Module.finrank k (V x.1))
    (hplus : IsLocallyConstant fun x : Function.fixedPoints (fun b : B ↦ τ • b) ↦
      Module.finrank k
        (Module.End.eigenspace ((DistribSMul.toLinearMap k H τ).restrict (hV x.1 x.2)) 1))
    (x y : Function.fixedPoints (fun b : B ↦ τ • b)) :
    LinearMap.trace k (V x.1) ((DistribSMul.toLinearMap k H τ).restrict (hV x.1 x.2)) =
      LinearMap.trace k (V y.1) ((DistribSMul.toLinearMap k H τ).restrict (hV y.1 y.2)) :=
  trace_eq_of_preconnected (restrict_toLinearMap_sq_eq_one hτ hV) hrank hplus x y

/-- Constancy of `LinearMap.trace k (V x.1) (τ|_{V_x})` over irreducible `B^τ`. -/
theorem trace_restrict_eq_on_irreducible_fixedPoints (hτ : τ ^ 2 = 1)
    [IrreducibleSpace (Function.fixedPoints (fun b : B ↦ τ • b))]
    (hrank : IsLocallyConstant fun x : Function.fixedPoints (fun b : B ↦ τ • b) ↦
      Module.finrank k (V x.1))
    (hplus : IsLocallyConstant fun x : Function.fixedPoints (fun b : B ↦ τ • b) ↦
      Module.finrank k
        (Module.End.eigenspace ((DistribSMul.toLinearMap k H τ).restrict (hV x.1 x.2)) 1))
    (x y : Function.fixedPoints (fun b : B ↦ τ • b)) :
    LinearMap.trace k (V x.1) ((DistribSMul.toLinearMap k H τ).restrict (hV x.1 x.2)) =
      LinearMap.trace k (V y.1) ((DistribSMul.toLinearMap k H τ).restrict (hV y.1 y.2)) :=
  trace_eq_of_irreducible (restrict_toLinearMap_sq_eq_one hτ hV) hrank hplus x y

end FixedPointLocus

section EquivariantFixedPointLocus

variable {Γ B k H : Type*} [Group Γ] [TopologicalSpace B] [MulAction Γ B] [Field k]
  [AddCommGroup H] [Module k H] [DistribMulAction Γ H] [SMulCommClass Γ k H]
  {V : B → Submodule k H} {τ : Γ}

/-- Over a preconnected fixed-point locus `B^τ`, locally constant `+1`-eigenspace dimension of
`hV.fiberEnd` is constant. -/
theorem IsEquivariantFiberFamily.finrank_eigenspace_one_fiberEnd_eq_on_fixedPoints
    (hV : IsEquivariantFiberFamily Γ V)
    [PreconnectedSpace (Function.fixedPoints (fun b : B ↦ τ • b))]
    (hplus : IsLocallyConstant fun x : Function.fixedPoints (fun b : B ↦ τ • b) ↦
      Module.finrank k (Module.End.eigenspace (hV.fiberEnd x.2) 1))
    (x y : Function.fixedPoints (fun b : B ↦ τ • b)) :
    Module.finrank k (Module.End.eigenspace (hV.fiberEnd x.2) 1) =
      Module.finrank k (Module.End.eigenspace (hV.fiberEnd y.2) 1) :=
  finrank_eigenspace_eq_of_preconnected hplus x y

/-- Over a preconnected fixed-point locus `B^τ` with finite-dimensional fibers, locally constant
`+1`-eigenspace `finrank` of `hV.fiberEnd` implies constant cardinal `Module.rank`. -/
theorem IsEquivariantFiberFamily.rank_eigenspace_one_fiberEnd_eq_on_fixedPoints
    (hV : IsEquivariantFiberFamily Γ V)
    [∀ x : Function.fixedPoints (fun b : B ↦ τ • b), Module.Finite k (V x.1)]
    [PreconnectedSpace (Function.fixedPoints (fun b : B ↦ τ • b))]
    (hplus : IsLocallyConstant fun x : Function.fixedPoints (fun b : B ↦ τ • b) ↦
      Module.finrank k (Module.End.eigenspace (hV.fiberEnd x.2) 1))
    (x y : Function.fixedPoints (fun b : B ↦ τ • b)) :
    Module.rank k (Module.End.eigenspace (hV.fiberEnd x.2) 1) =
      Module.rank k (Module.End.eigenspace (hV.fiberEnd y.2) 1) :=
  rank_eigenspace_eq_of_preconnected hplus x y

variable [NeZero (2 : k)] [∀ x : Function.fixedPoints (fun b : B ↦ τ • b), Module.Finite k (V x.1)]

/-- Over a preconnected fixed-point locus `B^τ`, `-1`-eigenspace `finrank` of `hV.fiberEnd` is
constant whenever `τ ^ 2 = 1` and total and `+1`-eigenspace dimensions are locally constant. -/
theorem IsEquivariantFiberFamily.finrank_eigenspace_neg_one_fiberEnd_eq_on_fixedPoints
    (hV : IsEquivariantFiberFamily Γ V) (hτ : τ ^ 2 = 1)
    [PreconnectedSpace (Function.fixedPoints (fun b : B ↦ τ • b))]
    (hrank : IsLocallyConstant fun x : Function.fixedPoints (fun b : B ↦ τ • b) ↦
      Module.finrank k (V x.1))
    (hplus : IsLocallyConstant fun x : Function.fixedPoints (fun b : B ↦ τ • b) ↦
      Module.finrank k (Module.End.eigenspace (hV.fiberEnd x.2) 1))
    (x y : Function.fixedPoints (fun b : B ↦ τ • b)) :
    Module.finrank k (Module.End.eigenspace (hV.fiberEnd x.2) (-1)) =
      Module.finrank k (Module.End.eigenspace (hV.fiberEnd y.2) (-1)) :=
  finrank_eigenspace_neg_one_eq_of_preconnected (fun z ↦ hV.fiberEnd_sq_eq_one z.2 hτ) hrank hplus
    x y

/-- Over a preconnected fixed-point locus `B^τ`, `-1`-eigenspace cardinal `Module.rank` of
`hV.fiberEnd` is constant whenever `τ ^ 2 = 1` and total and `+1`-eigenspace dimensions are locally
constant. -/
theorem IsEquivariantFiberFamily.rank_eigenspace_neg_one_fiberEnd_eq_on_fixedPoints
    (hV : IsEquivariantFiberFamily Γ V) (hτ : τ ^ 2 = 1)
    [PreconnectedSpace (Function.fixedPoints (fun b : B ↦ τ • b))]
    (hrank : IsLocallyConstant fun x : Function.fixedPoints (fun b : B ↦ τ • b) ↦
      Module.finrank k (V x.1))
    (hplus : IsLocallyConstant fun x : Function.fixedPoints (fun b : B ↦ τ • b) ↦
      Module.finrank k (Module.End.eigenspace (hV.fiberEnd x.2) 1))
    (x y : Function.fixedPoints (fun b : B ↦ τ • b)) :
    Module.rank k (Module.End.eigenspace (hV.fiberEnd x.2) (-1)) =
      Module.rank k (Module.End.eigenspace (hV.fiberEnd y.2) (-1)) :=
  rank_eigenspace_neg_one_eq_of_preconnected (fun z ↦ hV.fiberEnd_sq_eq_one z.2 hτ) hrank hplus x y

/-- Over a preconnected fixed-point locus `B^τ`, `LinearMap.trace` of `hV.fiberEnd` is constant
whenever `τ ^ 2 = 1` and total and `+1`-eigenspace dimensions are locally constant. -/
theorem IsEquivariantFiberFamily.trace_fiberEnd_eq_on_fixedPoints
    (hV : IsEquivariantFiberFamily Γ V) (hτ : τ ^ 2 = 1)
    [PreconnectedSpace (Function.fixedPoints (fun b : B ↦ τ • b))]
    (hrank : IsLocallyConstant fun x : Function.fixedPoints (fun b : B ↦ τ • b) ↦
      Module.finrank k (V x.1))
    (hplus : IsLocallyConstant fun x : Function.fixedPoints (fun b : B ↦ τ • b) ↦
      Module.finrank k (Module.End.eigenspace (hV.fiberEnd x.2) 1))
    (x y : Function.fixedPoints (fun b : B ↦ τ • b)) :
    LinearMap.trace k (V x.1) (hV.fiberEnd x.2) =
      LinearMap.trace k (V y.1) (hV.fiberEnd y.2) :=
  trace_eq_of_preconnected (fun z ↦ hV.fiberEnd_sq_eq_one z.2 hτ) hrank hplus x y

/-- Over an irreducible fixed-point locus `B^τ`, `LinearMap.trace` of `hV.fiberEnd` is constant
whenever `τ ^ 2 = 1` and total and `+1`-eigenspace dimensions are locally constant. -/
theorem IsEquivariantFiberFamily.trace_fiberEnd_eq_on_irreducible_fixedPoints
    (hV : IsEquivariantFiberFamily Γ V) (hτ : τ ^ 2 = 1)
    [IrreducibleSpace (Function.fixedPoints (fun b : B ↦ τ • b))]
    (hrank : IsLocallyConstant fun x : Function.fixedPoints (fun b : B ↦ τ • b) ↦
      Module.finrank k (V x.1))
    (hplus : IsLocallyConstant fun x : Function.fixedPoints (fun b : B ↦ τ • b) ↦
      Module.finrank k (Module.End.eigenspace (hV.fiberEnd x.2) 1))
    (x y : Function.fixedPoints (fun b : B ↦ τ • b)) :
    LinearMap.trace k (V x.1) (hV.fiberEnd x.2) =
      LinearMap.trace k (V y.1) (hV.fiberEnd y.2) :=
  trace_eq_of_irreducible (fun z ↦ hV.fiberEnd_sq_eq_one z.2 hτ) hrank hplus x y

end EquivariantFixedPointLocus

section DisconnectedWitness

/-- Disconnected sign-jump involution family on `Bool` over `ℚ × ℚ`. -/
def boolSignInvolution : Bool → Module.End ℚ (ℚ × ℚ)
  | false => LinearMap.id
  | true => -LinearMap.id

/-- Definitional case split of `Bundle.boolSignInvolution`. -/
theorem boolSignInvolution_def (b : Bool) :
    boolSignInvolution b = cond b (-LinearMap.id) LinearMap.id := by cases b <;> rfl

/-- At `false`, `Bundle.boolSignInvolution` equals `LinearMap.id`. -/
@[simp, grind =] theorem boolSignInvolution_false : boolSignInvolution false = LinearMap.id := rfl

/-- At `true`, `Bundle.boolSignInvolution` equals `-LinearMap.id`. -/
@[simp, grind =] theorem boolSignInvolution_true : boolSignInvolution true = -LinearMap.id := rfl

/-- `(boolSignInvolution b) ^ 2 = 1` for every `b : Bool`. -/
theorem boolSignInvolution_sq (b : Bool) : boolSignInvolution b ^ 2 = 1 := by
  cases b <;> exact LinearMap.ext fun ⟨_, _⟩ ↦ by simp [sq]

/-- On discrete `Bool`, `b ↦ finrank ℚ ((boolSignInvolution b).eigenspace 1)` is locally constant.
-/
theorem isLocallyConstant_finrank_eigenspace_one_boolSignInvolution :
    IsLocallyConstant fun b : Bool ↦ Module.finrank ℚ ((boolSignInvolution b).eigenspace 1) :=
  IsLocallyConstant.of_discrete _

/-- At `false`, `(boolSignInvolution false).eigenspace 1` has dimension `2`. -/
theorem finrank_eigenspace_one_boolSignInvolution_false :
    Module.finrank ℚ ((boolSignInvolution false).eigenspace 1) = 2 := by
  have htop : (boolSignInvolution false).eigenspace 1 = ⊤ := by ext v; simp
  rw [htop, finrank_top, Module.finrank_prod, Module.finrank_self]

/-- At `true`, `(boolSignInvolution true).eigenspace 1` has dimension `0`. -/
theorem finrank_eigenspace_one_boolSignInvolution_true :
    Module.finrank ℚ ((boolSignInvolution true).eigenspace 1) = 0 := by
  have hbot : (boolSignInvolution true).eigenspace 1 = ⊥ := by
    ext ⟨x, y⟩
    simp only [boolSignInvolution_true, Module.End.mem_eigenspace_iff, one_smul,
      LinearMap.neg_apply, LinearMap.id_apply, Submodule.mem_bot, Prod.ext_iff, Prod.neg_mk,
      Prod.fst_zero, Prod.snd_zero]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hx, hy⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hbot, finrank_bot]

/-- Necessity of preconnectedness: on `Bool`, `+1`-eigenspace dimensions differ (`2 ≠ 0`). -/
theorem finrank_eigenspace_one_boolSignInvolution_false_ne_true :
    Module.finrank ℚ ((boolSignInvolution false).eigenspace 1) ≠
      Module.finrank ℚ ((boolSignInvolution true).eigenspace 1) := by
  rw [finrank_eigenspace_one_boolSignInvolution_false,
    finrank_eigenspace_one_boolSignInvolution_true]
  decide

/-- At `false`, `boolSignInvolution` has trace `2`. -/
theorem trace_boolSignInvolution_false :
    LinearMap.trace ℚ (ℚ × ℚ) (boolSignInvolution false) = 2 := by
  rw [boolSignInvolution_false, LinearMap.trace_id, Module.finrank_prod, Module.finrank_self]
  norm_num

/-- At `true`, `boolSignInvolution` has trace `-2`. -/
theorem trace_boolSignInvolution_true :
    LinearMap.trace ℚ (ℚ × ℚ) (boolSignInvolution true) = -2 := by
  rw [boolSignInvolution_true, map_neg, LinearMap.trace_id, Module.finrank_prod,
    Module.finrank_self]
  norm_num

/-- Necessity of preconnectedness: on `Bool`, traces at `false` and `true` differ (`2 ≠ -2`). -/
theorem trace_boolSignInvolution_false_ne_true :
    LinearMap.trace ℚ (ℚ × ℚ) (boolSignInvolution false) ≠
      LinearMap.trace ℚ (ℚ × ℚ) (boolSignInvolution true) := by
  rw [trace_boolSignInvolution_false, trace_boolSignInvolution_true]
  norm_num

end DisconnectedWitness

end Bundle
