module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Semisimple
import Mathlib.Tactic

/-!
# Tame Local-Global Compatibility, Monodromy Intertwining, and Local Factors
Formalization of unipotent/monodromy-only `(Φ, N)` Weil–Deligne parameters at places `w ∤ ℓ`
(modeling Frobenius and monodromy endomorphisms without an explicit inertia-group action or
built-in invertibility of `frobOp`), motivated by Caraiani (*Duke Math. J.* **161** (2012),
Thm. 1.1) and Taylor–Yoshida (*Invent. Math.* **169**):
1. `WeilDeligneRep`, `IsTameArith`, `IsWeylMono`, `IsFrobSemisimple`, `IsWdMap`, `WdEquiv`,
   and strict refinement over `WeilOnlyEquiv`.
2. Harris–Taylor normalization `htScale` / `htNormalize`, contragredient `dualWd`, `cycTwist`,
   and conjugate-self-dual reflection `IsDualPair`.
3. `monoKernel`, `frobOnKer`, `invEulerPoly`, `eulerFactor`, ramified degree drop, and
   `artinSwanExp` / `epsFactor` with direct-sum laws.
4. Place-indexed CM compatibility families `PlaceFamily` / `IsCaraianiFam`, conjugate transfer,
   rank-2 and rank-3 examples over `ℚ` in non-diagonal bases, and counterexamples.
-/
@[expose] public section
namespace NumberTheory.GaloisRepresentations.TameLocalCompatibility
/-! ### 1. Unipotent `(Φ, N)` Weil–Deligne Parameters & Isomorphisms -/
/-- Unipotent/monodromy-only `(Φ, N)` Weil–Deligne parameter at a finite place `w ∤ ℓ` on a
`K`-module `V`, storing arithmetic parameters and endomorphisms without an explicit inertia action
or built-in invertibility on `frobOp`. -/
structure WeilDeligneRep (K : Type*) (V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  /-- Rational residue prime `ℓ` of the Galois coefficient field. -/
  primeL : ℕ
  /-- Local residue field cardinality `q_w = |k(w)|` at the finite place `w`. -/
  resCard : ℕ
  /-- Geometric Frobenius endomorphism `Φ ∈ End_K(V)` (not assumed invertible here). -/
  frobOp : V →ₗ[K] V
  /-- Monodromy endomorphism `N ∈ End_K(V)` (nilpotency is asserted in `IsWeylMono`). -/
  monoOp : V →ₗ[K] V
section WeilDeligneFoundations
variable {K V V₁ V₂ V₃ : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]
/-- Extensionality for `WeilDeligneRep` across its four fields. -/
@[scoped ext] theorem WeilDeligneRep.ext {W₁ W₂ : WeilDeligneRep K V} (hL : W₁.primeL = W₂.primeL)
    (hq : W₁.resCard = W₂.resCard) (hF : W₁.frobOp = W₂.frobOp) (hN : W₁.monoOp = W₂.monoOp) :
    W₁ = W₂ := by
  cases W₁
  cases W₂
  subst hL hq hF hN
  rfl
/-- Direct sum of two Weil–Deligne parameters, inheriting `(W₁.primeL, W₁.resCard)` from `W₁`. -/
def WeilDeligneRep.prod (W₁ : WeilDeligneRep K V₁) (W₂ : WeilDeligneRep K V₂) :
    WeilDeligneRep K (V₁ × V₂) :=
  ⟨W₁.primeL, W₁.resCard, W₁.frobOp.prodMap W₂.frobOp, W₁.monoOp.prodMap W₂.monoOp⟩
/-- Projection of `frobOp` on a direct-sum Weil–Deligne representation. -/
@[scoped simp] theorem prod_frobOp (W₁ : WeilDeligneRep K V₁) (W₂ : WeilDeligneRep K V₂) :
    (W₁.prod W₂).frobOp = W₁.frobOp.prodMap W₂.frobOp := rfl
/-- Projection of `monoOp` on a direct-sum Weil–Deligne representation. -/
@[scoped simp] theorem prod_monoOp (W₁ : WeilDeligneRep K V₁) (W₂ : WeilDeligneRep K V₂) :
    (W₁.prod W₂).monoOp = W₁.monoOp.prodMap W₂.monoOp := rfl
/-- Monodromy-forgetting (`N = 0`) collapse retaining `(primeL, resCard, frobOp)` unchanged. -/
def zeroMonoCollapse (W : WeilDeligneRep K V) : WeilDeligneRep K V :=
  ⟨W.primeL, W.resCard, W.frobOp, 0⟩
/-- The `N = 0` collapse preserves `primeL`. -/
@[scoped simp] theorem zeroMonoCollapse_primeL (W : WeilDeligneRep K V) :
    (zeroMonoCollapse W).primeL = W.primeL := rfl
/-- The `N = 0` collapse preserves `resCard`. -/
@[scoped simp] theorem zeroMonoCollapse_resCard (W : WeilDeligneRep K V) :
    (zeroMonoCollapse W).resCard = W.resCard := rfl
/-- The `N = 0` collapse preserves `frobOp`. -/
@[scoped simp] theorem zeroMonoCollapse_frobOp (W : WeilDeligneRep K V) :
    (zeroMonoCollapse W).frobOp = W.frobOp := rfl
/-- The `N = 0` collapse sets `monoOp` to `0`. -/
@[scoped simp] theorem zeroMonoCollapse_monoOp (W : WeilDeligneRep K V) :
    (zeroMonoCollapse W).monoOp = 0 := rfl
/-- Tame `w ∤ ℓ` arithmetic admissibility: odd prime `3 ≤ ℓ`, `2 ≤ q_w`, and `gcd(ℓ, q_w) = 1`. -/
def IsTameArith (W : WeilDeligneRep K V) : Prop :=
  Nat.Prime W.primeL ∧ 3 ≤ W.primeL ∧ 2 ≤ W.resCard ∧ Nat.Coprime W.primeL W.resCard
/-- Weil–Deligne operator axioms: `Φ ∘ N = q_w • (N ∘ Φ)` and `N ^ dim_K(V) = 0`. -/
def IsWeylMono (W : WeilDeligneRep K V) : Prop :=
  W.frobOp.comp W.monoOp = (W.resCard : K) • (W.monoOp.comp W.frobOp) ∧
    W.monoOp ^ (Module.finrank K V) = 0
/-- Frobenius-semisimplified `(Φ, N)` admissibility in rank `n ≥ 2` (`IsTameArith`, semisimple
`frobOp` without requiring invertibility, and `IsWeylMono`). -/
def IsFrobSemisimple (W : WeilDeligneRep K V) : Prop :=
  2 ≤ Module.finrank K V ∧ IsTameArith W ∧ Module.End.IsSemisimple W.frobOp ∧ IsWeylMono W
/-- Under `IsTameArith W`, the local residue cardinality `resCard` is nonzero. -/
theorem IsTameArith.resCard_ne_zero {W : WeilDeligneRep K V} (h : IsTameArith W) :
    W.resCard ≠ 0 := by
  have h2 : 2 ≤ W.resCard := h.2.2.1
  omega
/-- Iterated Weil–Deligne commutation `Φ ∘ N^r = q_w^r • (N^r ∘ Φ)` for every `r : ℕ`. -/
theorem frobOp_comp_monoOp_pow (W : WeilDeligneRep K V)
    (hcomm : W.frobOp.comp W.monoOp = (W.resCard : K) • (W.monoOp.comp W.frobOp)) (r : ℕ) :
    W.frobOp.comp (W.monoOp ^ r) = ((W.resCard : K) ^ r) • ((W.monoOp ^ r).comp W.frobOp) := by
  induction r with
  | zero => exact LinearMap.ext fun _ => by simp
  | succ r ih =>
    have hp1 : W.monoOp ^ (r + 1) = W.monoOp.comp (W.monoOp ^ r) := by
      rw [pow_succ', Module.End.mul_eq_comp]
    calc
      W.frobOp.comp (W.monoOp ^ (r + 1))
          = ((W.resCard : K) • (W.monoOp.comp W.frobOp)).comp (W.monoOp ^ r) := by
              rw [hp1, ← LinearMap.comp_assoc, hcomm]
      _ = (W.resCard : K) •
            (W.monoOp.comp (((W.resCard : K) ^ r) • ((W.monoOp ^ r).comp W.frobOp))) := by
              rw [LinearMap.smul_comp, LinearMap.comp_assoc, ih]
      _ = ((W.resCard : K) ^ (r + 1)) • ((W.monoOp ^ (r + 1)).comp W.frobOp) := by
              rw [LinearMap.comp_smul, smul_smul, ← pow_succ', hp1, LinearMap.comp_assoc]
/-- Intertwining predicate for a linear equivalence `e : V₁ ≃ₗ[K] V₂` between `(Φ, N)`
parameters. -/
def IsWdMap (W₁ : WeilDeligneRep K V₁) (W₂ : WeilDeligneRep K V₂) (e : V₁ ≃ₗ[K] V₂) : Prop :=
  W₁.primeL = W₂.primeL ∧ W₁.resCard = W₂.resCard ∧
    e.toLinearMap.comp W₁.frobOp = W₂.frobOp.comp e.toLinearMap ∧
    e.toLinearMap.comp W₁.monoOp = W₂.monoOp.comp e.toLinearMap
/-- Isomorphism relation between `(Φ, N)` Weil–Deligne parameters. -/
def WdEquiv (W₁ : WeilDeligneRep K V₁) (W₂ : WeilDeligneRep K V₂) : Prop :=
  ∃ e : V₁ ≃ₗ[K] V₂, IsWdMap W₁ W₂ e
/-- Equivalence relation intertwining `frobOp` (and arithmetic parameters) while ignoring
`monoOp`. -/
def WeilOnlyEquiv (W₁ : WeilDeligneRep K V₁) (W₂ : WeilDeligneRep K V₂) : Prop :=
  ∃ e : V₁ ≃ₗ[K] V₂, W₁.primeL = W₂.primeL ∧ W₁.resCard = W₂.resCard ∧
    e.toLinearMap.comp W₁.frobOp = W₂.frobOp.comp e.toLinearMap
private theorem intertwine_symm {e : V₁ ≃ₗ[K] V₂} {f₁ : V₁ →ₗ[K] V₁} {f₂ : V₂ →ₗ[K] V₂}
    (hf : e.toLinearMap.comp f₁ = f₂.comp e.toLinearMap) :
    e.symm.toLinearMap.comp f₂ = f₁.comp e.symm.toLinearMap :=
  LinearMap.ext fun y => e.injective <| by
    simpa [LinearMap.comp_apply, e.apply_symm_apply] using (LinearMap.congr_fun hf (e.symm y)).symm
private theorem intertwine_trans {e₁₂ : V₁ ≃ₗ[K] V₂} {e₂₃ : V₂ ≃ₗ[K] V₃}
    {f₁ : V₁ →ₗ[K] V₁} {f₂ : V₂ →ₗ[K] V₂} {f₃ : V₃ →ₗ[K] V₃}
    (h₁ : e₁₂.toLinearMap.comp f₁ = f₂.comp e₁₂.toLinearMap)
    (h₂ : e₂₃.toLinearMap.comp f₂ = f₃.comp e₂₃.toLinearMap) :
    (e₁₂.trans e₂₃).toLinearMap.comp f₁ = f₃.comp (e₁₂.trans e₂₃).toLinearMap :=
  LinearMap.ext fun x => by
    have a := LinearMap.congr_fun h₁ x
    have b := LinearMap.congr_fun h₂ (e₁₂ x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply] at a b ⊢
    rw [a, b]
/-- The identity linear equivalence is an `IsWdMap` intertwiner. -/
theorem IsWdMap.refl (W : WeilDeligneRep K V) : IsWdMap W W (LinearEquiv.refl K V) :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- Symmetry of `IsWdMap` along `e.symm`. -/
theorem IsWdMap.symm {W₁ : WeilDeligneRep K V₁} {W₂ : WeilDeligneRep K V₂}
    {e : V₁ ≃ₗ[K] V₂} (he : IsWdMap W₁ W₂ e) : IsWdMap W₂ W₁ e.symm :=
  ⟨he.1.symm, he.2.1.symm, intertwine_symm he.2.2.1, intertwine_symm he.2.2.2⟩
/-- Transitivity of `IsWdMap` along `e₁₂.trans e₂₃`. -/
theorem IsWdMap.trans {W₁ : WeilDeligneRep K V₁} {W₂ : WeilDeligneRep K V₂}
    {W₃ : WeilDeligneRep K V₃} {e₁₂ : V₁ ≃ₗ[K] V₂} {e₂₃ : V₂ ≃ₗ[K] V₃}
    (h₁ : IsWdMap W₁ W₂ e₁₂) (h₂ : IsWdMap W₂ W₃ e₂₃) : IsWdMap W₁ W₃ (e₁₂.trans e₂₃) :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, intertwine_trans h₁.2.2.1 h₂.2.2.1,
    intertwine_trans h₁.2.2.2 h₂.2.2.2⟩
/-- Reflexivity of `WdEquiv`. -/
theorem WdEquiv.refl (W : WeilDeligneRep K V) : WdEquiv W W := ⟨LinearEquiv.refl K V, .refl W⟩
/-- Symmetry of `WdEquiv`. -/
theorem WdEquiv.symm {W₁ : WeilDeligneRep K V₁} {W₂ : WeilDeligneRep K V₂}
    (h : WdEquiv W₁ W₂) : WdEquiv W₂ W₁ := let ⟨e, he⟩ := h
  ⟨e.symm, he.symm⟩
/-- Transitivity of `WdEquiv`. -/
theorem WdEquiv.trans {W₁ : WeilDeligneRep K V₁} {W₂ : WeilDeligneRep K V₂}
    {W₃ : WeilDeligneRep K V₃} (h₁ : WdEquiv W₁ W₂) (h₂ : WdEquiv W₂ W₃) : WdEquiv W₁ W₃ := by
  rcases h₁ with ⟨e₁, he₁⟩
  rcases h₂ with ⟨e₂, he₂⟩
  exact ⟨e₁.trans e₂, he₁.trans he₂⟩
/-- Every `WdEquiv` implies `WeilOnlyEquiv`. -/
theorem WdEquiv.toWeilOnlyEquiv {W₁ : WeilDeligneRep K V₁} {W₂ : WeilDeligneRep K V₂}
    (h : WdEquiv W₁ W₂) : WeilOnlyEquiv W₁ W₂ := by
  rcases h with ⟨e, hL, hq, hF, _⟩
  exact ⟨e, hL, hq, hF⟩
private theorem conj_comp_eq (e : V₁ ≃ₗ[K] V₂) (f g : V₁ →ₗ[K] V₁) :
    e.conj (f.comp g) = (e.conj f).comp (e.conj g) :=
  LinearMap.ext fun _ => by simp [LinearEquiv.conj_apply]
private theorem conj_of_intertwine {e : V₁ ≃ₗ[K] V₂} {f₁ : V₁ →ₗ[K] V₁} {f₂ : V₂ →ₗ[K] V₂}
    (hf : e.toLinearMap.comp f₁ = f₂.comp e.toLinearMap) : e.conj f₁ = f₂ :=
  LinearMap.ext fun y => by
    have hx := LinearMap.congr_fun hf (e.symm y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply] at hx
    simp [LinearEquiv.conj_apply, hx]
/-- Conjugation formula `e.conj W₁.frobOp = W₂.frobOp` under `IsWdMap`. -/
theorem IsWdMap.conj_frobOp {W₁ : WeilDeligneRep K V₁} {W₂ : WeilDeligneRep K V₂}
    {e : V₁ ≃ₗ[K] V₂} (he : IsWdMap W₁ W₂ e) : e.conj W₁.frobOp = W₂.frobOp :=
  conj_of_intertwine he.2.2.1
/-- Conjugation formula `e.conj W₁.monoOp = W₂.monoOp` under `IsWdMap`. -/
theorem IsWdMap.conj_monoOp {W₁ : WeilDeligneRep K V₁} {W₂ : WeilDeligneRep K V₂}
    {e : V₁ ≃ₗ[K] V₂} (he : IsWdMap W₁ W₂ e) : e.conj W₁.monoOp = W₂.monoOp :=
  conj_of_intertwine he.2.2.2
/-- Conjugation formula `e.conj (W₁.monoOp ^ r) = W₂.monoOp ^ r` for every `r : ℕ`. -/
theorem IsWdMap.conj_monoOp_pow {W₁ : WeilDeligneRep K V₁} {W₂ : WeilDeligneRep K V₂}
    {e : V₁ ≃ₗ[K] V₂} (he : IsWdMap W₁ W₂ e) (r : ℕ) : e.conj (W₁.monoOp ^ r) = W₂.monoOp ^ r := by
  induction r with
  | zero => exact LinearMap.ext fun _ => by simp [LinearEquiv.conj_apply]
  | succ r ih =>
    rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      conj_comp_eq, he.conj_monoOp, ih]
private theorem isSemisimple_conj (e : V₁ ≃ₗ[K] V₂) {f : Module.End K V₁}
    (hf : Module.End.IsSemisimple f) : Module.End.IsSemisimple (e.conj f) := by
  rw [Module.End.isSemisimple_iff] at hf ⊢
  intro p hp
  have hp' : Submodule.map e.symm.toLinearMap p ∈ f.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule] at hp ⊢
    rintro _ ⟨y, hy, rfl⟩
    exact Submodule.mem_map.mpr ⟨(e.conj f) y, hp hy, by simp [LinearEquiv.conj_apply]⟩
  rcases hf (Submodule.map e.symm.toLinearMap p) hp' with ⟨q, hq_inv, hcompl⟩
  refine ⟨Submodule.map e.toLinearMap q, ?_, disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rw [Module.End.mem_invtSubmodule] at hq_inv ⊢
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.mem_map.mpr ⟨f x, hq_inv hx, by simp [LinearEquiv.conj_apply]⟩
  · ext y
    simp only [Submodule.mem_inf, Submodule.mem_bot, Submodule.mem_map, LinearEquiv.coe_coe]
    refine ⟨?_, fun hy0 => hy0 ▸ ⟨p.zero_mem, 0, q.zero_mem, map_zero e⟩⟩
    rintro ⟨hy, x, hx, rfl⟩
    have hx0 : x ∈ (⊥ : Submodule K V₁) := hcompl.disjoint.eq_bot ▸
      ⟨Submodule.mem_map.mpr ⟨e x, hy, e.symm_apply_apply x⟩, hx⟩
    rw [Submodule.mem_bot] at hx0
    rw [hx0, map_zero]
  · ext y
    simp only [Submodule.mem_top, iff_true]
    have htop : e.symm y ∈ Submodule.map e.symm.toLinearMap p ⊔ q :=
      hcompl.codisjoint.eq_top.symm ▸ trivial
    rcases Submodule.mem_sup.mp htop with ⟨_, ⟨z, hz, rfl⟩, w, hw, huw⟩
    exact Submodule.mem_sup.mpr ⟨z, hz, e w, Submodule.mem_map.mpr ⟨w, hw, rfl⟩,
      by simpa [map_add] using congr_arg e huw⟩
/-- Conjugation by a linear equivalence preserves `Module.End.IsSemisimple`. -/
@[scoped simp] theorem isSemisimple_conj_iff (e : V₁ ≃ₗ[K] V₂) (f : Module.End K V₁) :
    Module.End.IsSemisimple (e.conj f) ↔ Module.End.IsSemisimple f := by
  refine ⟨fun h => ?_, isSemisimple_conj e⟩
  have hc : e.symm.conj (e.conj f) = f := LinearMap.ext fun _ => by simp [LinearEquiv.conj_apply]
  simpa [hc] using isSemisimple_conj e.symm h
private theorem isFrobSemisimple_of_wdEquiv {W₁ : WeilDeligneRep K V₁} {W₂ : WeilDeligneRep K V₂}
    (h : WdEquiv W₁ W₂) (hW₁ : IsFrobSemisimple W₁) : IsFrobSemisimple W₂ := by
  rcases h with ⟨e, he⟩
  rcases hW₁ with ⟨hrank, htame, hss, hcomm, hnil⟩
  refine ⟨by rwa [← e.finrank_eq], ?_, ?_, ?_, ?_⟩
  · unfold IsTameArith at htame ⊢
    rwa [← he.1, ← he.2.1]
  · rwa [← he.conj_frobOp, isSemisimple_conj_iff]
  · rw [← he.conj_frobOp, ← he.conj_monoOp, ← he.2.1, ← conj_comp_eq, hcomm, map_smul, conj_comp_eq]
  · rw [← e.finrank_eq, ← he.conj_monoOp_pow, hnil, map_zero]
/-- `WdEquiv` preserves ambient vector-space dimension `Module.finrank`. -/
theorem WdEquiv.finrank_eq {W₁ : WeilDeligneRep K V₁} {W₂ : WeilDeligneRep K V₂}
    (h : WdEquiv W₁ W₂) : Module.finrank K V₁ = Module.finrank K V₂ := by
  rcases h with ⟨e, _⟩
  exact e.finrank_eq
/-- `WdEquiv` preserves `IsFrobSemisimple`. -/
theorem WdEquiv.isFrobSemisimple_iff {W₁ : WeilDeligneRep K V₁} {W₂ : WeilDeligneRep K V₂}
    (h : WdEquiv W₁ W₂) : IsFrobSemisimple W₁ ↔ IsFrobSemisimple W₂ :=
  ⟨isFrobSemisimple_of_wdEquiv h, isFrobSemisimple_of_wdEquiv h.symm⟩
/-- `WdEquiv` preserves `LinearMap.charpoly` of the Frobenius endomorphism `frobOp`. -/
theorem WdEquiv.charpoly_frobOp_eq [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    {W₁ : WeilDeligneRep K V₁} {W₂ : WeilDeligneRep K V₂} (h : WdEquiv W₁ W₂) :
    W₁.frobOp.charpoly = W₂.frobOp.charpoly := by
  rcases h with ⟨e, he⟩
  rw [← he.conj_frobOp, e.charpoly_conj]
/-- Kernel equivalence `ker f₁ ≃ₗ[K] ker f₂` induced by an intertwining equivalence `e`. -/
def kerIntertwine {f₁ : V₁ →ₗ[K] V₁} {f₂ : V₂ →ₗ[K] V₂} (e : V₁ ≃ₗ[K] V₂)
    (hf : e.conj f₁ = f₂) : LinearMap.ker f₁ ≃ₗ[K] LinearMap.ker f₂ where
  toFun x := ⟨e x.1, by
    have hy := LinearMap.congr_fun hf (e x.1)
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      e.symm_apply_apply] at hy
    rw [LinearMap.mem_ker, ← hy, LinearMap.mem_ker.mp x.2, map_zero]⟩
  invFun y := ⟨e.symm y.1, by
    have hx := LinearMap.congr_fun hf y.1
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] at hx
    exact LinearMap.mem_ker.mpr (e.injective (by rw [hx, LinearMap.mem_ker.mp y.2, map_zero]))⟩
  map_add' x₁ x₂ := Subtype.ext (map_add e x₁.1 x₂.1)
  map_smul' c x := Subtype.ext (map_smul e c x.1)
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
/-- Restriction of an intertwining equivalence `e` to nilpotent kernels `ker (monoOp ^ r)`. -/
def IsWdMap.kerPowEquiv {W₁ : WeilDeligneRep K V₁} {W₂ : WeilDeligneRep K V₂}
    {e : V₁ ≃ₗ[K] V₂} (he : IsWdMap W₁ W₂ e) (r : ℕ) :
    LinearMap.ker (W₁.monoOp ^ r) ≃ₗ[K] LinearMap.ker (W₂.monoOp ^ r) :=
  kerIntertwine e (he.conj_monoOp_pow r)
/-- `WdEquiv` preserves all nilpotent monodromy kernel dimensions `dim_K ker(N^r)` (`∀ r : ℕ`). -/
theorem WdEquiv.finrank_ker_monoOp_pow {W₁ : WeilDeligneRep K V₁} {W₂ : WeilDeligneRep K V₂}
    (h : WdEquiv W₁ W₂) (r : ℕ) :
    Module.finrank K (LinearMap.ker (W₁.monoOp ^ r)) =
      Module.finrank K (LinearMap.ker (W₂.monoOp ^ r)) := by
  rcases h with ⟨e, he⟩
  exact (he.kerPowEquiv r).finrank_eq
/-- `WdEquiv` preserves vanishing of the monodromy operator (`W₁.monoOp = 0 ↔ W₂.monoOp = 0`). -/
theorem WdEquiv.monoOp_eq_zero_iff {W₁ : WeilDeligneRep K V₁} {W₂ : WeilDeligneRep K V₂}
    (h : WdEquiv W₁ W₂) : W₁.monoOp = 0 ↔ W₂.monoOp = 0 := by
  rcases h with ⟨e, he⟩
  rw [← he.conj_monoOp]
  refine ⟨fun h0 => by rw [h0, map_zero], fun h0 => LinearMap.ext fun x => ?_⟩
  have hy := LinearMap.congr_fun h0 (e x)
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    e.symm_apply_apply, LinearMap.zero_apply] at hy
  exact e.injective (by simp [hy])
/-- Every Weil–Deligne representation satisfies `WeilOnlyEquiv` with `zeroMonoCollapse`. -/
theorem weilOnlyEquiv_zeroMono (W : WeilDeligneRep K V) : WeilOnlyEquiv W (zeroMonoCollapse W) :=
  ⟨LinearEquiv.refl K V, rfl, rfl, rfl⟩
/-- Strict refinement of `WdEquiv` over `WeilOnlyEquiv`: `monoOp ≠ 0` forbids `zeroMonoCollapse`. -/
theorem not_wdEquiv_zeroMono {W : WeilDeligneRep K V} (hN : W.monoOp ≠ 0) :
    ¬ WdEquiv W (zeroMonoCollapse W) :=
  fun hEq => hN ((hEq.monoOp_eq_zero_iff).mpr rfl)
end WeilDeligneFoundations
/-! ### 2. Harris–Taylor Half-Integral Normalization & Conjugate-Self-Dual CM Compatibility -/
section HarrisTaylorNormalization
variable {K V V₁ V₂ : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
/-- Harris–Taylor Frobenius scaling factor `qHalf ^ (1 - (n : ℤ))` via `Units.mk0`. -/
def htScale (n : ℕ) (qHalf : K) (hq : qHalf ≠ 0) : K :=
  (((Units.mk0 qHalf hq) ^ ((1 : ℤ) - (n : ℤ)) : Kˣ) : K)
/-- The Harris–Taylor scaling scalar `htScale n qHalf hq` is always nonzero. -/
theorem htScale_ne_zero (n : ℕ) (qHalf : K) (hq : qHalf ≠ 0) : htScale n qHalf hq ≠ 0 :=
  Units.ne_zero _
/-- Square identity `(htScale n qHalf hq) ^ 2 = q_w ^ (1 - (n : ℤ))` whenever `qHalf ^ 2 = q_w`. -/
theorem htScale_sq_eq (n : ℕ) {qHalf : K} (hq : qHalf ≠ 0)
    {qCard : ℕ} (hsq : qHalf ^ 2 = (qCard : K)) (hqC : (qCard : K) ≠ 0) :
    (htScale n qHalf hq) ^ 2 = (((Units.mk0 (qCard : K) hqC) ^ ((1 : ℤ) - (n : ℤ)) : Kˣ) : K) := by
  unfold htScale
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_mk0,
    ← zpow_natCast, ← zpow_mul, mul_comm ((1 : ℤ) - (n : ℤ)) (2 : ℕ), zpow_mul, zpow_natCast, hsq]
/-- Harris–Taylor half-integral twist scaling `frobOp` by `qHalf ^ (1 - (n : ℤ))`. -/
noncomputable def htNormalize (W : WeilDeligneRep K V) (qHalf : K) (hq : qHalf ≠ 0) :
    WeilDeligneRep K V :=
  ⟨W.primeL, W.resCard, htScale (Module.finrank K V) qHalf hq • W.frobOp, W.monoOp⟩
/-- `htNormalize` preserves `primeL`. -/
@[scoped simp] theorem htNormalize_primeL (W : WeilDeligneRep K V) (qHalf : K) (hq : qHalf ≠ 0) :
    (htNormalize W qHalf hq).primeL = W.primeL := rfl
/-- `htNormalize` preserves `resCard`. -/
@[scoped simp] theorem htNormalize_resCard (W : WeilDeligneRep K V) (qHalf : K) (hq : qHalf ≠ 0) :
    (htNormalize W qHalf hq).resCard = W.resCard := rfl
/-- `htNormalize` scales `frobOp` by `htScale (Module.finrank K V) qHalf hq`. -/
@[scoped simp] theorem htNormalize_frobOp (W : WeilDeligneRep K V) (qHalf : K) (hq : qHalf ≠ 0) :
    (htNormalize W qHalf hq).frobOp = htScale (Module.finrank K V) qHalf hq • W.frobOp := rfl
/-- `htNormalize` leaves `monoOp` identically unchanged. -/
@[scoped simp] theorem htNormalize_monoOp (W : WeilDeligneRep K V) (qHalf : K) (hq : qHalf ≠ 0) :
    (htNormalize W qHalf hq).monoOp = W.monoOp := rfl
/-- `htNormalize` preserves `Φ ∘ N = q_w • (N ∘ Φ)` identically. -/
theorem htNormalize_comm (W : WeilDeligneRep K V) (qHalf : K) (hq : qHalf ≠ 0) :
    (htNormalize W qHalf hq).frobOp.comp (htNormalize W qHalf hq).monoOp =
        ((htNormalize W qHalf hq).resCard : K) •
          ((htNormalize W qHalf hq).monoOp.comp (htNormalize W qHalf hq).frobOp) ↔
      W.frobOp.comp W.monoOp = (W.resCard : K) • (W.monoOp.comp W.frobOp) := by
  simp only [htNormalize_frobOp, htNormalize_monoOp, htNormalize_resCard,
    LinearMap.smul_comp, LinearMap.comp_smul, smul_comm ((W.resCard : K))]
  exact smul_right_inj (htScale_ne_zero (Module.finrank K V) qHalf hq)
/-- `htNormalize` preserves `IsFrobSemisimple`. -/
theorem isFrobSemisimple_htNorm_iff (W : WeilDeligneRep K V) (qHalf : K) (hq : qHalf ≠ 0) :
    IsFrobSemisimple (htNormalize W qHalf hq) ↔ IsFrobSemisimple W := by
  have hcomm := htNormalize_comm W qHalf hq
  unfold IsFrobSemisimple IsTameArith IsWeylMono
  rw [hcomm, htNormalize_primeL, htNormalize_resCard, htNormalize_monoOp, htNormalize_frobOp,
    Module.End.IsSemisimple_smul_iff (htScale_ne_zero (Module.finrank K V) qHalf hq)]
/-- `htNormalize` is functorial with respect to `WdEquiv`. -/
theorem WdEquiv.htNormalize {W₁ : WeilDeligneRep K V₁} {W₂ : WeilDeligneRep K V₂}
    (h : WdEquiv W₁ W₂) (qHalf : K) (hq : qHalf ≠ 0) :
    WdEquiv (TameLocalCompatibility.htNormalize W₁ qHalf hq)
      (TameLocalCompatibility.htNormalize W₂ qHalf hq) := by
  rcases h with ⟨e, hL, hres, hF, hN⟩
  refine ⟨e, hL, hres, ?_, hN⟩
  simp only [htNormalize_frobOp, e.finrank_eq, LinearMap.comp_smul, LinearMap.smul_comp, hF]
private theorem eval_charpoly_smul [FiniteDimensional K V] (c μ : K) (f : V →ₗ[K] V) :
    Polynomial.eval (c * μ) (c • f).charpoly =
      c ^ (Module.finrank K V) * Polynomial.eval μ f.charpoly := by
  classical
  let b := Module.Free.chooseBasis K V
  rw [LinearMap.charpoly_def, LinearMap.charpoly_def, map_smul,
    Matrix.eval_charpoly, Matrix.eval_charpoly]
  have hsc : Matrix.scalar (Module.Free.ChooseBasisIndex K V) (c * μ) -
      c • (LinearMap.toMatrix b b) f =
        c • (Matrix.scalar (Module.Free.ChooseBasisIndex K V) μ - (LinearMap.toMatrix b b) f) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.scalar_apply, mul_sub]
    · simp [Matrix.scalar_apply, hij]
  rw [hsc, Matrix.det_smul, Module.finrank_eq_card_chooseBasisIndex]
/-- Multiplicative shift of Frobenius characteristic roots under `htNormalize`. -/
theorem isRoot_charpoly_htNorm_iff [FiniteDimensional K V] (W : WeilDeligneRep K V)
    (qHalf : K) (hq : qHalf ≠ 0) (μ : K) :
    Polynomial.IsRoot (htNormalize W qHalf hq).frobOp.charpoly
        (htScale (Module.finrank K V) qHalf hq * μ) ↔
      Polynomial.IsRoot W.frobOp.charpoly μ := by
  rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def, htNormalize_frobOp,
    eval_charpoly_smul, mul_eq_zero]
  refine ⟨?_, Or.inr⟩
  rintro (hpow | hroot)
  · exact absurd hpow (pow_ne_zero _ (htScale_ne_zero (Module.finrank K V) qHalf hq))
  · exact hroot
/-- Contragredient `(Φ, N)` parameter on `Module.Dual K V` using an explicit inverse `frobInv` of
`Φ` and `-N*`. -/
def dualWd (W : WeilDeligneRep K V) (frobInv : V →ₗ[K] V) : WeilDeligneRep K (Module.Dual K V) :=
  ⟨W.primeL, W.resCard, frobInv.dualMap, -W.monoOp.dualMap⟩
/-- Unramified geometric cyclotomic power twist `W ⊗ ε_ℓ^m` scaling `frobOp` by `q_w ^ m`. -/
def cycTwist (W : WeilDeligneRep K V) (m : ℤ) (hq : (W.resCard : K) ≠ 0) : WeilDeligneRep K V :=
  ⟨W.primeL, W.resCard, (((Units.mk0 (W.resCard : K) hq) ^ m : Kˣ) : K) • W.frobOp, W.monoOp⟩
/-- Projection of `frobOp` on `cycTwist`. -/
@[scoped simp] theorem cycTwist_frobOp (W : WeilDeligneRep K V) (m : ℤ)
    (hq : (W.resCard : K) ≠ 0) :
    (cycTwist W m hq).frobOp = (((Units.mk0 (W.resCard : K) hq) ^ m : Kˣ) : K) • W.frobOp := rfl
/-- Projection of `monoOp` on `cycTwist`. -/
@[scoped simp] theorem cycTwist_monoOp (W : WeilDeligneRep K V) (m : ℤ)
    (hq : (W.resCard : K) ≠ 0) : (cycTwist W m hq).monoOp = W.monoOp := rfl
/-- Automorphic conjugate-contragredient pairing predicate `W_c ≃_WD W^∨`. -/
def IsDualPair (Wc W : WeilDeligneRep K V) : Prop :=
  ∃ frobInv : V →ₗ[K] V,
    W.frobOp.comp frobInv = LinearMap.id ∧
      frobInv.comp W.frobOp = LinearMap.id ∧ WdEquiv Wc (dualWd W frobInv)
private theorem finrank_dual_eq [FiniteDimensional K V] :
    Module.finrank K (Module.Dual K V) = Module.finrank K V := by
  classical
  exact ((Module.Free.chooseBasis K V).toDualEquiv).finrank_eq.symm
private theorem finrank_ker_dualMap [FiniteDimensional K V] (f : V →ₗ[K] V) :
    Module.finrank K (LinearMap.ker f.dualMap) = Module.finrank K (LinearMap.ker f) := by
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range f)
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  rw [← LinearMap.ker_dualMap_eq_dualAnnihilator_range] at h1
  omega
/-- Every nilpotent kernel dimension of `dualWd W frobInv` equals that of `W`. -/
theorem finrank_ker_dualWd_pow [FiniteDimensional K V] (W : WeilDeligneRep K V)
    (frobInv : V →ₗ[K] V) (r : ℕ) :
    Module.finrank K (LinearMap.ker ((dualWd W frobInv).monoOp ^ r)) =
      Module.finrank K (LinearMap.ker (W.monoOp ^ r)) := by
  have hpow : (dualWd W frobInv).monoOp ^ r = ((-1 : K) ^ r) • (W.monoOp ^ r).dualMap := by
    induction r with
    | zero => exact LinearMap.ext fun _ => LinearMap.ext fun _ => by simp
    | succ r ih =>
      rw [pow_succ', Module.End.mul_eq_comp, ih]
      refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
      have hp : (W.monoOp * W.monoOp ^ r) v = (W.monoOp ^ r) (W.monoOp v) := by
        rw [← pow_succ', pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply]
      simp only [dualWd, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply,
        LinearMap.dualMap_apply, pow_succ', hp]
      ring
  have hne : ((-1 : K) ^ r) ≠ 0 := pow_ne_zero r (neg_ne_zero.mpr one_ne_zero)
  have hker : LinearMap.ker (((-1 : K) ^ r) • (W.monoOp ^ r).dualMap) =
      LinearMap.ker (W.monoOp ^ r).dualMap := by
    ext φ
    simp [LinearMap.mem_ker, hne]
  rw [hpow, hker, finrank_ker_dualMap]
/-- Harris–Taylor contragredient identity twisting `dualWd (htNormalize W ...)` by `q_w^{1 - n}`. -/
theorem htNormalize_dualWd_eq [FiniteDimensional K V] (W : WeilDeligneRep K V)
    (frobInv : V →ₗ[K] V) (qHalf : K) (hq : qHalf ≠ 0) (hqC : (W.resCard : K) ≠ 0)
    (hsq : qHalf ^ 2 = (W.resCard : K)) :
    htNormalize (dualWd W frobInv) qHalf hq =
      cycTwist (dualWd (htNormalize W qHalf hq) ((htScale (Module.finrank K V) qHalf hq)⁻¹ •
        frobInv)) ((1 : ℤ) - (Module.finrank K V : ℤ)) hqC := by
  refine WeilDeligneRep.ext rfl rfl (LinearMap.ext fun φ => LinearMap.ext fun v => ?_) rfl
  simp only [htNormalize, dualWd, cycTwist, finrank_dual_eq, LinearMap.smul_apply,
    LinearMap.dualMap_apply, map_smul, smul_smul]
  have hsc := htScale_sq_eq (Module.finrank K V) hq hsq hqC
  have hnz := htScale_ne_zero (Module.finrank K V) qHalf hq
  have hmul : (((Units.mk0 (W.resCard : K) hqC) ^ ((1 : ℤ) - (Module.finrank K V : ℤ)) : Kˣ) : K) *
      (htScale (Module.finrank K V) qHalf hq)⁻¹ = htScale (Module.finrank K V) qHalf hq := by
    rw [← hsc, sq, mul_assoc, mul_inv_cancel₀ hnz, mul_one]
  rw [hmul]
/-- Clozel–Harris–Taylor conjugate-dual reflection `r^c ≃ r^∨ ⊗ ε_ℓ^{1 - n}` under `WdEquiv`. -/
theorem wdEquiv_htNorm_conj_dual [FiniteDimensional K V] {Wc W : WeilDeligneRep K V}
    {frobInv : V →ₗ[K] V} (hdual : WdEquiv Wc (dualWd W frobInv)) (qHalf : K) (hq : qHalf ≠ 0)
    (hqC : (W.resCard : K) ≠ 0) (hsq : qHalf ^ 2 = (W.resCard : K)) :
    WdEquiv (htNormalize Wc qHalf hq)
      (cycTwist (dualWd (htNormalize W qHalf hq) ((htScale (Module.finrank K V) qHalf hq)⁻¹ •
        frobInv)) ((1 : ℤ) - (Module.finrank K V : ℤ)) hqC) := by
  have h1 := hdual.htNormalize qHalf hq
  rwa [htNormalize_dualWd_eq W frobInv qHalf hq hqC hsq] at h1
end HarrisTaylorNormalization
/-! ### 3. Monodromy-Filtered Local Euler Polynomials, Ramified Drop, & Conductor Invariance -/
section MonodromyEulerAndConductor
variable {K V V₁ V₂ : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
/-- Monodromy-invariant subspace `V^{N = 0} := ker(W.monoOp)`. -/
def monoKernel (W : WeilDeligneRep K V) : Submodule K V := LinearMap.ker W.monoOp
/-- Membership in `monoKernel W` is equivalent to `W.monoOp x = 0`. -/
@[scoped simp] theorem mem_monoKernel_iff (W : WeilDeligneRep K V) (x : V) :
    x ∈ monoKernel W ↔ W.monoOp x = 0 := Iff.rfl
/-- `htNormalize` leaves `monoKernel` identically unchanged. -/
@[scoped simp] theorem monoKernel_htNormalize (W : WeilDeligneRep K V) (qHalf : K)
    (hq : qHalf ≠ 0) : monoKernel (htNormalize W qHalf hq) = monoKernel W := rfl
/-- Under `Φ ∘ N = q_w • (N ∘ Φ)` in characteristic zero (`q_w ≠ 0`), `monoKernel` is `Φ`-stable. -/
theorem frobOp_mapsTo_monoKernel [CharZero K] (W : WeilDeligneRep K V) (hq : W.resCard ≠ 0)
    (hcomm : W.frobOp.comp W.monoOp = (W.resCard : K) • (W.monoOp.comp W.frobOp)) :
    ∀ x ∈ monoKernel W, W.frobOp x ∈ monoKernel W := by
  intro x hx
  rw [mem_monoKernel_iff] at hx ⊢
  have hc := LinearMap.congr_fun hcomm x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, hx, map_zero] at hc
  exact (smul_eq_zero.mp hc.symm).resolve_left (Nat.cast_ne_zero.mpr hq)
/-- Restricted Frobenius endomorphism `Φ|_{V^{N = 0}}` on `monoKernel W`, defaulting to `0` if
`monoKernel W` is not `W.frobOp`-invariant. -/
noncomputable def frobOnKer (W : WeilDeligneRep K V) : monoKernel W →ₗ[K] monoKernel W := by
  classical
  exact if h : ∀ x ∈ monoKernel W, W.frobOp x ∈ monoKernel W then W.frobOp.restrict h else 0
/-- Coercion of `frobOnKer W` whenever `monoKernel W` is `W.frobOp`-invariant. -/
theorem coe_frobOnKer_of_mapsTo {W : WeilDeligneRep K V}
    (h : ∀ x ∈ monoKernel W, W.frobOp x ∈ monoKernel W) (x : monoKernel W) :
    ((frobOnKer W x : monoKernel W) : V) = W.frobOp x.1 := by
  unfold frobOnKer
  split_ifs
  rfl
/-- Under `IsFrobSemisimple W`, `frobOnKer W` restricts `W.frobOp` and remains semisimple. -/
theorem isSemisimple_frobOnKer [CharZero K] {W : WeilDeligneRep K V} (hW : IsFrobSemisimple W) :
    Module.End.IsSemisimple (frobOnKer W) ∧
      ∀ x : monoKernel W, ((frobOnKer W x : monoKernel W) : V) = W.frobOp x.1 := by
  have hm := frobOp_mapsTo_monoKernel W hW.2.1.resCard_ne_zero hW.2.2.2.1
  refine ⟨?_, coe_frobOnKer_of_mapsTo hm⟩
  unfold frobOnKer
  split_ifs
  exact hW.2.2.1.restrict hm
/-- Inverse local Euler polynomial `det(I - X · Φ|_{V^{N = 0}}) ∈ K[X]`. -/
noncomputable def invEulerPoly [FiniteDimensional K V] (W : WeilDeligneRep K V) : Polynomial K :=
  (frobOnKer W).charpoly.reverse
/-- Local `L`-factor evaluation `det(I - T · Φ|_{V^{N = 0}})⁻¹` at `T = q_w^{-s} ∈ K`. -/
noncomputable def eulerFactor [FiniteDimensional K V] (W : WeilDeligneRep K V) (T : K) : K :=
  (Polynomial.eval T (invEulerPoly W))⁻¹
/-- The constant coefficient of `invEulerPoly W` is always `1`. -/
@[scoped simp] theorem invEulerPoly_coeff_zero [FiniteDimensional K V] (W : WeilDeligneRep K V) :
    (invEulerPoly W).coeff 0 = 1 := by
  unfold invEulerPoly
  rw [Polynomial.coeff_reverse, Polynomial.revAt_zero]
  exact (LinearMap.charpoly_monic (frobOnKer W)).leadingCoeff
/-- Evaluating `invEulerPoly W` at `T = 0` yields `1`. -/
@[scoped simp] theorem eval_zero_invEulerPoly [FiniteDimensional K V] (W : WeilDeligneRep K V) :
    Polynomial.eval 0 (invEulerPoly W) = 1 := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    rw [zero_pow hb, mul_zero]
  · simp
/-- `invEulerPoly W` is never the zero polynomial. -/
theorem invEulerPoly_ne_zero [FiniteDimensional K V] (W : WeilDeligneRep K V) :
    invEulerPoly W ≠ 0 := by
  intro h0
  have hc := invEulerPoly_coeff_zero W
  rw [h0, Polynomial.coeff_zero] at hc
  exact zero_ne_one hc
/-- Reciprocal identity relating `invEulerPoly W` at `T ≠ 0` to `(frobOnKer W).charpoly`. -/
theorem eval_invEulerPoly_mul_pow [FiniteDimensional K V] (W : WeilDeligneRep K V)
    {T : K} (hT : T ≠ 0) :
    Polynomial.eval T (invEulerPoly W) * (T⁻¹) ^ Module.finrank K (monoKernel W) =
      Polynomial.eval T⁻¹ (frobOnKer W).charpoly := by
  let _ : Invertible T⁻¹ := invertibleOfNonzero (inv_ne_zero hT)
  have hrev := Polynomial.eval₂_reverse_mul_pow (RingHom.id K) T⁻¹ (frobOnKer W).charpoly
  simpa [invEulerPoly, Polynomial.eval₂_id, invOf_eq_inv, inv_inv,
    LinearMap.charpoly_natDegree] using hrev
/-- Linear equivalence `monoKernel W₁ ≃ₗ[K] monoKernel W₂` induced by `IsWdMap W₁ W₂ e`. -/
def IsWdMap.monoKerEquiv {W₁ : WeilDeligneRep K V₁} {W₂ : WeilDeligneRep K V₂}
    {e : V₁ ≃ₗ[K] V₂} (he : IsWdMap W₁ W₂ e) : monoKernel W₁ ≃ₗ[K] monoKernel W₂ :=
  kerIntertwine e he.conj_monoOp
private theorem mapsTo_monoKer_of_wd {W₁ : WeilDeligneRep K V₁} {W₂ : WeilDeligneRep K V₂}
    {e : V₁ ≃ₗ[K] V₂} (he : IsWdMap W₁ W₂ e)
    (h₁ : ∀ x ∈ monoKernel W₁, W₁.frobOp x ∈ monoKernel W₁) :
    ∀ y ∈ monoKernel W₂, W₂.frobOp y ∈ monoKernel W₂ := by
  intro y hy
  have hcF := LinearMap.congr_fun he.2.2.1 (e.symm y)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply] at hcF
  rw [← hcF]
  exact (he.monoKerEquiv ⟨W₁.frobOp (e.symm y), h₁ (e.symm y) (he.symm.monoKerEquiv ⟨y, hy⟩).2⟩).2
/-- Conjugation of `frobOnKer` along `IsWdMap.monoKerEquiv`. -/
theorem IsWdMap.conj_frobOnKer {W₁ : WeilDeligneRep K V₁} {W₂ : WeilDeligneRep K V₂}
    {e : V₁ ≃ₗ[K] V₂} (he : IsWdMap W₁ W₂ e) :
    he.monoKerEquiv.conj (frobOnKer W₁) = frobOnKer W₂ := by
  have hiff : (∀ x ∈ monoKernel W₁, W₁.frobOp x ∈ monoKernel W₁) ↔
      (∀ y ∈ monoKernel W₂, W₂.frobOp y ∈ monoKernel W₂) :=
    ⟨mapsTo_monoKer_of_wd he, mapsTo_monoKer_of_wd he.symm⟩
  refine LinearMap.ext fun y => Subtype.ext ?_
  by_cases h₁ : ∀ x ∈ monoKernel W₁, W₁.frobOp x ∈ monoKernel W₁
  · have hcF := LinearMap.congr_fun he.2.2.1 (e.symm y.1)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply] at hcF
    change e ((frobOnKer W₁ (he.monoKerEquiv.symm y)).1) = (frobOnKer W₂ y).1
    rw [coe_frobOnKer_of_mapsTo h₁, coe_frobOnKer_of_mapsTo (hiff.mp h₁)]
    exact hcF
  · have h₂ : ¬ ∀ z ∈ monoKernel W₂, W₂.frobOp z ∈ monoKernel W₂ := fun h => h₁ (hiff.mpr h)
    have hz₁ : frobOnKer W₁ = 0 := by
      unfold frobOnKer
      split_ifs
      rfl
    have hz₂ : frobOnKer W₂ = 0 := by
      unfold frobOnKer
      split_ifs
      rfl
    simp [hz₁, hz₂]
/-- `WdEquiv` preserves `monoKernel` dimension, restricted `charpoly`, and `invEulerPoly`. -/
theorem WdEquiv.invEulerPoly_eq [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    {W₁ : WeilDeligneRep K V₁} {W₂ : WeilDeligneRep K V₂} (h : WdEquiv W₁ W₂) :
    Module.finrank K (monoKernel W₁) = Module.finrank K (monoKernel W₂) ∧
      (frobOnKer W₁).charpoly = (frobOnKer W₂).charpoly ∧ invEulerPoly W₁ = invEulerPoly W₂ := by
  rcases h with ⟨e, he⟩
  have hchar : (frobOnKer W₁).charpoly = (frobOnKer W₂).charpoly := by
    rw [← he.conj_frobOnKer, he.monoKerEquiv.charpoly_conj]
  exact ⟨he.monoKerEquiv.finrank_eq, hchar, by simp [invEulerPoly, hchar]⟩
/-- Local `L`-factor invariance under `WdEquiv` at every punctured non-root `T ∈ K`. -/
theorem WdEquiv.eulerFactor_eq [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    {W₁ : WeilDeligneRep K V₁} {W₂ : WeilDeligneRep K V₂} (h : WdEquiv W₁ W₂)
    {T : K} (hT : Polynomial.eval T (invEulerPoly W₁) ≠ 0) :
    eulerFactor W₁ T = eulerFactor W₂ T ∧
      eulerFactor W₁ T * Polynomial.eval T (invEulerPoly W₂) = 1 := by
  have hp := (h.invEulerPoly_eq).2.2
  exact ⟨by simp [eulerFactor, hp], by rw [eulerFactor, ← hp, inv_mul_cancel₀ hT]⟩
/-- Unramified characterization: `W.monoOp = 0` iff `monoKernel W = ⊤` iff full dimension. -/
theorem monoOp_zero_iff_finrank [FiniteDimensional K V] (W : WeilDeligneRep K V) :
    (W.monoOp = 0 ↔ monoKernel W = ⊤) ∧
      (W.monoOp = 0 ↔ Module.finrank K (monoKernel W) = Module.finrank K V) := by
  have htop : W.monoOp = 0 ↔ monoKernel W = ⊤ := (LinearMap.ker_eq_top).symm
  refine ⟨htop, ?_⟩
  rw [htop]
  exact ⟨fun h => by rw [h, finrank_top], Submodule.eq_top_of_finrank_eq⟩
/-- Strict ramified dimension drop: `W.monoOp ≠ 0 → finrank (monoKernel W) + 1 ≤ finrank V`. -/
theorem finrank_monoKernel_drop [FiniteDimensional K V] {W : WeilDeligneRep K V}
    (hN : W.monoOp ≠ 0) : Module.finrank K (monoKernel W) + 1 ≤ Module.finrank K V := by
  have hle := Submodule.finrank_le (monoKernel W)
  have hne : Module.finrank K (monoKernel W) ≠ Module.finrank K V :=
    fun heq => hN (((monoOp_zero_iff_finrank W).2).mpr heq)
  omega
/-- Degree bound on `invEulerPoly` and strict Euler degree drop whenever `W.monoOp ≠ 0`. -/
theorem euler_deg_drop_of_ramified [FiniteDimensional K V] (W : WeilDeligneRep K V) :
    (invEulerPoly W).natDegree ≤ Module.finrank K (monoKernel W) ∧
      (W.monoOp ≠ 0 → (invEulerPoly W).natDegree + 1 ≤ Module.finrank K V) := by
  have hdeg : (invEulerPoly W).natDegree ≤ Module.finrank K (monoKernel W) := by
    rw [← LinearMap.charpoly_natDegree (frobOnKer W), Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    unfold invEulerPoly
    rw [Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt hN]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hN
  refine ⟨hdeg, fun hN => ?_⟩
  have hdrop := finrank_monoKernel_drop hN
  omega
/-- Exact Euler polynomial degree `(invEulerPoly W).natDegree = finrank (monoKernel W)` when
`W.frobOp` has trivial kernel. -/
theorem euler_deg_eq_of_ker_bot [FiniteDimensional K V] {W : WeilDeligneRep K V}
    (hm : ∀ x ∈ monoKernel W, W.frobOp x ∈ monoKernel W) (hker : LinearMap.ker W.frobOp = ⊥) :
    (invEulerPoly W).natDegree = Module.finrank K (monoKernel W) := by
  classical
  have hinj : Function.Injective (frobOnKer W) := fun x y hxy => Subtype.ext <| by
    have hval := congr_arg Subtype.val hxy
    rw [coe_frobOnKer_of_mapsTo hm, coe_frobOnKer_of_mapsTo hm] at hval
    exact (LinearMap.ker_eq_bot.mp hker) hval
  rcases (LinearMap.isUnit_iff_ker_eq_bot (frobOnKer W)).mpr (LinearMap.ker_eq_bot.mpr hinj) with
    ⟨u, hu_eq⟩
  have hdet_ne : LinearMap.det (frobOnKer W) ≠ 0 := fun h0 => by
    have h1 : LinearMap.det (u.val * u.inv) = (1 : K) := by simp
    rw [Module.End.mul_eq_comp, LinearMap.det_comp, hu_eq, h0, zero_mul] at h1
    exact zero_ne_one h1
  let b := Module.Free.chooseBasis K (monoKernel W)
  have hc0 : (frobOnKer W).charpoly.coeff 0 ≠ 0 := fun hc0 => by
    rw [LinearMap.charpoly_def] at hc0
    have hd := Matrix.det_eq_sign_charpoly_coeff ((LinearMap.toMatrix b b) (frobOnKer W))
    rw [LinearMap.det_toMatrix, hc0, mul_zero] at hd
    exact hdet_ne hd
  apply le_antisymm (euler_deg_drop_of_ramified W).1
  refine Polynomial.le_natDegree_of_ne_zero ?_
  unfold invEulerPoly
  rw [Polynomial.coeff_reverse, LinearMap.charpoly_natDegree,
    show Polynomial.revAt (Module.finrank K (monoKernel W)) (Module.finrank K (monoKernel W)) = 0
      by simp [Polynomial.revAt_le]]
  exact hc0
/-- Artin–Swan–Deligne conductor exponent `(dim_K V - dim_K V^{N = 0}) + ramifyBreak`, defaulting
to `ramifyBreak` if `dim_K V^{N = 0} > dim_K V`. -/
noncomputable def artinSwanExp (W : WeilDeligneRep K V) (ramifyBreak : ℕ) : ℕ :=
  if Module.finrank K (monoKernel W) ≤ Module.finrank K V then
    (Module.finrank K V - Module.finrank K (monoKernel W)) + ramifyBreak
  else ramifyBreak
/-- Dimension bound and evaluation formula for `artinSwanExp` on finite-dimensional `V`. -/
theorem artinSwanExp_def [FiniteDimensional K V] (W : WeilDeligneRep K V) (ramifyBreak : ℕ) :
    Module.finrank K (monoKernel W) ≤ Module.finrank K V ∧ artinSwanExp W ramifyBreak =
        (Module.finrank K V - Module.finrank K (monoKernel W)) + ramifyBreak := by
  have hle := Submodule.finrank_le (monoKernel W)
  unfold artinSwanExp
  split_ifs
  exact ⟨hle, rfl⟩
/-- Rank-nullity simplification `artinSwanExp W b = finrank(range W.monoOp) + b`. -/
@[scoped simp] theorem artinSwanExp_eq_range [FiniteDimensional K V] (W : WeilDeligneRep K V)
    (ramifyBreak : ℕ) :
    artinSwanExp W ramifyBreak = Module.finrank K (LinearMap.range W.monoOp) + ramifyBreak := by
  rcases artinSwanExp_def W ramifyBreak with ⟨hle, hdef⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker W.monoOp
  unfold monoKernel at hle hdef
  omega
/-- Local Deligne–Tate `ε`-factor `rootConst * det(-Φ|_{V^{N = 0}}) * T ^ artinSwanExp(W, b)`. -/
noncomputable def epsFactor (W : WeilDeligneRep K V) (ramifyBreak : ℕ) (rootConst T : K) : K :=
  rootConst * LinearMap.det (-frobOnKer W) * T ^ artinSwanExp W ramifyBreak
/-- `WdEquiv` preserves `artinSwanExp` and `epsFactor` across all parameters. -/
theorem WdEquiv.artinSwan_eps_eq [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    {W₁ : WeilDeligneRep K V₁} {W₂ : WeilDeligneRep K V₂} (h : WdEquiv W₁ W₂)
    (ramifyBreak : ℕ) (rootConst T : K) :
    artinSwanExp W₁ ramifyBreak = artinSwanExp W₂ ramifyBreak ∧
      epsFactor W₁ ramifyBreak rootConst T = epsFactor W₂ ramifyBreak rootConst T := by
  have hcond : artinSwanExp W₁ ramifyBreak = artinSwanExp W₂ ramifyBreak := by
    rcases artinSwanExp_def W₁ ramifyBreak with ⟨_, hd₁⟩
    rcases artinSwanExp_def W₂ ramifyBreak with ⟨_, hd₂⟩
    rw [hd₁, hd₂, h.finrank_eq, (h.invEulerPoly_eq).1]
  refine ⟨hcond, ?_⟩
  rcases h with ⟨e, he⟩
  have hdet : LinearMap.det (-frobOnKer W₁) = LinearMap.det (-frobOnKer W₂) := by
    have hneg : he.monoKerEquiv.conj (-frobOnKer W₁) = -frobOnKer W₂ := by
      rw [map_neg, he.conj_frobOnKer]
    rw [← hneg, LinearEquiv.conj_apply]
    exact (LinearMap.det_conj (-frobOnKer W₁) he.monoKerEquiv).symm
  unfold epsFactor
  rw [hcond, hdet]
/-- `artinSwanExp` vanishes if and only if `W.monoOp = 0` and `ramifyBreak = 0`. -/
theorem artinSwanExp_eq_zero_iff [FiniteDimensional K V] (W : WeilDeligneRep K V)
    (ramifyBreak : ℕ) : artinSwanExp W ramifyBreak = 0 ↔ W.monoOp = 0 ∧ ramifyBreak = 0 := by
  rcases artinSwanExp_def W ramifyBreak with ⟨hle, hdef⟩
  rw [hdef, Nat.add_eq_zero_iff, (monoOp_zero_iff_finrank W).2]
  omega
/-- Direct-sum laws for `artinSwanExp`, `invEulerPoly`, and `epsFactor` on `WeilDeligneRep.prod`. -/
theorem directSum_invariants [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    (W₁ : WeilDeligneRep K V₁) (W₂ : WeilDeligneRep K V₂)
    (hm₁ : ∀ x ∈ monoKernel W₁, W₁.frobOp x ∈ monoKernel W₁)
    (hm₂ : ∀ y ∈ monoKernel W₂, W₂.frobOp y ∈ monoKernel W₂) (b₁ b₂ : ℕ) (u₁ u₂ T : K) :
    artinSwanExp (W₁.prod W₂) (b₁ + b₂) = artinSwanExp W₁ b₁ + artinSwanExp W₂ b₂ ∧
      invEulerPoly (W₁.prod W₂) = invEulerPoly W₁ * invEulerPoly W₂ ∧
      epsFactor (W₁.prod W₂) (b₁ + b₂) (u₁ * u₂) T =
        epsFactor W₁ b₁ u₁ T * epsFactor W₂ b₂ u₂ T := by
  let eKer : (monoKernel W₁ × monoKernel W₂) ≃ₗ[K] monoKernel (W₁.prod W₂) :=
    { toFun := fun p => ⟨(p.1.1, p.2.1), by
        rw [mem_monoKernel_iff, prod_monoOp, LinearMap.prodMap_apply, p.1.2, p.2.2,
          Prod.mk_zero_zero]⟩
      invFun := fun z => (⟨z.1.1, (Prod.ext_iff.mp z.2).1⟩, ⟨z.1.2, (Prod.ext_iff.mp z.2).2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hm12 : ∀ z ∈ monoKernel (W₁.prod W₂), (W₁.prod W₂).frobOp z ∈ monoKernel (W₁.prod W₂) :=
    fun ⟨z₁, z₂⟩ hz => Prod.ext (hm₁ z₁ (Prod.ext_iff.mp hz).1) (hm₂ z₂ (Prod.ext_iff.mp hz).2)
  have hcond : artinSwanExp (W₁.prod W₂) (b₁ + b₂) = artinSwanExp W₁ b₁ + artinSwanExp W₂ b₂ := by
    rcases artinSwanExp_def (W₁.prod W₂) (b₁ + b₂) with ⟨_, hd⟩
    rcases artinSwanExp_def W₁ b₁ with ⟨hle₁, hd₁⟩
    rcases artinSwanExp_def W₂ b₂ with ⟨hle₂, hd₂⟩
    have hfk : Module.finrank K (monoKernel (W₁.prod W₂)) =
        Module.finrank K (monoKernel W₁) + Module.finrank K (monoKernel W₂) := by
      rw [← eKer.finrank_eq, Module.finrank_prod]
    rw [hd, hd₁, hd₂, Module.finrank_prod, hfk]
    omega
  have hconj : eKer.conj ((frobOnKer W₁).prodMap (frobOnKer W₂)) = frobOnKer (W₁.prod W₂) := by
    apply LinearMap.ext
    rintro ⟨⟨z₁, z₂⟩, hz⟩
    apply Subtype.ext
    change (eKer ((frobOnKer W₁ ⟨z₁, (Prod.ext_iff.mp hz).1⟩,
      frobOnKer W₂ ⟨z₂, (Prod.ext_iff.mp hz).2⟩))).1 = (frobOnKer (W₁.prod W₂) ⟨(z₁, z₂), hz⟩).1
    rw [coe_frobOnKer_of_mapsTo hm12]
    exact Prod.ext (coe_frobOnKer_of_mapsTo hm₁ _) (coe_frobOnKer_of_mapsTo hm₂ _)
  have heuler : invEulerPoly (W₁.prod W₂) = invEulerPoly W₁ * invEulerPoly W₂ := by
    unfold invEulerPoly
    rw [← hconj, eKer.charpoly_conj, LinearMap.charpoly_prodMap, Polynomial.reverse_mul_of_domain]
  have hdet : LinearMap.det (-frobOnKer (W₁.prod W₂)) =
      LinearMap.det (-frobOnKer W₁) * LinearMap.det (-frobOnKer W₂) := by
    have hnp : (-frobOnKer W₁).prodMap (-frobOnKer W₂) =
        -((frobOnKer W₁).prodMap (frobOnKer W₂)) := LinearMap.ext fun ⟨_, _⟩ => rfl
    have hneg : eKer.conj ((-frobOnKer W₁).prodMap (-frobOnKer W₂)) = -frobOnKer (W₁.prod W₂) := by
      rw [hnp, map_neg, hconj]
    rw [← hneg, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj,
      LinearMap.det_prodMap]
  refine ⟨hcond, heuler, ?_⟩
  unfold epsFactor
  rw [hcond, hdet, pow_add]
  ring
end MonodromyEulerAndConductor
/-! ### 4. All-Place CM Compatibility Families, Ground Producers over `ℚ`, & Sharpness -/
/-- Pure-data CM place-indexed compatibility family over a finite place set `Place`. -/
structure PlaceFamily (Place : Type*) [Fintype Place] [DecidableEq Place]
    (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V] where
  /-- Complex-conjugation involution `w ↦ w^c` on places `w ∤ ℓ`. -/
  conjPlace : Place → Place
  /-- Local Frobenius-semisimplified Galois Weil–Deligne parameter at `w`. -/
  galRep : Place → WeilDeligneRep K V
  /-- Unnormalized local Langlands Weil–Deligne parameter `rec_{E_w}(Π_w)` at `w`. -/
  recRep : Place → WeilDeligneRep K V
  /-- Invertible local square-root-of-`q_w` unit `q_w^{1/2} ∈ Kˣ` at `w`. -/
  qHalf : Place → Kˣ
  /-- Wild Swan conductor break `sw(w) ∈ ℕ` at `w`. -/
  swanBreak : Place → ℕ
section PlaceFamilyTheorems
variable {Place K V : Type*} [Fintype Place] [DecidableEq Place] [Field K]
  [AddCommGroup V] [Module K V]
/-- Extensionality for `PlaceFamily` across its five pure-data component functions. -/
@[scoped ext] theorem PlaceFamily.ext {F₁ F₂ : PlaceFamily Place K V}
    (hc : F₁.conjPlace = F₂.conjPlace) (hg : F₁.galRep = F₂.galRep) (hr : F₁.recRep = F₂.recRep)
    (hq : F₁.qHalf = F₂.qHalf) (hs : F₁.swanBreak = F₂.swanBreak) : F₁ = F₂ := by
  cases F₁
  cases F₂
  subst hc hg hr hq hs
  rfl
/-- Harris–Taylor normalized local Langlands parameter at place `w` in a `PlaceFamily`. -/
noncomputable def htRecAt (F : PlaceFamily Place K V) (w : Place) : WeilDeligneRep K V :=
  htNormalize (F.recRep w) (F.qHalf w : K) (F.qHalf w).ne_zero
/-- `htRecAt` preserves the monodromy operator of `F.recRep w`. -/
@[scoped simp] theorem htRecAt_monoOp (F : PlaceFamily Place K V) (w : Place) :
    (htRecAt F w).monoOp = (F.recRep w).monoOp := rfl
/-- Local Caraiani `(W_{E_w}, N)`-compatibility at place `w`. -/
def IsPlaceCompat (F : PlaceFamily Place K V) (w : Place) : Prop :=
  IsFrobSemisimple (F.galRep w) ∧ IsFrobSemisimple (F.recRep w) ∧
    ((F.qHalf w : K) ^ 2 = ((F.recRep w).resCard : K)) ∧ WdEquiv (F.galRep w) (htRecAt F w)
/-- CM conjugation involutivity and automorphic conjugate-self-duality `Π_{w^c} ≃ Π_w^∨` at `w`. -/
def HasPlaceDual (F : PlaceFamily Place K V) (w : Place) : Prop :=
  F.conjPlace (F.conjPlace w) = w ∧ F.qHalf (F.conjPlace w) = F.qHalf w ∧
    F.swanBreak (F.conjPlace w) = F.swanBreak w ∧ IsDualPair (F.recRep (F.conjPlace w)) (F.recRep w)
/-- Global Caraiani all-place (`w ∤ ℓ`) local-global compatibility and CM conjugate-self-duality. -/
def IsCaraianiFam (F : PlaceFamily Place K V) : Prop :=
  ∀ w : Place, IsPlaceCompat F w ∧ HasPlaceDual F w
/-- Caraiani all-place local `L`-polynomial, nilpotent filtration, and `ε`-factor agreement. -/
theorem IsCaraianiFam.local_agreement [FiniteDimensional K V] {F : PlaceFamily Place K V}
    (hF : IsCaraianiFam F) (w : Place) (r : ℕ) (u T : K) :
    invEulerPoly (F.galRep w) = invEulerPoly (htRecAt F w) ∧
      Module.finrank K (LinearMap.ker ((F.galRep w).monoOp ^ r)) =
        Module.finrank K (LinearMap.ker ((F.recRep w).monoOp ^ r)) ∧
      artinSwanExp (F.galRep w) (F.swanBreak w) = artinSwanExp (htRecAt F w) (F.swanBreak w) ∧
      epsFactor (F.galRep w) (F.swanBreak w) u T = epsFactor (htRecAt F w) (F.swanBreak w) u T := by
  have hwd : WdEquiv (F.galRep w) (htRecAt F w) := (hF w).1.2.2.2
  have hker := hwd.finrank_ker_monoOp_pow r
  rw [htRecAt_monoOp] at hker
  rcases hwd.artinSwan_eps_eq (F.swanBreak w) u T with ⟨hcond, heps⟩
  exact ⟨(hwd.invEulerPoly_eq).2.2, hker, hcond, heps⟩
/-- Uniform conjugate-place invariance across `w` and `w^c = F.conjPlace w`. -/
theorem IsCaraianiFam.conj_transfer [FiniteDimensional K V] {F : PlaceFamily Place K V}
    (hF : IsCaraianiFam F) (w : Place) (r : ℕ) :
    Module.finrank K (LinearMap.ker ((F.galRep (F.conjPlace w)).monoOp ^ r)) =
        Module.finrank K (LinearMap.ker ((F.galRep w).monoOp ^ r)) ∧
      Module.finrank K (monoKernel (F.galRep (F.conjPlace w))) =
        Module.finrank K (monoKernel (F.galRep w)) ∧
      ((F.galRep (F.conjPlace w)).monoOp = 0 ↔ (F.galRep w).monoOp = 0) ∧
      artinSwanExp (F.galRep (F.conjPlace w)) (F.swanBreak (F.conjPlace w)) =
        artinSwanExp (F.galRep w) (F.swanBreak w) := by
  rcases (hF w).2 with ⟨_, _, hsw, frobInv, _, _, hdual⟩
  have hall : ∀ s : ℕ, Module.finrank K (LinearMap.ker ((F.galRep (F.conjPlace w)).monoOp ^ s)) =
      Module.finrank K (LinearMap.ker ((F.galRep w).monoOp ^ s)) := fun s => by
    rw [(hF.local_agreement (F.conjPlace w) s 1 1).2.1, hdual.finrank_ker_monoOp_pow s,
      finrank_ker_dualWd_pow, ← (hF.local_agreement w s 1 1).2.1]
  have hk1 : Module.finrank K (monoKernel (F.galRep (F.conjPlace w))) =
      Module.finrank K (monoKernel (F.galRep w)) := by
    have h1 := hall 1
    rwa [pow_one, pow_one] at h1
  have hzero : (F.galRep (F.conjPlace w)).monoOp = 0 ↔ (F.galRep w).monoOp = 0 := by
    rw [(monoOp_zero_iff_finrank (F.galRep (F.conjPlace w))).2,
      (monoOp_zero_iff_finrank (F.galRep w)).2, hk1]
  rcases artinSwanExp_def (F.galRep (F.conjPlace w)) (F.swanBreak (F.conjPlace w)) with ⟨_, d1⟩
  rcases artinSwanExp_def (F.galRep w) (F.swanBreak w) with ⟨_, d2⟩
  exact ⟨hall r, hk1, hzero, by rw [d1, d2, hk1, hsw]⟩
end PlaceFamilyTheorems
section GroundProducersAndSharpness
/-- Explicit `2 × 2` linear endomorphism on `Fin 2 → ℚ` defined via `Matrix.toLin'`. -/
def matLin2 (a b c d : ℚ) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  Matrix.toLin' (Matrix.of ![![a, b], ![c, d]])
/-- First coordinate evaluation of `matLin2`. -/
@[scoped simp] theorem matLin2_zero (a b c d : ℚ) (v : Fin 2 → ℚ) :
    matLin2 a b c d v 0 = a * v 0 + b * v 1 := by simp [matLin2, Matrix.mulVec, dotProduct]
/-- Second coordinate evaluation of `matLin2`. -/
@[scoped simp] theorem matLin2_one (a b c d : ℚ) (v : Fin 2 → ℚ) :
    matLin2 a b c d v 1 = c * v 0 + d * v 1 := by simp [matLin2, Matrix.mulVec, dotProduct]
/-- Explicit `3 × 3` linear endomorphism on `Fin 3 → ℚ` defined via `Matrix.toLin'`. -/
def matLin3 (a b c d e f g h k : ℚ) : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  Matrix.toLin' (Matrix.of ![![a, b, c], ![d, e, f], ![g, h, k]])
/-- First coordinate evaluation of `matLin3`. -/
@[scoped simp] theorem matLin3_zero (a b c d e f g h k : ℚ) (v : Fin 3 → ℚ) :
    matLin3 a b c d e f g h k v 0 = a * v 0 + b * v 1 + c * v 2 := by
  simp [matLin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
/-- Second coordinate evaluation of `matLin3`. -/
@[scoped simp] theorem matLin3_one (a b c d e f g h k : ℚ) (v : Fin 3 → ℚ) :
    matLin3 a b c d e f g h k v 1 = d * v 0 + e * v 1 + f * v 2 := by
  simp [matLin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
/-- Third coordinate evaluation of `matLin3`. -/
@[scoped simp] theorem matLin3_two (a b c d e f g h k : ℚ) (v : Fin 3 → ℚ) :
    matLin3 a b c d e f g h k v 2 = g * v 0 + h * v 1 + k * v 2 := by
  simp [matLin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
private theorem vec2_ext {u v : Fin 2 → ℚ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v :=
  funext fun i => by
    fin_cases i
    · exact h0
    · exact h1
private theorem vec3_ext {u v : Fin 3 → ℚ} (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (h2 : u 2 = v 2) : u = v :=
  funext fun i => by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
private theorem lin2_eq {f g : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)}
    (h0 : ∀ v, f v 0 = g v 0) (h1 : ∀ v, f v 1 = g v 1) : f = g :=
  LinearMap.ext fun v => vec2_ext (h0 v) (h1 v)
private theorem lin3_eq {f g : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)}
    (h0 : ∀ v, f v 0 = g v 0) (h1 : ∀ v, f v 1 = g v 1) (h2 : ∀ v, f v 2 = g v 2) : f = g :=
  LinearMap.ext fun v => vec3_ext (h0 v) (h1 v) (h2 v)
private theorem matLin2_congr {a1 b1 c1 d1 a2 b2 c2 d2 : ℚ} (ha : a1 = a2) (hb : b1 = b2)
    (hc : c1 = c2) (hd : d1 = d2) : matLin2 a1 b1 c1 d1 = matLin2 a2 b2 c2 d2 := by
  rw [ha, hb, hc, hd]
private theorem matLin3_tri_congr {a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2 : ℚ}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hd : d1 = d2) (he : e1 = e2) (hf : f1 = f2) :
    matLin3 a1 b1 c1 0 d1 e1 0 0 f1 = matLin3 a2 b2 c2 0 d2 e2 0 0 f2 := by
  rw [ha, hb, hc, hd, he, hf]
private theorem matLin2_comp (a1 b1 c1 d1 a2 b2 c2 d2 : ℚ) :
    (matLin2 a1 b1 c1 d1).comp (matLin2 a2 b2 c2 d2) =
      matLin2 (a1 * a2 + b1 * c2) (a1 * b2 + b1 * d2)
        (c1 * a2 + d1 * c2) (c1 * b2 + d1 * d2) :=
  lin2_eq (fun _ => by
    simp only [LinearMap.comp_apply, matLin2_zero, matLin2_one]
    ring) (fun _ => by
    simp only [LinearMap.comp_apply, matLin2_zero, matLin2_one]
    ring)
private theorem matLin2_smul (s a b c d : ℚ) :
    s • matLin2 a b c d = matLin2 (s * a) (s * b) (s * c) (s * d) :=
  lin2_eq (fun _ => by
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, matLin2_zero]
    ring) (fun _ => by
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, matLin2_one]
    ring)
private theorem matLin2_sub_alg (a b c d μ : ℚ) :
    matLin2 a b c d - algebraMap ℚ (Module.End ℚ (Fin 2 → ℚ)) μ = matLin2 (a - μ) b c (d - μ) :=
  lin2_eq (fun v => by
    change matLin2 a b c d v 0 - μ * v 0 = matLin2 (a - μ) b c (d - μ) v 0
    rw [matLin2_zero, matLin2_zero]
    ring) (fun v => by
    change matLin2 a b c d v 1 - μ * v 1 = matLin2 (a - μ) b c (d - μ) v 1
    rw [matLin2_one, matLin2_one]
    ring)
private theorem matLin2_zero_eq : matLin2 0 0 0 0 = 0 :=
  lin2_eq (fun _ => by simp) (fun _ => by simp)
private theorem matLin2_id_eq : matLin2 1 0 0 1 = LinearMap.id :=
  lin2_eq (fun _ => by simp) (fun _ => by simp)
private theorem matLin2_ker_bot {a b d : ℚ} (ha : a ≠ 0) (hd : d ≠ 0) :
    LinearMap.ker (matLin2 a b 0 d) = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  intro u v huv
  have h0 := congr_fun huv 0
  have h1 := congr_fun huv 1
  rw [matLin2_zero, matLin2_zero] at h0
  rw [matLin2_one, matLin2_one] at h1
  have hu1 : u 1 = v 1 := mul_left_cancel₀ hd (by linarith)
  rw [hu1] at h0
  exact vec2_ext (mul_left_cancel₀ ha (by linarith)) hu1
private theorem matLin3_tri_comp (a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2 : ℚ) :
    (matLin3 a1 b1 c1 0 d1 e1 0 0 f1).comp (matLin3 a2 b2 c2 0 d2 e2 0 0 f2) =
      matLin3 (a1 * a2) (a1 * b2 + b1 * d2) (a1 * c2 + b1 * e2 + c1 * f2)
        0 (d1 * d2) (d1 * e2 + e1 * f2) 0 0 (f1 * f2) :=
  lin3_eq (fun _ => by
    simp only [LinearMap.comp_apply, matLin3_zero, matLin3_one, matLin3_two]
    ring) (fun _ => by
    simp only [LinearMap.comp_apply, matLin3_zero, matLin3_one, matLin3_two]
    ring) (fun _ => by
    simp only [LinearMap.comp_apply, matLin3_zero, matLin3_one, matLin3_two]
    ring)
private theorem matLin3_tri_smul (s a b c d e f : ℚ) :
    s • matLin3 a b c 0 d e 0 0 f =
      matLin3 (s * a) (s * b) (s * c) 0 (s * d) (s * e) 0 0 (s * f) :=
  lin3_eq (fun _ => by
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, matLin3_zero]
    ring) (fun _ => by
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, matLin3_one]
    ring) (fun _ => by
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, matLin3_two]
    ring)
private theorem matLin3_diag_sub (a d f μ : ℚ) :
    matLin3 a 0 0 0 d 0 0 0 f - algebraMap ℚ (Module.End ℚ (Fin 3 → ℚ)) μ =
      matLin3 (a - μ) 0 0 0 (d - μ) 0 0 0 (f - μ) :=
  lin3_eq (fun v => by
    change matLin3 a 0 0 0 d 0 0 0 f v 0 - μ * v 0 = matLin3 (a - μ) 0 0 0 (d - μ) 0 0 0 (f - μ) v 0
    rw [matLin3_zero, matLin3_zero]
    ring) (fun v => by
    change matLin3 a 0 0 0 d 0 0 0 f v 1 - μ * v 1 = matLin3 (a - μ) 0 0 0 (d - μ) 0 0 0 (f - μ) v 1
    rw [matLin3_one, matLin3_one]
    ring) (fun v => by
    change matLin3 a 0 0 0 d 0 0 0 f v 2 - μ * v 2 = matLin3 (a - μ) 0 0 0 (d - μ) 0 0 0 (f - μ) v 2
    rw [matLin3_two, matLin3_two]
    ring)
private theorem matLin3_zero_eq : matLin3 0 0 0 0 0 0 0 0 0 = 0 :=
  lin3_eq (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
private theorem matLin3_id_eq : matLin3 1 0 0 0 1 0 0 0 1 = LinearMap.id :=
  lin3_eq (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
private theorem matLin3_ker_bot {a b c d f : ℚ} (ha : a ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) :
    LinearMap.ker (matLin3 a b c 0 d 0 0 0 f) = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  intro u v huv
  have h0 := congr_fun huv 0
  have h1 := congr_fun huv 1
  have h2 := congr_fun huv 2
  rw [matLin3_zero, matLin3_zero] at h0
  rw [matLin3_one, matLin3_one] at h1
  rw [matLin3_two, matLin3_two] at h2
  have hu2 : u 2 = v 2 := mul_left_cancel₀ hf (by linarith)
  have hu1 : u 1 = v 1 := mul_left_cancel₀ hd (by linarith)
  rw [hu1, hu2] at h0
  exact vec3_ext (mul_left_cancel₀ ha (by linarith)) hu1 hu2
private theorem diag2_ss {a b : ℚ} (hab : a ≠ b) : Module.End.IsSemisimple (matLin2 a 0 0 b) := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) ?_ ?_
  · rw [squarefree_mul_iff]
    exact ⟨(Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit).isRelPrime,
      (Polynomial.irreducible_X_sub_C a).squarefree,
      (Polynomial.irreducible_X_sub_C b).squarefree⟩
  · have hann : (matLin2 a 0 0 b - algebraMap ℚ (Module.End ℚ (Fin 2 → ℚ)) a).comp
        (matLin2 a 0 0 b - algebraMap ℚ (Module.End ℚ (Fin 2 → ℚ)) b) = 0 := by
      rw [matLin2_sub_alg, matLin2_sub_alg, matLin2_comp, ← matLin2_zero_eq]
      exact matLin2_congr (by ring) (by ring) (by ring) (by ring)
    simpa [map_mul, map_sub, Module.End.mul_eq_comp] using hann
private theorem diag3_ss {a b c : ℚ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Module.End.IsSemisimple (matLin3 a 0 0 0 b 0 0 0 c) := by
  have cop1 := Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
  have cop2 := Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hac).isUnit
  have cop3 := Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hbc).isUnit
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C c)) ?_ ?_
  · rw [squarefree_mul_iff]
    refine ⟨(cop2.mul_left cop3).isRelPrime, ?_, (Polynomial.irreducible_X_sub_C c).squarefree⟩
    rw [squarefree_mul_iff]
    exact ⟨cop1.isRelPrime, (Polynomial.irreducible_X_sub_C a).squarefree,
      (Polynomial.irreducible_X_sub_C b).squarefree⟩
  · have hann : ((matLin3 a 0 0 0 b 0 0 0 c - algebraMap ℚ _ a).comp
        (matLin3 a 0 0 0 b 0 0 0 c - algebraMap ℚ _ b)).comp
        (matLin3 a 0 0 0 b 0 0 0 c - algebraMap ℚ _ c) = 0 := by
      rw [matLin3_diag_sub, matLin3_diag_sub, matLin3_diag_sub, matLin3_tri_comp,
        matLin3_tri_comp, ← matLin3_zero_eq]
      exact matLin3_tri_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    simpa [map_mul, map_sub, Module.End.mul_eq_comp] using hann
/-- Ground rank-2 Steinberg automorphic parameter over `ℚ` at `(ℓ, q_w, q_w^{1/2}) = (5, 9, 3)`. -/
def steinbergRec2 : WeilDeligneRep ℚ (Fin 2 → ℚ) := ⟨5, 9, matLin2 3 0 0 (1 / 3), matLin2 0 1 0 0⟩
/-- Non-diagonal basis change `![![1, 2], ![0, 1]]` on `Fin 2 → ℚ`. -/
def steinbergConj2 : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearEquiv.ofLinearMap (matLin2 1 2 0 1) (matLin2 1 (-2) 0 1)
    (by
      rw [matLin2_comp, ← matLin2_id_eq]
      exact matLin2_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by
      rw [matLin2_comp, ← matLin2_id_eq]
      exact matLin2_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num))
/-- Underlying linear map of `steinbergConj2`. -/
@[scoped simp] theorem steinbergConj2_toLin : steinbergConj2.toLinearMap = matLin2 1 2 0 1 := rfl
/-- Ground rank-2 ramified Galois Weil–Deligne parameter over `ℚ` in conjugated basis. -/
def steinbergGal2 : WeilDeligneRep ℚ (Fin 2 → ℚ) :=
  ⟨5, 9, matLin2 1 (-16 / 9) 0 (1 / 9), matLin2 0 1 0 0⟩
/-- Ground rank-3 partially ramified `(2, 1)` automorphic parameter at `(ℓ, q_w) = (5, 49)`. -/
def ramifiedRec3 : WeilDeligneRep ℚ (Fin 3 → ℚ) :=
  ⟨5, 49, matLin3 7 0 0 0 (1 / 7) 0 0 0 (-1), matLin3 0 1 0 0 0 0 0 0 0⟩
/-- Upper-triangular basis change `![![1, 1, 1], ![0, 1, 0], ![0, 0, 1]]` on `Fin 3 → ℚ`. -/
def ramifiedConj3 : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearEquiv.ofLinearMap (matLin3 1 1 1 0 1 0 0 0 1) (matLin3 1 (-1) (-1) 0 1 0 0 0 1)
    (by
      rw [matLin3_tri_comp, ← matLin3_id_eq]
      exact matLin3_tri_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
    (by
      rw [matLin3_tri_comp, ← matLin3_id_eq]
      exact matLin3_tri_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
/-- Underlying linear map of `ramifiedConj3`. -/
@[scoped simp] theorem ramifiedConj3_toLin :
    ramifiedConj3.toLinearMap = matLin3 1 1 1 0 1 0 0 0 1 := rfl
/-- Ground rank-3 partially ramified `(2, 1)` Galois parameter in basis `ramifiedConj3`. -/
def ramifiedGal3 : WeilDeligneRep ℚ (Fin 3 → ℚ) :=
  ⟨5, 49, matLin3 (1 / 7) (-48 / 343) (-8 / 49) 0 (1 / 343) 0 0 0 (-1 / 49),
    matLin3 0 1 0 0 0 0 0 0 0⟩
/-- Ground rank-3 unramified automorphic parameter over `ℚ` at `(ℓ, q_w) = (5, 49)`. -/
def unramRec3 : WeilDeligneRep ℚ (Fin 3 → ℚ) := zeroMonoCollapse ramifiedRec3
/-- Ground rank-3 unramified Harris–Taylor normalized Galois parameter at `(ℓ, q_w) = (5, 49)`. -/
noncomputable def unramGal3 : WeilDeligneRep ℚ (Fin 3 → ℚ) := htNormalize unramRec3 7 (by norm_num)
/-- First closed `0`-binder `PlaceFamily` ground producer over `ℚ`: rank-2 Steinberg CM pair. -/
noncomputable def cmSteinbergFam2 : PlaceFamily Bool ℚ (Fin 2 → ℚ) where
  conjPlace := Bool.not
  galRep := fun b => if b then htNormalize steinbergRec2 3 (by norm_num) else steinbergGal2
  recRep := fun _ => steinbergRec2
  qHalf := fun _ => Units.mk0 (3 : ℚ) (by norm_num)
  swanBreak := fun _ => 0
/-- Second closed `0`-binder `PlaceFamily` ground producer over `ℚ`: rank-3 mixed CM family. -/
noncomputable def cmMixedFam3 : PlaceFamily (Fin 4) ℚ (Fin 3 → ℚ) where
  conjPlace := ![1, 0, 3, 2]
  galRep := ![unramGal3, unramGal3, ramifiedGal3, ramifiedGal3]
  recRep := ![unramRec3, unramRec3, ramifiedRec3, ramifiedRec3]
  qHalf := fun _ => Units.mk0 7 (by norm_num)
  swanBreak := fun _ => 0
private theorem vec2_decomp (w : Fin 2 → ℚ) : w = w 0 • ![(1 : ℚ), 0] + w 1 • ![(0 : ℚ), 1] :=
  vec2_ext (by simp) (by simp)
private def sympDual2 : (Fin 2 → ℚ) ≃ₗ[ℚ] Module.Dual ℚ (Fin 2 → ℚ) where
  toFun v :=
    { toFun := fun w => v 1 * w 0 - v 0 * w 1
      map_add' := fun _ _ => by
        simp only [Pi.add_apply]
        ring
      map_smul' := fun _ _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  invFun φ := ![-φ ![0, 1], φ ![1, 0]]
  map_add' _ _ := LinearMap.ext fun _ => by
    simp only [Pi.add_apply, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  map_smul' _ _ := LinearMap.ext fun _ => by
    simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    ring
  left_inv _ := vec2_ext (by simp) (by simp)
  right_inv φ := LinearMap.ext fun w => by
    conv_rhs => rw [vec2_decomp w]
    simp only [map_add, map_smul, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
private theorem sympDual2_apply (v w : Fin 2 → ℚ) : sympDual2 v w = v 1 * w 0 - v 0 * w 1 := rfl
private def sympDual3 : (Fin 3 → ℚ) ≃ₗ[ℚ] Module.Dual ℚ (Fin 3 → ℚ) where
  toFun v :=
    { toFun := fun w => v 1 * w 0 - v 0 * w 1 + v 2 * w 2
      map_add' := fun _ _ => by
        simp only [Pi.add_apply]
        ring
      map_smul' := fun _ _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  invFun φ := ![-φ ![0, 1, 0], φ ![1, 0, 0], φ ![0, 0, 1]]
  map_add' _ _ := LinearMap.ext fun _ => by
    simp only [Pi.add_apply, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  map_smul' _ _ := LinearMap.ext fun _ => by
    simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    ring
  left_inv _ := vec3_ext (by simp) (by simp) (by simp)
  right_inv φ := LinearMap.ext fun w => by
    have hw : w = w 0 • ![(1 : ℚ), 0, 0] + w 1 • ![(0 : ℚ), 1, 0] +
        w 2 • ![(0 : ℚ), 0, 1] := vec3_ext (by simp) (by simp) (by simp)
    conv_rhs => rw [hw]
    simp only [map_add, map_smul, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : (![-φ ![0, 1, 0], φ ![1, 0, 0], φ ![0, 0, 1]] : Fin 3 → ℚ) 2 = φ ![0, 0, 1] := rfl
    rw [h2]
    ring
private theorem sympDual3_apply (v w : Fin 3 → ℚ) :
    sympDual3 v w = v 1 * w 0 - v 0 * w 1 + v 2 * w 2 := rfl
private theorem diag3_selfDual (b : ℚ) :
    IsDualPair (⟨5, 49, matLin3 7 0 0 0 (1 / 7) 0 0 0 (-1), matLin3 0 b 0 0 0 0 0 0 0⟩ :
      WeilDeligneRep ℚ (Fin 3 → ℚ))
      ⟨5, 49, matLin3 7 0 0 0 (1 / 7) 0 0 0 (-1), matLin3 0 b 0 0 0 0 0 0 0⟩ := by
  refine ⟨matLin3 (1 / 7) 0 0 0 7 0 0 0 (-1), ?_, ?_, sympDual3, rfl, rfl,
    LinearMap.ext fun v => LinearMap.ext fun w => ?_,
    LinearMap.ext fun v => LinearMap.ext fun w => ?_⟩
  · change (matLin3 7 0 0 0 (1 / 7) 0 0 0 (-1)).comp _ = LinearMap.id
    rw [matLin3_tri_comp, ← matLin3_id_eq]
    exact matLin3_tri_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · change (matLin3 (1 / 7) 0 0 0 7 0 0 0 (-1)).comp _ = LinearMap.id
    rw [matLin3_tri_comp, ← matLin3_id_eq]
    exact matLin3_tri_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · simp only [dualWd, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.dualMap_apply, sympDual3_apply, matLin3_zero, matLin3_one, matLin3_two]
    ring
  · simp only [dualWd, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.neg_apply,
      LinearMap.dualMap_apply, sympDual3_apply, matLin3_zero, matLin3_one, matLin3_two]
    ring
/-- Closed `0`-binder ground theorem on the rank-2 Steinberg pair: verifies `IsTameArith`,
`IsWeylMono`, `IsFrobSemisimple`, and explicit non-diagonal `IsWdMap` intertwining. -/
theorem steinberg2_ground_compat :
    IsTameArith steinbergRec2 ∧ IsWeylMono steinbergRec2 ∧ IsFrobSemisimple steinbergGal2 ∧
      IsWdMap (htNormalize steinbergRec2 3 (by norm_num)) steinbergGal2 steinbergConj2 := by
  have htame : IsTameArith steinbergRec2 := ⟨by decide, by decide, by decide, by decide⟩
  have hcomm : steinbergRec2.frobOp.comp steinbergRec2.monoOp =
      (steinbergRec2.resCard : ℚ) • (steinbergRec2.monoOp.comp steinbergRec2.frobOp) := by
    simp only [steinbergRec2, matLin2_comp, matLin2_smul]
    exact matLin2_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnil : steinbergRec2.monoOp ^ Module.finrank ℚ (Fin 2 → ℚ) = 0 := by
    rw [Module.finrank_fin_fun, pow_two, Module.End.mul_eq_comp]
    simp only [steinbergRec2, matLin2_comp, ← matLin2_zero_eq]
    exact matLin2_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hweyl : IsWeylMono steinbergRec2 := ⟨hcomm, hnil⟩
  have hfss_rec : IsFrobSemisimple steinbergRec2 :=
    ⟨by rw [Module.finrank_fin_fun], htame, diag2_ss (by norm_num), hweyl⟩
  have hwd_map : IsWdMap (htNormalize steinbergRec2 3 (by norm_num))
      steinbergGal2 steinbergConj2 := by
    have hsc : htScale (Module.finrank ℚ (Fin 2 → ℚ)) (3 : ℚ) (by norm_num) = 1 / 3 := by
      rw [Module.finrank_fin_fun]
      unfold htScale
      norm_num
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp only [htNormalize_frobOp, hsc, steinbergRec2, steinbergGal2, steinbergConj2_toLin,
        matLin2_smul, matLin2_comp]
      exact matLin2_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [htNormalize_monoOp, steinbergRec2, steinbergGal2, steinbergConj2_toLin,
        matLin2_comp]
      exact matLin2_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hfss_gal : IsFrobSemisimple steinbergGal2 :=
    (WdEquiv.isFrobSemisimple_iff ⟨steinbergConj2, hwd_map⟩).mp
      ((isFrobSemisimple_htNorm_iff steinbergRec2 3 (by norm_num)).mpr hfss_rec)
  exact ⟨htame, hweyl, hfss_gal, hwd_map⟩
/-- Closed `0`-binder ground theorem on rank-2 Steinberg `WdEquiv`, `IsDualPair`, Euler degree `1`,
and conductor `1`. -/
theorem steinberg2_euler_and_dual :
    WdEquiv steinbergGal2 (htNormalize steinbergRec2 3 (by norm_num)) ∧
      IsDualPair steinbergRec2 steinbergRec2 ∧ (invEulerPoly steinbergGal2).natDegree = 1 ∧
      artinSwanExp steinbergGal2 0 = 1 := by
  have hwd : WdEquiv steinbergGal2 (htNormalize steinbergRec2 3 (by norm_num)) :=
    ⟨steinbergConj2.symm, steinberg2_ground_compat.2.2.2.symm⟩
  have hdual : IsDualPair steinbergRec2 steinbergRec2 := by
    refine ⟨matLin2 (1 / 3) 0 0 3, ?_, ?_, sympDual2, rfl, rfl,
      LinearMap.ext fun v => LinearMap.ext fun w => ?_,
      LinearMap.ext fun v => LinearMap.ext fun w => ?_⟩
    · simp only [steinbergRec2, matLin2_comp, ← matLin2_id_eq]
      exact matLin2_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [steinbergRec2, matLin2_comp, ← matLin2_id_eq]
      exact matLin2_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [steinbergRec2, dualWd, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.dualMap_apply, sympDual2_apply, matLin2_zero, matLin2_one]
      ring
    · simp only [steinbergRec2, dualWd, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.neg_apply, LinearMap.dualMap_apply, sympDual2_apply, matLin2_zero, matLin2_one]
      ring
  let eKer2 : ℚ ≃ₗ[ℚ] monoKernel steinbergGal2 :=
    { toFun := fun c => ⟨![c, 0], vec2_ext (by simp [steinbergGal2]) (by simp [steinbergGal2])⟩
      invFun := fun v => v.1 0
      map_add' := fun _ _ => Subtype.ext (vec2_ext (by simp) (by simp))
      map_smul' := fun _ _ => Subtype.ext (vec2_ext (by simp) (by simp))
      left_inv := fun _ => rfl
      right_inv := fun v => Subtype.ext (vec2_ext rfl
        (by simpa [steinbergGal2] using (congr_fun v.2 0).symm)) }
  have hfk : Module.finrank ℚ (monoKernel steinbergGal2) = 1 := by
    rw [← eKer2.finrank_eq, Module.finrank_self]
  have hfss := steinberg2_ground_compat.2.2.1
  have hm := frobOp_mapsTo_monoKernel steinbergGal2 hfss.2.1.resCard_ne_zero hfss.2.2.2.1
  have hdeg : (invEulerPoly steinbergGal2).natDegree = 1 := by
    rw [euler_deg_eq_of_ker_bot hm (matLin2_ker_bot (by norm_num) (by norm_num)), hfk]
  rcases artinSwanExp_def steinbergGal2 0 with ⟨_, hd⟩
  exact ⟨hwd, hdual, hdeg, by rw [hd, Module.finrank_fin_fun, hfk]⟩
/-- Closed `0`-binder ground theorem on `cmSteinbergFam2`, proving `IsPlaceCompat`, `HasPlaceDual`,
and `IsCaraianiFam`. -/
theorem cmSteinbergFam2_caraiani :
    IsPlaceCompat cmSteinbergFam2 false ∧ HasPlaceDual cmSteinbergFam2 false ∧
      IsCaraianiFam cmSteinbergFam2 := by
  have hrec_fss : IsFrobSemisimple steinbergRec2 :=
    (isFrobSemisimple_htNorm_iff steinbergRec2 3 (by norm_num)).mp
      ((WdEquiv.isFrobSemisimple_iff steinberg2_euler_and_dual.1).mp steinberg2_ground_compat.2.2.1)
  have hall : IsCaraianiFam cmSteinbergFam2 := fun b => by
    cases b
    · exact ⟨⟨steinberg2_ground_compat.2.2.1, hrec_fss,
        by norm_num [cmSteinbergFam2, steinbergRec2], steinberg2_euler_and_dual.1⟩,
        ⟨rfl, rfl, rfl, steinberg2_euler_and_dual.2.1⟩⟩
    · exact ⟨⟨(isFrobSemisimple_htNorm_iff steinbergRec2 3 (by norm_num)).mpr hrec_fss,
        hrec_fss, by norm_num [cmSteinbergFam2, steinbergRec2], WdEquiv.refl _⟩,
        ⟨rfl, rfl, rfl, steinberg2_euler_and_dual.2.1⟩⟩
  exact ⟨(hall false).1, (hall false).2, hall⟩
/-- Closed `0`-binder ground theorem on `cmMixedFam3` at unramified and `(2, 1)` ramified places. -/
theorem cmMixedFam3_caraiani :
    IsCaraianiFam cmMixedFam3 ∧ (invEulerPoly unramGal3).natDegree = 3 ∧
      (invEulerPoly ramifiedGal3).natDegree = 2 ∧ artinSwanExp ramifiedGal3 0 = 1 := by
  have hrank3 : 2 ≤ Module.finrank ℚ (Fin 3 → ℚ) := by
    rw [Module.finrank_fin_fun]
    decide
  have hfss_unram_rec : IsFrobSemisimple unramRec3 := by
    refine ⟨hrank3, ⟨by decide, by decide, by decide, by decide⟩,
      diag3_ss (by norm_num) (by norm_num) (by norm_num), by simp [unramRec3], ?_⟩
    rw [Module.finrank_fin_fun]
    simp [unramRec3]
  have hfss_unram_gal : IsFrobSemisimple unramGal3 :=
    (isFrobSemisimple_htNorm_iff unramRec3 7 (by norm_num)).mpr hfss_unram_rec
  have hdual_unram : IsDualPair unramRec3 unramRec3 := by
    simpa [unramRec3, zeroMonoCollapse, ramifiedRec3, matLin3_zero_eq] using diag3_selfDual 0
  have hfss_ram_rec : IsFrobSemisimple ramifiedRec3 := by
    refine ⟨hrank3, ⟨by decide, by decide, by decide, by decide⟩,
      diag3_ss (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩
    · simp only [ramifiedRec3, matLin3_tri_comp, matLin3_tri_smul]
      exact matLin3_tri_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · rw [Module.finrank_fin_fun, pow_three, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
      simp only [ramifiedRec3, matLin3_tri_comp, ← matLin3_zero_eq]
      exact matLin3_tri_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
  have hsc : htScale (Module.finrank ℚ (Fin 3 → ℚ)) (7 : ℚ) (by norm_num) = 1 / 49 := by
    rw [Module.finrank_fin_fun]
    unfold htScale
    norm_num
  have hwd_ram_map : IsWdMap (htNormalize ramifiedRec3 7 (by norm_num))
      ramifiedGal3 ramifiedConj3 := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp only [htNormalize_frobOp, hsc, ramifiedRec3, ramifiedGal3, ramifiedConj3_toLin,
        matLin3_tri_smul, matLin3_tri_comp]
      exact matLin3_tri_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · simp only [htNormalize_monoOp, ramifiedRec3, ramifiedGal3, ramifiedConj3_toLin,
        matLin3_tri_comp]
      exact matLin3_tri_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
  have hwd_ram : WdEquiv ramifiedGal3 (htNormalize ramifiedRec3 7 (by norm_num)) :=
    ⟨ramifiedConj3.symm, hwd_ram_map.symm⟩
  have hfss_ram_gal : IsFrobSemisimple ramifiedGal3 :=
    (WdEquiv.isFrobSemisimple_iff hwd_ram.symm).mp
      ((isFrobSemisimple_htNorm_iff ramifiedRec3 7 (by norm_num)).mpr hfss_ram_rec)
  have hdual_ram : IsDualPair ramifiedRec3 ramifiedRec3 := by
    simpa [ramifiedRec3] using diag3_selfDual 1
  have hfam : IsCaraianiFam cmMixedFam3 := fun i => by
    fin_cases i
    · exact ⟨⟨hfss_unram_gal, hfss_unram_rec, by norm_num [cmMixedFam3, unramRec3, ramifiedRec3],
        WdEquiv.refl _⟩, ⟨rfl, rfl, rfl, hdual_unram⟩⟩
    · exact ⟨⟨hfss_unram_gal, hfss_unram_rec, by norm_num [cmMixedFam3, unramRec3, ramifiedRec3],
        WdEquiv.refl _⟩, ⟨rfl, rfl, rfl, hdual_unram⟩⟩
    · exact ⟨⟨hfss_ram_gal, hfss_ram_rec, by norm_num [cmMixedFam3, ramifiedRec3], hwd_ram⟩,
        ⟨rfl, rfl, rfl, hdual_ram⟩⟩
    · exact ⟨⟨hfss_ram_gal, hfss_ram_rec, by norm_num [cmMixedFam3, ramifiedRec3], hwd_ram⟩,
        ⟨rfl, rfl, rfl, hdual_ram⟩⟩
  have hk_unram : LinearMap.ker unramGal3.frobOp = ⊥ := by
    have hf : unramGal3.frobOp = matLin3 (1 / 7) 0 0 0 (1 / 343) 0 0 0 (-1 / 49) := by
      simp only [unramGal3, htNormalize_frobOp, hsc, unramRec3, zeroMonoCollapse_frobOp,
        ramifiedRec3, matLin3_tri_smul]
      exact matLin3_tri_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    rw [hf]
    exact matLin3_ker_bot (by norm_num) (by norm_num) (by norm_num)
  have hdeg_unram : (invEulerPoly unramGal3).natDegree = 3 := by
    have hm : ∀ x ∈ monoKernel unramGal3, unramGal3.frobOp x ∈ monoKernel unramGal3 :=
      fun _ _ => rfl
    rw [euler_deg_eq_of_ker_bot hm hk_unram,
      ((monoOp_zero_iff_finrank unramGal3).2).mp rfl, Module.finrank_fin_fun]
  let eKer3 : (Fin 2 → ℚ) ≃ₗ[ℚ] monoKernel ramifiedGal3 :=
    { toFun := fun u => ⟨![u 0, 0, u 1], vec3_ext (by simp [ramifiedGal3])
        (by simp [ramifiedGal3]) (by simp [ramifiedGal3])⟩
      invFun := fun v => ![v.1 0, v.1 2]
      map_add' := fun _ _ => Subtype.ext (vec3_ext (by simp) (by simp) (by simp))
      map_smul' := fun _ _ => Subtype.ext (vec3_ext (by simp) (by simp) (by simp))
      left_inv := fun _ => vec2_ext rfl rfl
      right_inv := fun v => Subtype.ext (vec3_ext rfl
        (by simpa [ramifiedGal3] using (congr_fun v.2 0).symm) rfl) }
  have hfk3 : Module.finrank ℚ (monoKernel ramifiedGal3) = 2 := by
    rw [← eKer3.finrank_eq, Module.finrank_fin_fun]
  have hm_ram := frobOp_mapsTo_monoKernel ramifiedGal3
    hfss_ram_gal.2.1.resCard_ne_zero hfss_ram_gal.2.2.2.1
  have hdeg_ram : (invEulerPoly ramifiedGal3).natDegree = 2 := by
    rw [euler_deg_eq_of_ker_bot hm_ram (matLin3_ker_bot (by norm_num) (by norm_num) (by norm_num)),
      hfk3]
  rcases artinSwanExp_def ramifiedGal3 0 with ⟨_, hd⟩
  exact ⟨hfam, hdeg_unram, hdeg_ram, by rw [hd, Module.finrank_fin_fun, hfk3]⟩
/-- Counterexample (i) parameter: `N = 0` monodromy collapse of `steinbergGal2`. -/
def steinbergZeroMono2 : WeilDeligneRep ℚ (Fin 2 → ℚ) := zeroMonoCollapse steinbergGal2
/-- Sharpness (i): `WeilOnlyEquiv` fails `WdEquiv` and alters Euler degrees and conductors. -/
theorem sharp_weilOnly_not_wd :
    WeilOnlyEquiv steinbergGal2 steinbergZeroMono2 ∧ ¬ WdEquiv steinbergGal2 steinbergZeroMono2 ∧
      (invEulerPoly steinbergZeroMono2).natDegree = 2 ∧ artinSwanExp steinbergZeroMono2 0 = 0 := by
  have hN : steinbergGal2.monoOp ≠ 0 := fun h0 => by
    have hv := congr_fun (LinearMap.congr_fun h0 ![0, 1]) 0
    simp [steinbergGal2] at hv
  have hm : ∀ x ∈ monoKernel steinbergZeroMono2,
      steinbergZeroMono2.frobOp x ∈ monoKernel steinbergZeroMono2 := fun _ _ => rfl
  have hdeg : (invEulerPoly steinbergZeroMono2).natDegree = 2 := by
    rw [euler_deg_eq_of_ker_bot hm (matLin2_ker_bot (by norm_num) (by norm_num)),
      ((monoOp_zero_iff_finrank steinbergZeroMono2).2).mp rfl, Module.finrank_fin_fun]
  exact ⟨weilOnlyEquiv_zeroMono steinbergGal2, not_wdEquiv_zeroMono hN, hdeg,
    (artinSwanExp_eq_zero_iff steinbergZeroMono2 0).mpr ⟨rfl, rfl⟩⟩
/-- Counterexample (ii) parameter: unipotent Jordan Frobenius `![![7, 1], ![0, 7]]` with `N = 0`. -/
def unipotentFrob2 : WeilDeligneRep ℚ (Fin 2 → ℚ) := ⟨5, 9, matLin2 7 1 0 7, 0⟩
/-- Sharpness (ii): non-semisimple Frobenius `![![7, 1], ![0, 7]]` fails `IsFrobSemisimple`. -/
theorem sharp_nonSemisimple_frob :
    IsTameArith unipotentFrob2 ∧ IsWeylMono unipotentFrob2 ∧
      ¬ Module.End.IsSemisimple unipotentFrob2.frobOp ∧ ¬ IsFrobSemisimple unipotentFrob2 := by
  have htame : IsTameArith unipotentFrob2 := ⟨by decide, by decide, by decide, by decide⟩
  have hweyl : IsWeylMono unipotentFrob2 := by
    refine ⟨by simp [unipotentFrob2], ?_⟩
    rw [Module.finrank_fin_fun]
    simp [unipotentFrob2]
  have hnss : ¬ Module.End.IsSemisimple unipotentFrob2.frobOp := fun hss => by
    have hss' := (Module.End.isSemisimple_sub_algebraMap_iff (μ := (7 : ℚ))).mpr hss
    have hnil : IsNilpotent (unipotentFrob2.frobOp - algebraMap ℚ _ 7) := ⟨2, by
      rw [pow_two, Module.End.mul_eq_comp]
      change (matLin2 7 1 0 7 - algebraMap ℚ _ 7).comp (matLin2 7 1 0 7 - algebraMap ℚ _ 7) = 0
      rw [matLin2_sub_alg, matLin2_comp, ← matLin2_zero_eq]
      exact matLin2_congr (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    have hv := congr_fun (LinearMap.congr_fun
      (Module.End.eq_zero_of_isNilpotent_isSemisimple hnil hss') ![0, 1]) 0
    have hl : (unipotentFrob2.frobOp - algebraMap ℚ _ 7) ![0, 1] 0 = 1 := by
      change matLin2 7 1 0 7 ![0, 1] 0 - 7 * (![0, 1] : Fin 2 → ℚ) 0 = 1
      rw [matLin2_zero]
      norm_num
    exact one_ne_zero (hl ▸ hv)
  exact ⟨htame, hweyl, hnss, fun hf => hnss hf.2.2.1⟩
/-- Sharpness (iii): omitting Harris–Taylor `q_w^{(1 - n)/2}` shift breaks CHT dual reflection. -/
theorem sharp_omitted_ht_shift :
    ¬ WdEquiv steinbergRec2
        (cycTwist (dualWd steinbergRec2 (matLin2 (1 / 3) 0 0 3))
          (-1) (by norm_num [dualWd, steinbergRec2])) := by
  rintro ⟨e, _, _, hF, _⟩
  have heig : steinbergRec2.frobOp ![(1 : ℚ), 0] = (3 : ℚ) • ![(1 : ℚ), 0] :=
    vec2_ext (by simp [steinbergRec2]) (by simp [steinbergRec2])
  have hfe := LinearMap.congr_fun hF ![(1 : ℚ), 0]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, heig, map_smul] at hfe
  have h0 := LinearMap.congr_fun hfe.symm ![(1 : ℚ), 0]
  have h1 := LinearMap.congr_fun hfe.symm ![(0 : ℚ), 1]
  simp only [cycTwist, dualWd, steinbergRec2, LinearMap.smul_apply, LinearMap.dualMap_apply,
    smul_eq_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0] at h0 h1
  rw [show matLin2 (1 / 3) 0 0 3 ![(1 : ℚ), 0] = (1 / 3 : ℚ) • ![(1 : ℚ), 0] from
    vec2_ext (by simp) (by simp), map_smul, smul_eq_mul] at h0
  rw [show matLin2 (1 / 3) 0 0 3 ![(0 : ℚ), 1] = (3 : ℚ) • ![(0 : ℚ), 1] from
    vec2_ext (by simp) (by simp), map_smul, smul_eq_mul] at h1
  norm_num at h0 h1
  have z0 : (e ![(1 : ℚ), 0]) ![(1 : ℚ), 0] = 0 := by linarith
  have z1 : (e ![(1 : ℚ), 0]) ![(0 : ℚ), 1] = 0 := by linarith
  have he_zero : e ![(1 : ℚ), 0] = 0 := LinearMap.ext fun w => by
    rw [LinearMap.zero_apply, vec2_decomp w, map_add, map_smul, map_smul, z0, z1,
      smul_zero, smul_zero, add_zero]
  exact one_ne_zero (congr_fun (e.injective (he_zero.trans (map_zero e).symm)) 0)
/-- Counterexample (iv) parameter: wild `w ∣ ℓ` parameters `(ℓ, q_w) = (5, 25)`. -/
def wildPlace2 : WeilDeligneRep ℚ (Fin 2 → ℚ) := ⟨5, 25, matLin2 2 0 0 3, 0⟩
/-- Sharpness (iv): `(ℓ, q_w) = (5, 25)` violates `Nat.Coprime` and `IsTameArith`. -/
theorem sharp_wild_coprime :
    Module.End.IsSemisimple wildPlace2.frobOp ∧ IsWeylMono wildPlace2 ∧
      ¬ IsTameArith wildPlace2 ∧ ¬ IsFrobSemisimple wildPlace2 := by
  have hweyl : IsWeylMono wildPlace2 := by
    refine ⟨by simp [wildPlace2], ?_⟩
    rw [Module.finrank_fin_fun]
    simp [wildPlace2]
  have hnt : ¬ IsTameArith wildPlace2 := fun ht => absurd ht.2.2.2 (by decide)
  exact ⟨diag2_ss (by norm_num), hweyl, hnt, fun hf => hnt hf.2.1⟩
/-- Counterexample (v) parameter: `diag(2, 3)` with `N = E_{01}` violating `Φ N = 9 N Φ`. -/
def badCommut2 : WeilDeligneRep ℚ (Fin 2 → ℚ) := ⟨5, 9, matLin2 2 0 0 3, matLin2 0 1 0 0⟩
/-- Sharpness (v): mismatched eigenvalue ratio (`2 / 3 ≠ 9`) breaks `IsWeylMono`. -/
theorem sharp_bad_commut :
    IsTameArith badCommut2 ∧ Module.End.IsSemisimple badCommut2.frobOp ∧
      ¬ IsWeylMono badCommut2 ∧ ¬ IsFrobSemisimple badCommut2 := by
  have htame : IsTameArith badCommut2 := ⟨by decide, by decide, by decide, by decide⟩
  have hnw : ¬ IsWeylMono badCommut2 := fun hw => by
    have hv := congr_fun (LinearMap.congr_fun hw.1 ![0, 1]) 0
    simp only [badCommut2, LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, matLin2_zero, matLin2_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hv
    norm_num at hv
  exact ⟨htame, diag2_ss (by norm_num), hnw, fun hf => hnw hf.2.2.2⟩
end GroundProducersAndSharpness
end NumberTheory.GaloisRepresentations.TameLocalCompatibility
