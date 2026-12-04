module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Ideal.Operations

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Ordinary Barsotti–Tate Frobenius–Verschiebung Idempotents and Connected–Étale Slope Splitting

$R$-linear theory of Barsotti–Tate Frobenius–Verschiebung endomorphism pairs $(F, V)$ and
canonical ordinary connected–étale slope splittings over modulo-$p^n$ base rings (Hida 2004,
§6.2, Katz 1973, §§2–3, Lan 2013, Ch. 5–7).

## Main declarations

- `IsBarsottiTatePair`, `OrdinarySlopeSplitting`, `OrdinarySlopeSplitting.slopeDecompEquiv`,
  `OrdinarySlopeSplitting.conj_comp_conj`, `conj_comp_conj`,
  `OrdinarySlopeSplitting.etaleSubmodule_eq_range_pow_F`,
  `OrdinarySlopeSplitting.connectedSubmodule_eq_ker_pow_F`,
  `OrdinarySlopeSplitting.etaleProj_unique`, `OrdinarySlopeSplitting.subsingleton`,
  `intertwine_etaleProj`, `henselIdempotentStep`, `henselIdempotentStep_sq_sub_self`,
  `zmod_p_pow_eq_zero`, `blockOrdinarySlopeSplitting`, `witnessOrdinarySlopeSplitting3211`,
  `witnessOrdinarySlopeSplitting5221`, `supersingularModPSq_isEmpty_ordinarySlopeSplitting`,
  `supersingularModP_range_inf_ker_ne_bot`.
-/

@[expose] public section

open scoped TensorProduct

namespace UnitaryShimura.OrdinaryIgusaTrivialization.BarsottiSlopeSplitting

/-! ### 1. Barsotti–Tate Frobenius–Verschiebung Endomorphism Pairs -/

section BarsottiTatePairs

variable {R : Type*} [CommRing R] {D : Type*} [AddCommGroup D] [Module R D]

/-- Barsotti–Tate Frobenius–Verschiebung pair (`\label{def:bss-bt-pair}`). -/
def IsBarsottiTatePair (p : ℕ) (F V : D →ₗ[R] D) : Prop :=
  F.comp V = (p : R) • LinearMap.id ∧ V.comp F = (p : R) • LinearMap.id
/-- Definitional unfolding of `IsBarsottiTatePair` (`\label{def:bss-bt-pair}`). -/
theorem isBarsottiTatePair_def (p : ℕ) (F V : D →ₗ[R] D) : IsBarsottiTatePair p F V ↔
      F.comp V = (p : R) • LinearMap.id ∧ V.comp F = (p : R) • LinearMap.id := Iff.rfl
/-- Scalar multiplication `(p • id, id)` forms a Barsotti–Tate pair (`\label{def:bss-bt-pair}`). -/
theorem isBarsottiTatePair_smul_id (p : ℕ) :
    IsBarsottiTatePair p ((p : R) • (LinearMap.id : D →ₗ[R] D)) (LinearMap.id : D →ₗ[R] D) :=
  ⟨LinearMap.ext fun _ => by simp, LinearMap.ext fun _ => by simp⟩

namespace IsBarsottiTatePair

/-- Pointwise identity `F (V x) = (p : R) • x` (`\label{def:bss-bt-pair}`). -/
theorem apply_fv {p : ℕ} {F V : D →ₗ[R] D} (h : IsBarsottiTatePair p F V) (x : D) :
    F (V x) = (p : R) • x := by simpa using LinearMap.congr_fun h.1 x
/-- Pointwise identity `V (F x) = (p : R) • x` (`\label{def:bss-bt-pair}`). -/
theorem apply_vf {p : ℕ} {F V : D →ₗ[R] D} (h : IsBarsottiTatePair p F V) (x : D) :
    V (F x) = (p : R) • x := by simpa using LinearMap.congr_fun h.2 x
/-- Connected–étale duality swapping `(F, V)` (`\label{def:bss-ordinary-splitting}`). -/
theorem symm {p : ℕ} {F V : D →ₗ[R] D} (h : IsBarsottiTatePair p F V) :
    IsBarsottiTatePair p V F := ⟨h.2, h.1⟩
/-- Frobenius and Verschiebung commute under composition (`\label{prop:bss-bt-pair-basic}`). -/
theorem comm {p : ℕ} {F V : D →ₗ[R] D} (h : IsBarsottiTatePair p F V) :
    F.comp V = V.comp F := h.1.trans h.2.symm
/-- Frobenius and Verschiebung commute in `Module.End R D` (`\label{prop:bss-bt-pair-basic}`). -/
theorem commute {p : ℕ} {F V : D →ₗ[R] D} (h : IsBarsottiTatePair p F V) : Commute F V := h.comm
/-- Power law `(F ^ k).comp (V ^ k) = (p : R) ^ k • id` (`\label{prop:bss-bt-pair-basic}`). -/
theorem pow_comp_pow {p : ℕ} {F V : D →ₗ[R] D} (h : IsBarsottiTatePair p F V) (k : ℕ) :
    (F ^ k).comp (V ^ k) = ((p : R) ^ k) • LinearMap.id := by
  change F ^ k * V ^ k = ((p : R) ^ k) • (1 : D →ₗ[R] D)
  calc
    F ^ k * V ^ k = (F * V) ^ k := (h.commute.mul_pow k).symm
    _ = ((p : R) • (1 : D →ₗ[R] D)) ^ k := by rw [Module.End.mul_eq_comp, h.1, Module.End.one_eq_id]
    _ = ((p : R) ^ k) • (1 : D →ₗ[R] D) := by rw [smul_pow, one_pow]
/-- `(F ^ k, V ^ k)` is a `p ^ k` Barsotti–Tate pair (`\label{prop:bss-bt-pair-basic}`). -/
theorem pow {p : ℕ} {F V : D →ₗ[R] D} (h : IsBarsottiTatePair p F V) (k : ℕ) :
    IsBarsottiTatePair (p ^ k) (F ^ k) (V ^ k) :=
  ⟨by simpa [Nat.cast_pow] using h.pow_comp_pow k,
   by simpa [Nat.cast_pow] using h.symm.pow_comp_pow k⟩
/-- Every element in `ker (F ^ k)` is killed by `(p : R) ^ k` (`\label{prop:bss-bt-pair-basic}`). -/
theorem ker_pow_F_le {p : ℕ} {F V : D →ₗ[R] D} (h : IsBarsottiTatePair p F V) (k : ℕ) :
    LinearMap.ker (F ^ k) ≤ LinearMap.ker (((p : R) ^ k) • (LinearMap.id : D →ₗ[R] D)) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  have h1 := LinearMap.congr_fun (h.symm.pow_comp_pow k) x
  simp only [LinearMap.comp_apply, hx, map_zero] at h1
  exact h1.symm
/-- Inclusion `(p : R) ^ k • D ≤ range (F ^ k)` (`\label{prop:bss-bt-pair-basic}`). -/
theorem range_smul_le_range_pow_F {p : ℕ} {F V : D →ₗ[R] D} (h : IsBarsottiTatePair p F V) (k : ℕ) :
    LinearMap.range (((p : R) ^ k) • (LinearMap.id : D →ₗ[R] D)) ≤ LinearMap.range (F ^ k) := by
  rintro y ⟨x, rfl⟩
  exact ⟨(V ^ k) x, by simpa using LinearMap.congr_fun (h.pow_comp_pow k) x⟩
/-- Modulo `p ^ n = 0`, `range (V ^ n) ≤ ker (F ^ n)` (`\label{prop:bss-bt-pair-basic}`). -/
theorem range_pow_V_le_ker_pow_F_of_p_pow_eq_zero {p n : ℕ} {F V : D →ₗ[R] D}
    (h : IsBarsottiTatePair p F V) (hp : (p : R) ^ n = 0) :
    LinearMap.range (V ^ n) ≤ LinearMap.ker (F ^ n) := by
  rintro y ⟨x, rfl⟩
  rw [LinearMap.mem_ker]
  have h0 : (F ^ n).comp (V ^ n) = 0 := by rw [h.pow_comp_pow n, hp, zero_smul]
  simpa using LinearMap.congr_fun h0 x
/-- Direct-product stability of Barsotti–Tate pairs (`\label{prop:bss-bt-pair-basic}`). -/
theorem prod {D₂ : Type*} [AddCommGroup D₂] [Module R D₂]
    {p : ℕ} {F₁ V₁ : D →ₗ[R] D} {F₂ V₂ : D₂ →ₗ[R] D₂}
    (h₁ : IsBarsottiTatePair p F₁ V₁) (h₂ : IsBarsottiTatePair p F₂ V₂) :
    IsBarsottiTatePair p (F₁.prodMap F₂) (V₁.prodMap V₂) :=
  ⟨LinearMap.ext fun x => Prod.ext (h₁.apply_fv x.1) (h₂.apply_fv x.2),
   LinearMap.ext fun x => Prod.ext (h₁.apply_vf x.1) (h₂.apply_vf x.2)⟩
/-- Conjugation stability of Barsotti–Tate pairs (`\label{prop:bss-bt-pair-basic}`). -/
theorem conj {D₂ : Type*} [AddCommGroup D₂] [Module R D₂]
    {p : ℕ} {F V : D →ₗ[R] D} (h : IsBarsottiTatePair p F V) (e : D ≃ₗ[R] D₂) :
    IsBarsottiTatePair p (e.conj F) (e.conj V) :=
  ⟨LinearMap.ext fun x => by simp [LinearEquiv.conj_apply, h.apply_fv],
   LinearMap.ext fun x => by simp [LinearEquiv.conj_apply, h.apply_vf]⟩
/-- Base-change stability over an `R`-algebra (`\label{prop:bss-bt-pair-basic}`). -/
theorem baseChange (S : Type*) [CommRing S] [Algebra R S]
    {p : ℕ} {F V : D →ₗ[R] D} (h : IsBarsottiTatePair p F V) :
    IsBarsottiTatePair p (F.baseChange S) (V.baseChange S) := by
  refine ⟨?_, ?_⟩
  · ext x
    simp [h.apply_fv, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
  · ext x
    simp [h.apply_vf, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
/-- Submodule restriction of a Barsotti–Tate pair (`\label{prop:bss-bt-pair-basic}`). -/
theorem restrict {p : ℕ} {F V : D →ₗ[R] D} (h : IsBarsottiTatePair p F V)
    {W : Submodule R D} (hF : ∀ x ∈ W, F x ∈ W) (hV : ∀ x ∈ W, V x ∈ W) :
    IsBarsottiTatePair p (F.restrict hF) (V.restrict hV) :=
  ⟨LinearMap.ext fun x => Subtype.ext (h.apply_fv x.1),
   LinearMap.ext fun x => Subtype.ext (h.apply_vf x.1)⟩

end IsBarsottiTatePair

end BarsottiTatePairs

/-! ### 2. Canonical Connected–Étale Ordinary Slope Splitting -/

section OrdinarySlopeSplittingSection

/-- An *ordinary connected–étale slope splitting* of level `n`
(`\label{def:bss-ordinary-splitting}`) for `(D, F, V)` consists of `IsBarsottiTatePair p F V`,
`(p : R) ^ n = 0`, an idempotent `etaleProj` commuting with `F` and `V`, and normalized partial
inverses `etaleFInv` for `F` on `range etaleProj` and `connectedVInv` for `V` on `ker etaleProj`. -/
structure OrdinarySlopeSplitting
    (R : Type*) [CommRing R] (D : Type*) [AddCommGroup D] [Module R D]
    (p n : ℕ) (F V : D →ₗ[R] D) where
  /-- The underlying Frobenius–Verschiebung Barsotti–Tate endomorphism relation. -/
  isBarsottiTate : IsBarsottiTatePair p F V
  /-- The level-`n` characteristic-`p^n` torsion relation `(p : R) ^ n = 0` in `R`. -/
  p_pow_eq_zero : (p : R) ^ n = 0
  /-- The idempotent étale slope projector `e : D →ₗ[R] D`. -/
  etaleProj : D →ₗ[R] D
  /-- Idempotence `e ∘ e = e` of the étale projector. -/
  etaleProj_idem : etaleProj.comp etaleProj = etaleProj
  /-- Commutation `e ∘ F = F ∘ e` of the étale projector with Frobenius. -/
  etaleProj_comm_F : etaleProj.comp F = F.comp etaleProj
  /-- Commutation `e ∘ V = V ∘ e` of the étale projector with Verschiebung. -/
  etaleProj_comm_V : etaleProj.comp V = V.comp etaleProj
  /-- Normalized partial inverse `G : D →ₗ[R] D` of `F` supported on `range etaleProj`. -/
  etaleFInv : D →ₗ[R] D
  /-- Support normalization `e ∘ G = G` placing `range etaleFInv ≤ range etaleProj`. -/
  etaleProj_comp_etaleFInv : etaleProj.comp etaleFInv = etaleFInv
  /-- Right inverse relation `F ∘ G = e` on the étale summand. -/
  F_comp_etaleFInv : F.comp etaleFInv = etaleProj
  /-- Left inverse relation `G ∘ (F ∘ e) = e` on the étale summand. -/
  etaleFInv_comp_F_etaleProj : etaleFInv.comp (F.comp etaleProj) = etaleProj
  /-- Normalized partial inverse `H : D →ₗ[R] D` of `V` supported on `ker etaleProj`. -/
  connectedVInv : D →ₗ[R] D
  /-- Support normalization `e ∘ H = 0` placing `range connectedVInv ≤ ker etaleProj`. -/
  etaleProj_comp_connectedVInv : etaleProj.comp connectedVInv = 0
  /-- Right inverse relation `V ∘ H = id - e` on the connected summand. -/
  V_comp_connectedVInv : V.comp connectedVInv = LinearMap.id - etaleProj
  /-- Left inverse relation `H ∘ (V ∘ (id - e)) = id - e` on the connected summand. -/
  connectedVInv_comp_V_connected :
    connectedVInv.comp (V.comp (LinearMap.id - etaleProj)) = LinearMap.id - etaleProj

namespace OrdinarySlopeSplitting

variable {R : Type*} [CommRing R] {D : Type*} [AddCommGroup D] [Module R D]
variable {p n : ℕ} {F V : D →ₗ[R] D}

/-- Complementary connected projector `id - etaleProj` (`\label{def:bss-ordinary-splitting}`). -/
def connectedProj (S : OrdinarySlopeSplitting R D p n F V) : D →ₗ[R] D := LinearMap.id - S.etaleProj
/-- Definitional formula for `connectedProj` (`\label{def:bss-ordinary-splitting}`). -/
theorem connectedProj_def (S : OrdinarySlopeSplitting R D p n F V) :
    S.connectedProj = LinearMap.id - S.etaleProj := rfl
/-- Pointwise evaluation of `connectedProj` (`\label{def:bss-ordinary-splitting}`). -/
theorem connectedProj_apply (S : OrdinarySlopeSplitting R D p n F V) (x : D) :
    S.connectedProj x = x - S.etaleProj x := rfl
/-- Partition of unity `etaleProj + connectedProj = id` (`\label{def:bss-ordinary-splitting}`). -/
theorem etaleProj_add_connectedProj (S : OrdinarySlopeSplitting R D p n F V) :
    S.etaleProj + S.connectedProj = LinearMap.id := add_sub_cancel S.etaleProj LinearMap.id
/-- The slope-`0` étale submodule `range etaleProj` (`\label{def:bss-ordinary-splitting}`). -/
def etaleSubmodule (S : OrdinarySlopeSplitting R D p n F V) : Submodule R D :=
  LinearMap.range S.etaleProj
/-- Definitional formula for `etaleSubmodule` (`\label{def:bss-ordinary-splitting}`). -/
theorem etaleSubmodule_def (S : OrdinarySlopeSplitting R D p n F V) :
    S.etaleSubmodule = LinearMap.range S.etaleProj := rfl
/-- The slope-`1` connected submodule `ker etaleProj` (`\label{def:bss-ordinary-splitting}`). -/
def connectedSubmodule (S : OrdinarySlopeSplitting R D p n F V) : Submodule R D :=
  LinearMap.ker S.etaleProj
/-- Definitional formula for `connectedSubmodule` (`\label{def:bss-ordinary-splitting}`). -/
theorem connectedSubmodule_def (S : OrdinarySlopeSplitting R D p n F V) :
    S.connectedSubmodule = LinearMap.ker S.etaleProj := rfl
private theorem etaleProj_apply_etaleProj (S : OrdinarySlopeSplitting R D p n F V) (x : D) :
    S.etaleProj (S.etaleProj x) = S.etaleProj x := LinearMap.congr_fun S.etaleProj_idem x
/-- Membership `x ∈ etaleSubmodule ↔ etaleProj x = x` (`\label{def:bss-ordinary-splitting}`). -/
theorem mem_etaleSubmodule_iff (S : OrdinarySlopeSplitting R D p n F V) (x : D) :
    x ∈ S.etaleSubmodule ↔ S.etaleProj x = x :=
  ⟨fun ⟨y, hy⟩ => hy ▸ S.etaleProj_apply_etaleProj y, fun hx => ⟨x, hx⟩⟩
/-- `x ∈ connectedSubmodule ↔ etaleProj x = 0` (`\label{def:bss-ordinary-splitting}`). -/
theorem mem_connectedSubmodule_iff (S : OrdinarySlopeSplitting R D p n F V) (x : D) :
    x ∈ S.connectedSubmodule ↔ S.etaleProj x = 0 := Iff.rfl
/-- Orthogonality `etaleProj ∘ connectedProj = 0` (`\label{def:bss-ordinary-splitting}`). -/
theorem etaleProj_comp_connectedProj (S : OrdinarySlopeSplitting R D p n F V) :
    S.etaleProj.comp S.connectedProj = 0 := by
  rw [S.connectedProj_def, LinearMap.comp_sub, LinearMap.comp_id, S.etaleProj_idem, sub_self]
private theorem connectedProj_comp_etaleProj (S : OrdinarySlopeSplitting R D p n F V) :
    S.connectedProj.comp S.etaleProj = 0 := by
  rw [S.connectedProj_def, LinearMap.sub_comp, LinearMap.id_comp, S.etaleProj_idem, sub_self]
/-- Idempotence `connectedProj ∘ connectedProj = connectedProj`
(`\label{def:bss-ordinary-splitting}`). -/
theorem connectedProj_idem (S : OrdinarySlopeSplitting R D p n F V) :
    S.connectedProj.comp S.connectedProj = S.connectedProj := by
  rw [S.connectedProj_def, LinearMap.comp_sub, LinearMap.comp_id, ← S.connectedProj_def,
    S.connectedProj_comp_etaleProj, sub_zero]
/-- Commutation `connectedProj ∘ F = F ∘ connectedProj` (`\label{def:bss-ordinary-splitting}`). -/
theorem connectedProj_comm_F (S : OrdinarySlopeSplitting R D p n F V) :
    S.connectedProj.comp F = F.comp S.connectedProj := by
  rw [S.connectedProj_def, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp,
    LinearMap.comp_id, S.etaleProj_comm_F]
/-- Commutation `connectedProj ∘ V = V ∘ connectedProj` (`\label{def:bss-ordinary-splitting}`). -/
theorem connectedProj_comm_V (S : OrdinarySlopeSplitting R D p n F V) :
    S.connectedProj.comp V = V.comp S.connectedProj := by
  rw [S.connectedProj_def, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp,
    LinearMap.comp_id, S.etaleProj_comm_V]
/-- Absorption `connectedProj ∘ connectedVInv = connectedVInv`
(`\label{def:bss-ordinary-splitting}`). -/
theorem connectedProj_comp_connectedVInv (S : OrdinarySlopeSplitting R D p n F V) :
    S.connectedProj.comp S.connectedVInv = S.connectedVInv := by
  rw [S.connectedProj_def, LinearMap.sub_comp, LinearMap.id_comp,
    S.etaleProj_comp_connectedVInv, sub_zero]
/-- Annihilation `connectedProj ∘ etaleFInv = 0` (`\label{def:bss-ordinary-splitting}`). -/
theorem connectedProj_comp_etaleFInv (S : OrdinarySlopeSplitting R D p n F V) :
    S.connectedProj.comp S.etaleFInv = 0 := by
  rw [S.connectedProj_def, LinearMap.sub_comp, LinearMap.id_comp,
    S.etaleProj_comp_etaleFInv, sub_self]
/-- Connected–étale duality swapping `(F, V)` (`\label{def:bss-ordinary-splitting}`). -/
def symm (S : OrdinarySlopeSplitting R D p n F V) : OrdinarySlopeSplitting R D p n V F where
  isBarsottiTate := S.isBarsottiTate.symm
  p_pow_eq_zero := S.p_pow_eq_zero
  etaleProj := S.connectedProj
  etaleProj_idem := S.connectedProj_idem
  etaleProj_comm_F := S.connectedProj_comm_V
  etaleProj_comm_V := S.connectedProj_comm_F
  etaleFInv := S.connectedVInv
  etaleProj_comp_etaleFInv := S.connectedProj_comp_connectedVInv
  F_comp_etaleFInv := S.V_comp_connectedVInv
  etaleFInv_comp_F_etaleProj := S.connectedVInv_comp_V_connected
  connectedVInv := S.etaleFInv
  etaleProj_comp_connectedVInv := S.connectedProj_comp_etaleFInv
  V_comp_connectedVInv := by rw [S.connectedProj_def, sub_sub_cancel, S.F_comp_etaleFInv]
  connectedVInv_comp_V_connected := by
    rw [S.connectedProj_def, sub_sub_cancel, S.etaleFInv_comp_F_etaleProj]
@[scoped simp] theorem etaleProj_symm (S : OrdinarySlopeSplitting R D p n F V) :
    S.symm.etaleProj = S.connectedProj := rfl
@[scoped simp] theorem etaleFInv_symm (S : OrdinarySlopeSplitting R D p n F V) :
    S.symm.etaleFInv = S.connectedVInv := rfl
@[scoped simp] theorem connectedVInv_symm (S : OrdinarySlopeSplitting R D p n F V) :
    S.symm.connectedVInv = S.etaleFInv := rfl
private theorem connectedProj_symm (S : OrdinarySlopeSplitting R D p n F V) :
    S.symm.connectedProj = S.etaleProj := sub_sub_cancel LinearMap.id S.etaleProj
private theorem mem_connectedSubmodule_iff_connectedProj
    (S : OrdinarySlopeSplitting R D p n F V) (x : D) :
    x ∈ S.connectedSubmodule ↔ S.connectedProj x = x := by
  rw [S.mem_connectedSubmodule_iff, S.connectedProj_apply, sub_eq_self]
private theorem etaleSubmodule_symm (S : OrdinarySlopeSplitting R D p n F V) :
    S.symm.etaleSubmodule = S.connectedSubmodule := by
  ext x
  rw [S.symm.mem_etaleSubmodule_iff, S.etaleProj_symm, S.mem_connectedSubmodule_iff_connectedProj]
private theorem connectedSubmodule_symm (S : OrdinarySlopeSplitting R D p n F V) :
    S.symm.connectedSubmodule = S.etaleSubmodule := by
  ext x
  rw [S.symm.mem_connectedSubmodule_iff, S.etaleProj_symm, S.connectedProj_apply,
    sub_eq_zero, eq_comm, S.mem_etaleSubmodule_iff]
/-- `IsCompl etaleSubmodule connectedSubmodule` (`\label{thm:bss-slope-decomp}`). -/
theorem isCompl_etale_connected (S : OrdinarySlopeSplitting R D p n F V) :
    IsCompl S.etaleSubmodule S.connectedSubmodule := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    exact fun x hx_et hx_conn => ((S.mem_etaleSubmodule_iff x).mp hx_et).symm.trans hx_conn
  · rw [codisjoint_iff]
    ext x
    simp only [Submodule.mem_top, iff_true]
    rw [← add_sub_cancel (S.etaleProj x) x, ← S.connectedProj_apply]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ (LinearMap.congr_fun S.etaleProj_comp_connectedProj x)
/-- Direct-sum isomorphism `D ≃ₗ[R] etale × connected` (`\label{thm:bss-slope-decomp}`). -/
def slopeDecompEquiv (S : OrdinarySlopeSplitting R D p n F V) :
    D ≃ₗ[R] S.etaleSubmodule × S.connectedSubmodule where
  toFun x := (⟨S.etaleProj x, ⟨x, rfl⟩⟩,
    ⟨S.connectedProj x, LinearMap.congr_fun S.etaleProj_comp_connectedProj x⟩)
  map_add' x y := Prod.ext (Subtype.ext (map_add S.etaleProj x y))
    (Subtype.ext (map_add S.connectedProj x y))
  map_smul' r x := Prod.ext (Subtype.ext (map_smul S.etaleProj r x))
    (Subtype.ext (map_smul S.connectedProj r x))
  invFun yz := yz.1.1 + yz.2.1
  left_inv x := add_sub_cancel (S.etaleProj x) x
  right_inv yz := by
    rcases yz with ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    have hy' : S.etaleProj y = y := (S.mem_etaleSubmodule_iff y).mp hy
    have hz' : S.etaleProj z = 0 := hz
    exact Prod.ext (Subtype.ext (by simp [map_add, hy', hz']))
      (Subtype.ext (by simp [S.connectedProj_apply, hy', hz']))
/-- Inverse evaluation of `slopeDecompEquiv` (`\label{thm:bss-slope-decomp}`). -/
theorem slopeDecompEquiv_symm_apply (S : OrdinarySlopeSplitting R D p n F V)
    (yz : S.etaleSubmodule × S.connectedSubmodule) :
    S.slopeDecompEquiv.symm yz = yz.1.1 + yz.2.1 := rfl
private theorem etaleFInv_comp_etaleProj (S : OrdinarySlopeSplitting R D p n F V) :
    S.etaleFInv.comp S.etaleProj = S.etaleFInv := by
  calc
    S.etaleFInv.comp S.etaleProj = S.etaleFInv.comp (F.comp (S.etaleProj.comp S.etaleFInv)) := by
          rw [S.etaleProj_comp_etaleFInv, S.F_comp_etaleFInv]
    _ = (S.etaleFInv.comp (F.comp S.etaleProj)).comp S.etaleFInv := rfl
    _ = S.etaleFInv := by rw [S.etaleFInv_comp_F_etaleProj, S.etaleProj_comp_etaleFInv]
/-- Stability of `etaleSubmodule` under `F` (`\label{thm:bss-slope-decomp}`). -/
theorem mapsTo_F_etale (S : OrdinarySlopeSplitting R D p n F V) :
    ∀ x ∈ S.etaleSubmodule, F x ∈ S.etaleSubmodule := by
  intro x hx
  rw [S.mem_etaleSubmodule_iff] at hx ⊢
  exact (LinearMap.congr_fun S.etaleProj_comm_F x).trans (congrArg F hx)
/-- Stability of `etaleSubmodule` under `etaleFInv` (`\label{thm:bss-slope-decomp}`). -/
theorem mapsTo_etaleFInv_etale (S : OrdinarySlopeSplitting R D p n F V) :
    ∀ x ∈ S.etaleSubmodule, S.etaleFInv x ∈ S.etaleSubmodule :=
  fun x _ => (S.mem_etaleSubmodule_iff _).mpr (LinearMap.congr_fun S.etaleProj_comp_etaleFInv x)
/-- Stability of `connectedSubmodule` under `V` (`\label{thm:bss-slope-decomp}`). -/
theorem mapsTo_V_connected (S : OrdinarySlopeSplitting R D p n F V) :
    ∀ x ∈ S.connectedSubmodule, V x ∈ S.connectedSubmodule := by
  intro x hx
  rw [S.mem_connectedSubmodule_iff] at hx ⊢
  exact (LinearMap.congr_fun S.etaleProj_comm_V x).trans
    (by rw [LinearMap.comp_apply, hx, map_zero])
/-- Stability of `connectedSubmodule` under `connectedVInv` (`\label{thm:bss-slope-decomp}`). -/
theorem mapsTo_connectedVInv_connected (S : OrdinarySlopeSplitting R D p n F V) :
    ∀ x ∈ S.connectedSubmodule, S.connectedVInv x ∈ S.connectedSubmodule :=
  fun x _ => LinearMap.congr_fun S.etaleProj_comp_connectedVInv x
/-- Restricted automorphism `F` on `etaleSubmodule` (`\label{thm:bss-slope-decomp}`). -/
def etaleFEquiv (S : OrdinarySlopeSplitting R D p n F V) :
    S.etaleSubmodule ≃ₗ[R] S.etaleSubmodule where
  toFun := F.restrict S.mapsTo_F_etale
  map_add' := map_add (F.restrict S.mapsTo_F_etale)
  map_smul' := map_smul (F.restrict S.mapsTo_F_etale)
  invFun := S.etaleFInv.restrict S.mapsTo_etaleFInv_etale
  left_inv x := Subtype.ext <| by
    have hx := (S.mem_etaleSubmodule_iff x.1).mp x.2
    simpa [hx] using LinearMap.congr_fun S.etaleFInv_comp_F_etaleProj x.1
  right_inv x := Subtype.ext <| by
    have hx := (S.mem_etaleSubmodule_iff x.1).mp x.2
    simpa [hx] using LinearMap.congr_fun S.F_comp_etaleFInv x.1
/-- Iterated automorphism `F ^ k` on `etaleSubmodule` (`\label{thm:bss-slope-decomp}`). -/
def etaleFPowEquiv (S : OrdinarySlopeSplitting R D p n F V) (k : ℕ) :
    S.etaleSubmodule ≃ₗ[R] S.etaleSubmodule := S.etaleFEquiv ^ k
/-- Evaluation `(etaleFPowEquiv k x : D) = (F ^ k) x.1` (`\label{thm:bss-slope-decomp}`). -/
theorem val_etaleFPowEquiv_apply (S : OrdinarySlopeSplitting R D p n F V)
    (k : ℕ) (x : S.etaleSubmodule) : (S.etaleFPowEquiv k x : D) = (F ^ k) x.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [etaleFPowEquiv, pow_succ', pow_succ', mul_apply_eq_comp, Module.End.mul_eq_comp,
      LinearMap.comp_apply]
    exact congrArg F ih
/-- Restricted automorphism `V` on `connectedSubmodule` (`\label{thm:bss-slope-decomp}`). -/
def connectedVEquiv (S : OrdinarySlopeSplitting R D p n F V) :
    S.connectedSubmodule ≃ₗ[R] S.connectedSubmodule where
  toFun := V.restrict S.mapsTo_V_connected
  map_add' := map_add (V.restrict S.mapsTo_V_connected)
  map_smul' := map_smul (V.restrict S.mapsTo_V_connected)
  invFun := S.connectedVInv.restrict S.mapsTo_connectedVInv_connected
  left_inv x := Subtype.ext <| by
    have hx := (S.mem_connectedSubmodule_iff_connectedProj x.1).mp x.2
    simpa [← S.connectedProj_def, hx] using LinearMap.congr_fun S.connectedVInv_comp_V_connected x.1
  right_inv x := Subtype.ext <| by
    have hx := (S.mem_connectedSubmodule_iff_connectedProj x.1).mp x.2
    simpa [← S.connectedProj_def, hx] using LinearMap.congr_fun S.V_comp_connectedVInv x.1
/-- Iterated automorphism `V ^ k` on `connectedSubmodule` (`\label{thm:bss-slope-decomp}`). -/
def connectedVPowEquiv (S : OrdinarySlopeSplitting R D p n F V) (k : ℕ) :
    S.connectedSubmodule ≃ₗ[R] S.connectedSubmodule := S.connectedVEquiv ^ k
/-- `(F ^ k) ∘ connectedProj = p ^ k • (H ^ k ∘ c)` (`\label{thm:bss-slope-decomp}`). -/
theorem pow_F_comp_connectedProj (S : OrdinarySlopeSplitting R D p n F V) (k : ℕ) :
    (F ^ k).comp S.connectedProj =
      ((p : R) ^ k) • ((S.connectedVInv ^ k).comp S.connectedProj) := by
  have hFc : F * S.connectedProj = (p : R) • S.connectedVInv := by
    calc
      F * S.connectedProj = (F.comp V).comp S.connectedVInv := by
        rw [Module.End.mul_eq_comp, S.connectedProj_def, ← S.V_comp_connectedVInv,
          LinearMap.comp_assoc]
      _ = (p : R) • S.connectedVInv := by
        rw [S.isBarsottiTate.1]
        exact LinearMap.ext fun _ => by simp
  simp only [← Module.End.mul_eq_comp]
  induction k with
  | zero => simp
  | succ k ih =>
    have hcH : S.connectedProj * (S.connectedVInv ^ k * S.connectedProj) =
        S.connectedVInv ^ k * S.connectedProj := by
      cases k with
      | zero =>
        simp only [pow_zero, one_mul, Module.End.mul_eq_comp]
        exact S.connectedProj_idem
      | succ m =>
        rw [pow_succ', ← mul_assoc, ← mul_assoc,
          Module.End.mul_eq_comp S.connectedProj S.connectedVInv,
          S.connectedProj_comp_connectedVInv, mul_assoc]
    calc
      F ^ (k + 1) * S.connectedProj = F * (F ^ k * S.connectedProj) := by rw [pow_succ', mul_assoc]
      _ = ((p : R) ^ k) • (F * (S.connectedProj * (S.connectedVInv ^ k * S.connectedProj))) := by
        rw [ih, mul_smul_comm, hcH]
      _ = ((p : R) ^ k) • ((F * S.connectedProj) * (S.connectedVInv ^ k * S.connectedProj)) := by
        rw [mul_assoc F]
      _ = ((p : R) ^ (k + 1)) • (S.connectedVInv ^ (k + 1) * S.connectedProj) := by
        rw [hFc, smul_mul_assoc, smul_smul, ← pow_succ, ← mul_assoc, ← pow_succ']
private theorem pow_n_F_comp_connectedProj (S : OrdinarySlopeSplitting R D p n F V) :
    (F ^ n).comp S.connectedProj = 0 := by
  rw [S.pow_F_comp_connectedProj n, S.p_pow_eq_zero, zero_smul]
/-- Nilpotence `(F ^ n) x = 0` on `connectedSubmodule` (`\label{thm:bss-slope-decomp}`). -/
theorem pow_F_eq_zero_of_mem_connectedSubmodule (S : OrdinarySlopeSplitting R D p n F V)
    {x : D} (hx : x ∈ S.connectedSubmodule) : (F ^ n) x = 0 := by
  rw [← (S.mem_connectedSubmodule_iff_connectedProj x).mp hx]
  exact LinearMap.congr_fun S.pow_n_F_comp_connectedProj x
/-- Nilpotence `(V ^ n) y = 0` on `etaleSubmodule` (`\label{thm:bss-slope-decomp}`). -/
theorem pow_V_eq_zero_of_mem_etaleSubmodule (S : OrdinarySlopeSplitting R D p n F V)
    {y : D} (hy : y ∈ S.etaleSubmodule) : (V ^ n) y = 0 := by
  rw [← S.connectedSubmodule_symm] at hy
  exact S.symm.pow_F_eq_zero_of_mem_connectedSubmodule hy
/-- Purely étale splitting when `F` is invertible (`\label{prop:bss-splitting-constructions}`). -/
def ofEtaleEquiv (hp : (p : R) ^ n = 0) (hbt : IsBarsottiTatePair p F V)
    (eF : D ≃ₗ[R] D) (heF : eF.toLinearMap = F) : OrdinarySlopeSplitting R D p n F V where
  isBarsottiTate := hbt
  p_pow_eq_zero := hp
  etaleProj := LinearMap.id
  etaleProj_idem := LinearMap.id_comp LinearMap.id
  etaleProj_comm_F := (LinearMap.id_comp F).trans (LinearMap.comp_id F).symm
  etaleProj_comm_V := (LinearMap.id_comp V).trans (LinearMap.comp_id V).symm
  etaleFInv := eF.symm.toLinearMap
  etaleProj_comp_etaleFInv := LinearMap.id_comp eF.symm.toLinearMap
  F_comp_etaleFInv := heF ▸ eF.comp_symm
  etaleFInv_comp_F_etaleProj := by
    rw [LinearMap.comp_id, ← heF]
    exact eF.symm_comp
  connectedVInv := 0
  etaleProj_comp_connectedVInv := LinearMap.comp_zero LinearMap.id
  V_comp_connectedVInv := (LinearMap.comp_zero V).trans (sub_self LinearMap.id).symm
  connectedVInv_comp_V_connected := by rw [sub_self, LinearMap.zero_comp]
@[scoped simp] theorem etaleProj_ofEtaleEquiv (hp : (p : R) ^ n = 0)
    (hbt : IsBarsottiTatePair p F V) (eF : D ≃ₗ[R] D) (heF : eF.toLinearMap = F) :
    (ofEtaleEquiv hp hbt eF heF).etaleProj = LinearMap.id := rfl
/-- Purely connected splitting (`\label{prop:bss-splitting-constructions}`). -/
def ofConnectedEquiv (hp : (p : R) ^ n = 0) (hbt : IsBarsottiTatePair p F V)
    (eV : D ≃ₗ[R] D) (heV : eV.toLinearMap = V) : OrdinarySlopeSplitting R D p n F V :=
  (ofEtaleEquiv hp hbt.symm eV heV).symm
@[scoped simp] theorem etaleProj_ofConnectedEquiv (hp : (p : R) ^ n = 0)
    (hbt : IsBarsottiTatePair p F V) (eV : D ≃ₗ[R] D) (heV : eV.toLinearMap = V) :
    (ofConnectedEquiv hp hbt eV heV).etaleProj = 0 := sub_self LinearMap.id
/-- Direct product of two ordinary slope splittings (`\label{prop:bss-splitting-constructions}`). -/
def prod {D₂ : Type*} [AddCommGroup D₂] [Module R D₂] {F₂ V₂ : D₂ →ₗ[R] D₂}
    (S₁ : OrdinarySlopeSplitting R D p n F V) (S₂ : OrdinarySlopeSplitting R D₂ p n F₂ V₂) :
    OrdinarySlopeSplitting R (D × D₂) p n (F.prodMap F₂) (V.prodMap V₂) where
  isBarsottiTate := S₁.isBarsottiTate.prod S₂.isBarsottiTate
  p_pow_eq_zero := S₁.p_pow_eq_zero
  etaleProj := S₁.etaleProj.prodMap S₂.etaleProj
  etaleProj_idem := LinearMap.ext fun x => Prod.ext
    (LinearMap.congr_fun S₁.etaleProj_idem x.1) (LinearMap.congr_fun S₂.etaleProj_idem x.2)
  etaleProj_comm_F := LinearMap.ext fun x => Prod.ext
    (LinearMap.congr_fun S₁.etaleProj_comm_F x.1) (LinearMap.congr_fun S₂.etaleProj_comm_F x.2)
  etaleProj_comm_V := LinearMap.ext fun x => Prod.ext
    (LinearMap.congr_fun S₁.etaleProj_comm_V x.1) (LinearMap.congr_fun S₂.etaleProj_comm_V x.2)
  etaleFInv := S₁.etaleFInv.prodMap S₂.etaleFInv
  etaleProj_comp_etaleFInv := LinearMap.ext fun x => Prod.ext
    (LinearMap.congr_fun S₁.etaleProj_comp_etaleFInv x.1)
    (LinearMap.congr_fun S₂.etaleProj_comp_etaleFInv x.2)
  F_comp_etaleFInv := LinearMap.ext fun x => Prod.ext
    (LinearMap.congr_fun S₁.F_comp_etaleFInv x.1) (LinearMap.congr_fun S₂.F_comp_etaleFInv x.2)
  etaleFInv_comp_F_etaleProj := LinearMap.ext fun x => Prod.ext
    (LinearMap.congr_fun S₁.etaleFInv_comp_F_etaleProj x.1)
    (LinearMap.congr_fun S₂.etaleFInv_comp_F_etaleProj x.2)
  connectedVInv := S₁.connectedVInv.prodMap S₂.connectedVInv
  etaleProj_comp_connectedVInv := LinearMap.ext fun x => Prod.ext
    (LinearMap.congr_fun S₁.etaleProj_comp_connectedVInv x.1)
    (LinearMap.congr_fun S₂.etaleProj_comp_connectedVInv x.2)
  V_comp_connectedVInv := LinearMap.ext fun x => Prod.ext
    (LinearMap.congr_fun S₁.V_comp_connectedVInv x.1)
    (LinearMap.congr_fun S₂.V_comp_connectedVInv x.2)
  connectedVInv_comp_V_connected := LinearMap.ext fun x => Prod.ext
    (LinearMap.congr_fun S₁.connectedVInv_comp_V_connected x.1)
    (LinearMap.congr_fun S₂.connectedVInv_comp_V_connected x.2)
@[scoped simp] theorem etaleProj_prod {D₂ : Type*} [AddCommGroup D₂] [Module R D₂]
    {F₂ V₂ : D₂ →ₗ[R] D₂} (S₁ : OrdinarySlopeSplitting R D p n F V)
    (S₂ : OrdinarySlopeSplitting R D₂ p n F₂ V₂) :
    (S₁.prod S₂).etaleProj = S₁.etaleProj.prodMap S₂.etaleProj := rfl
/-- Conjugation compatibility `(e.conj f).comp (e.conj g) = e.conj (f.comp g)`. -/
theorem conj_comp_conj {D₂ : Type*} [AddCommGroup D₂] [Module R D₂]
    (e : D ≃ₗ[R] D₂) (f g : D →ₗ[R] D) : (e.conj f).comp (e.conj g) = e.conj (f.comp g) :=
  LinearMap.ext fun x => by simp [LinearEquiv.conj_apply]
/-- Transport along a linear equivalence (`\label{prop:bss-splitting-constructions}`). -/
def ofLinearEquiv {D₂ : Type*} [AddCommGroup D₂] [Module R D₂]
    (S : OrdinarySlopeSplitting R D p n F V) (e : D ≃ₗ[R] D₂) :
    OrdinarySlopeSplitting R D₂ p n (e.conj F) (e.conj V) where
  isBarsottiTate := S.isBarsottiTate.conj e
  p_pow_eq_zero := S.p_pow_eq_zero
  etaleProj := e.conj S.etaleProj
  etaleProj_idem := (conj_comp_conj e _ _).trans (congrArg e.conj S.etaleProj_idem)
  etaleProj_comm_F := (conj_comp_conj e _ _).trans
    ((congrArg e.conj S.etaleProj_comm_F).trans (conj_comp_conj e _ _).symm)
  etaleProj_comm_V := (conj_comp_conj e _ _).trans
    ((congrArg e.conj S.etaleProj_comm_V).trans (conj_comp_conj e _ _).symm)
  etaleFInv := e.conj S.etaleFInv
  etaleProj_comp_etaleFInv := (conj_comp_conj e _ _).trans
    (congrArg e.conj S.etaleProj_comp_etaleFInv)
  F_comp_etaleFInv := (conj_comp_conj e _ _).trans (congrArg e.conj S.F_comp_etaleFInv)
  etaleFInv_comp_F_etaleProj := by rw [conj_comp_conj, conj_comp_conj, S.etaleFInv_comp_F_etaleProj]
  connectedVInv := e.conj S.connectedVInv
  etaleProj_comp_connectedVInv := by rw [conj_comp_conj, S.etaleProj_comp_connectedVInv, map_zero]
  V_comp_connectedVInv := by
    have h1 : e.conj LinearMap.id = LinearMap.id := LinearMap.ext fun _ => by simp
    rw [conj_comp_conj, S.V_comp_connectedVInv, map_sub, h1]
  connectedVInv_comp_V_connected := by
    have h1 : e.conj LinearMap.id = LinearMap.id := LinearMap.ext fun _ => by simp
    rw [← h1, ← map_sub, conj_comp_conj, conj_comp_conj, S.connectedVInv_comp_V_connected]
@[scoped simp] theorem etaleProj_ofLinearEquiv {D₂ : Type*} [AddCommGroup D₂] [Module R D₂]
    (S : OrdinarySlopeSplitting R D p n F V) (e : D ≃ₗ[R] D₂) :
    (S.ofLinearEquiv e).etaleProj = e.conj S.etaleProj := rfl

/-! ### 3. Uniqueness, Projector Recovery & Automatic Functoriality -/

private theorem etaleProj_comm_pow_F (S : OrdinarySlopeSplitting R D p n F V) (k : ℕ) :
    S.etaleProj.comp (F ^ k) = (F ^ k).comp S.etaleProj := Commute.pow_right S.etaleProj_comm_F k
private theorem pow_n_F_comp_etaleProj (S : OrdinarySlopeSplitting R D p n F V) :
    (F ^ n).comp S.etaleProj = F ^ n := by
  calc
    (F ^ n).comp S.etaleProj = (F ^ n).comp (S.etaleProj + S.connectedProj) := by
      rw [LinearMap.comp_add, S.pow_n_F_comp_connectedProj, add_zero]
    _ = F ^ n := by rw [S.etaleProj_add_connectedProj, LinearMap.comp_id]
private theorem etaleProj_comp_pow_n_F (S : OrdinarySlopeSplitting R D p n F V) :
    S.etaleProj.comp (F ^ n) = F ^ n := (S.etaleProj_comm_pow_F n).trans S.pow_n_F_comp_etaleProj
private theorem pow_F_mul_pow_etaleFInv (S : OrdinarySlopeSplitting R D p n F V) (k : ℕ) :
    (F ^ k) * (S.etaleFInv ^ k * S.etaleProj) = S.etaleProj := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heGk : S.etaleProj * (S.etaleFInv ^ k * S.etaleProj) =
        S.etaleFInv ^ k * S.etaleProj := by
      cases k with
      | zero =>
        simp only [pow_zero, one_mul, Module.End.mul_eq_comp]
        exact S.etaleProj_idem
      | succ m =>
        rw [pow_succ', ← mul_assoc, ← mul_assoc, Module.End.mul_eq_comp S.etaleProj S.etaleFInv,
          S.etaleProj_comp_etaleFInv, mul_assoc]
    have hFG : F * S.etaleFInv = S.etaleProj := S.F_comp_etaleFInv
    calc F ^ (k + 1) * (S.etaleFInv ^ (k + 1) * S.etaleProj)
        = (F ^ k * F) * ((S.etaleFInv * S.etaleFInv ^ k) * S.etaleProj) := by
            rw [pow_succ, pow_succ']
      _ = F ^ k * ((F * S.etaleFInv) * (S.etaleFInv ^ k * S.etaleProj)) := by simp only [mul_assoc]
      _ = S.etaleProj := by rw [hFG, heGk, ih]
private theorem pow_etaleFInv_mul_pow_F (S : OrdinarySlopeSplitting R D p n F V) (k : ℕ) :
    (S.etaleFInv ^ k * S.etaleProj) * (F ^ k * S.etaleProj) = S.etaleProj := by
  induction k with
  | zero => simpa [Module.End.mul_eq_comp] using S.etaleProj_idem
  | succ k ih =>
    have hGe : S.etaleFInv * S.etaleProj = S.etaleFInv := S.etaleFInv_comp_etaleProj
    have hee : S.etaleProj * S.etaleProj = S.etaleProj := S.etaleProj_idem
    have heFk : S.etaleProj * F ^ k = F ^ k * S.etaleProj := S.etaleProj_comm_pow_F k
    have hGFe : S.etaleFInv * (F * S.etaleProj) = S.etaleProj := S.etaleFInv_comp_F_etaleProj
    have hFe : F * (F ^ k * S.etaleProj) = (F * S.etaleProj) * (F ^ k * S.etaleProj) := by
      calc
        F * (F ^ k * S.etaleProj) = F * ((S.etaleProj * F ^ k) * S.etaleProj) := by
          rw [heFk, mul_assoc (F ^ k), hee]
        _ = (F * S.etaleProj) * (F ^ k * S.etaleProj) := by simp only [mul_assoc]
    calc (S.etaleFInv ^ (k + 1) * S.etaleProj) * (F ^ (k + 1) * S.etaleProj)
        = (S.etaleFInv ^ k * S.etaleFInv) * ((F * S.etaleProj) * (F ^ k * S.etaleProj)) := by
            rw [pow_succ, pow_succ', mul_assoc (S.etaleFInv ^ k), mul_assoc F, hGe, hFe]
      _ = (S.etaleFInv ^ k * (S.etaleFInv * (F * S.etaleProj))) * (F ^ k * S.etaleProj) := by
            simp only [mul_assoc]
      _ = S.etaleProj := by rw [hGFe, ih]
private theorem pow_n_F_mul_pow_n_etaleFInv (S : OrdinarySlopeSplitting R D p n F V) :
    (F ^ n) * (S.etaleFInv ^ n * S.etaleProj) = S.etaleProj := S.pow_F_mul_pow_etaleFInv n
private theorem pow_n_etaleFInv_mul_pow_n_F (S : OrdinarySlopeSplitting R D p n F V) :
    (S.etaleFInv ^ n * S.etaleProj) * (F ^ n) = S.etaleProj := by
  have h1 := S.pow_etaleFInv_mul_pow_F n
  rwa [Module.End.mul_eq_comp (F ^ n) S.etaleProj, S.pow_n_F_comp_etaleProj] at h1
/-- Identity `etaleSubmodule = range (F ^ n)` (`\label{thm:bss-intrinsic-uniqueness}`). -/
theorem etaleSubmodule_eq_range_pow_F (S : OrdinarySlopeSplitting R D p n F V) :
    S.etaleSubmodule = LinearMap.range (F ^ n) := by
  ext y
  refine ⟨fun hy => ?_, fun ⟨x, hx⟩ => ?_⟩
  · have hey := (S.mem_etaleSubmodule_iff y).mp hy
    refine ⟨(S.etaleFInv ^ n * S.etaleProj) y, ?_⟩
    simpa [Module.End.mul_eq_comp, hey] using LinearMap.congr_fun S.pow_n_F_mul_pow_n_etaleFInv y
  · subst hx
    exact (S.mem_etaleSubmodule_iff _).mpr (LinearMap.congr_fun S.etaleProj_comp_pow_n_F x)
/-- Identity `connectedSubmodule = ker (F ^ n)` (`\label{thm:bss-intrinsic-uniqueness}`). -/
theorem connectedSubmodule_eq_ker_pow_F (S : OrdinarySlopeSplitting R D p n F V) :
    S.connectedSubmodule = LinearMap.ker (F ^ n) := by
  ext x
  refine ⟨S.pow_F_eq_zero_of_mem_connectedSubmodule, fun hx => ?_⟩
  rw [LinearMap.mem_ker] at hx
  have h1 := LinearMap.congr_fun S.pow_n_etaleFInv_mul_pow_n_F x
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, hx, map_zero] at h1
  exact h1.symm
/-- Identity `connectedSubmodule = range (V ^ n)` (`\label{thm:bss-intrinsic-uniqueness}`). -/
theorem connectedSubmodule_eq_range_pow_V (S : OrdinarySlopeSplitting R D p n F V) :
    S.connectedSubmodule = LinearMap.range (V ^ n) := by
  rw [← S.etaleSubmodule_symm]
  exact S.symm.etaleSubmodule_eq_range_pow_F
/-- Identity `etaleSubmodule = ker (V ^ n)` (`\label{thm:bss-intrinsic-uniqueness}`). -/
theorem etaleSubmodule_eq_ker_pow_V (S : OrdinarySlopeSplitting R D p n F V) :
    S.etaleSubmodule = LinearMap.ker (V ^ n) := by
  rw [← S.connectedSubmodule_symm]
  exact S.symm.connectedSubmodule_eq_ker_pow_F
/-- Uniqueness of `etaleProj` (`\label{thm:bss-intrinsic-uniqueness}`). -/
theorem etaleProj_unique (S₁ S₂ : OrdinarySlopeSplitting R D p n F V) :
    S₁.etaleProj = S₂.etaleProj := by
  have he1F : S₁.etaleProj * F ^ n = F ^ n := S₁.etaleProj_comp_pow_n_F
  have hFe2 : F ^ n * S₂.etaleProj = F ^ n := S₂.pow_n_F_comp_etaleProj
  have h12 : S₁.etaleProj * S₂.etaleProj = S₂.etaleProj := by
    calc S₁.etaleProj * S₂.etaleProj
        = (S₁.etaleProj * F ^ n) * (S₂.etaleFInv ^ n * S₂.etaleProj) := by
            rw [mul_assoc S₁.etaleProj, S₂.pow_n_F_mul_pow_n_etaleFInv]
      _ = S₂.etaleProj := by rw [he1F, S₂.pow_n_F_mul_pow_n_etaleFInv]
  have h21 : S₁.etaleProj * S₂.etaleProj = S₁.etaleProj := by
    calc S₁.etaleProj * S₂.etaleProj
        = (S₁.etaleFInv ^ n * S₁.etaleProj) * (F ^ n * S₂.etaleProj) := by
            rw [← mul_assoc, S₁.pow_n_etaleFInv_mul_pow_n_F]
      _ = S₁.etaleProj := by rw [hFe2, S₁.pow_n_etaleFInv_mul_pow_n_F]
  exact h21.symm.trans h12
private theorem etaleFInv_unique (S₁ S₂ : OrdinarySlopeSplitting R D p n F V) :
    S₁.etaleFInv = S₂.etaleFInv := by
  have he := S₁.etaleProj_unique S₂
  calc
    S₁.etaleFInv = S₁.etaleFInv.comp (F.comp (S₂.etaleProj.comp S₂.etaleFInv)) := by
      rw [S₂.etaleProj_comp_etaleFInv, S₂.F_comp_etaleFInv, ← he, S₁.etaleFInv_comp_etaleProj]
    _ = (S₁.etaleFInv.comp (F.comp S₁.etaleProj)).comp S₂.etaleFInv := by
      rw [he]
      rfl
    _ = S₂.etaleFInv := by rw [S₁.etaleFInv_comp_F_etaleProj, he, S₂.etaleProj_comp_etaleFInv]
/-- Equality of any two splittings on `(D, F, V)` (`\label{thm:bss-intrinsic-uniqueness}`). -/
theorem ext (S₁ S₂ : OrdinarySlopeSplitting R D p n F V) : S₁ = S₂ := by
  have he := S₁.etaleProj_unique S₂
  have hG := S₁.etaleFInv_unique S₂
  have hH : S₁.connectedVInv = S₂.connectedVInv := S₁.symm.etaleFInv_unique S₂.symm
  cases S₁
  cases S₂
  cases he
  cases hG
  cases hH
  rfl
/-- Subsingleton uniqueness of `OrdinarySlopeSplitting` (`\label{thm:bss-intrinsic-uniqueness}`). -/
theorem subsingleton : Subsingleton (OrdinarySlopeSplitting R D p n F V) := ⟨ext⟩

end OrdinarySlopeSplitting

section Intertwining

variable {R : Type*} [CommRing R]
variable {D₁ D₂ : Type*} [AddCommGroup D₁] [Module R D₁] [AddCommGroup D₂] [Module R D₂]
variable {p n : ℕ} {F₁ V₁ : D₁ →ₗ[R] D₁} {F₂ V₂ : D₂ →ₗ[R] D₂}

private theorem intertwine_pow_apply (φ : D₁ →ₗ[R] D₂) (hφ : φ.comp F₁ = F₂.comp φ)
    (k : ℕ) (x : D₁) : φ ((F₁ ^ k) x) = (F₂ ^ k) (φ x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      LinearMap.comp_apply, LinearMap.comp_apply, ← ih]
    exact LinearMap.congr_fun hφ ((F₁ ^ k) x)
/-- $F$-equivariant maps commute with `etaleProj` (`\label{thm:bss-automatic-intertwining}`). -/
theorem intertwine_etaleProj (S₁ : OrdinarySlopeSplitting R D₁ p n F₁ V₁)
    (S₂ : OrdinarySlopeSplitting R D₂ p n F₂ V₂) (φ : D₁ →ₗ[R] D₂) (hφ : φ.comp F₁ = F₂.comp φ) :
    φ.comp S₁.etaleProj = S₂.etaleProj.comp φ := by
  ext x
  simp only [LinearMap.comp_apply]
  set y : D₁ := (S₁.etaleFInv ^ n * S₁.etaleProj) x
  have hy : (F₁ ^ n) y = S₁.etaleProj x :=
    LinearMap.congr_fun S₁.pow_n_F_mul_pow_n_etaleFInv x
  have hL : S₂.etaleProj (φ (S₁.etaleProj x)) = φ (S₁.etaleProj x) := by
    rw [← hy, intertwine_pow_apply φ hφ n y]
    exact LinearMap.congr_fun S₂.etaleProj_comp_pow_n_F (φ y)
  have hFe1 : (F₁ ^ n) (S₁.etaleProj x) = (F₁ ^ n) x :=
    LinearMap.congr_fun S₁.pow_n_F_comp_etaleProj x
  have hR : S₂.etaleProj (φ (S₁.etaleProj x)) = S₂.etaleProj (φ x) := by
    calc S₂.etaleProj (φ (S₁.etaleProj x))
        = (S₂.etaleFInv ^ n * S₂.etaleProj) ((F₂ ^ n) (φ (S₁.etaleProj x))) :=
            (LinearMap.congr_fun S₂.pow_n_etaleFInv_mul_pow_n_F (φ (S₁.etaleProj x))).symm
      _ = (S₂.etaleFInv ^ n * S₂.etaleProj) ((F₂ ^ n) (φ x)) := by
            rw [← intertwine_pow_apply φ hφ n (S₁.etaleProj x), hFe1, intertwine_pow_apply φ hφ n x]
      _ = S₂.etaleProj (φ x) :=
            LinearMap.congr_fun S₂.pow_n_etaleFInv_mul_pow_n_F (φ x)
  exact hL.symm.trans hR
/-- Automatic intertwining of `connectedProj` (`\label{thm:bss-automatic-intertwining}`). -/
theorem intertwine_connectedProj (S₁ : OrdinarySlopeSplitting R D₁ p n F₁ V₁)
    (S₂ : OrdinarySlopeSplitting R D₂ p n F₂ V₂) (φ : D₁ →ₗ[R] D₂) (hφ : φ.comp F₁ = F₂.comp φ) :
    φ.comp S₁.connectedProj = S₂.connectedProj.comp φ := by
  rw [S₁.connectedProj_def, S₂.connectedProj_def, LinearMap.comp_sub, LinearMap.sub_comp,
    LinearMap.comp_id, LinearMap.id_comp, intertwine_etaleProj S₁ S₂ φ hφ]
/-- $F$-equivariant maps preserve `etaleSubmodule` (`\label{thm:bss-automatic-intertwining}`). -/
theorem mapsTo_etaleSubmodule_of_intertwine (S₁ : OrdinarySlopeSplitting R D₁ p n F₁ V₁)
    (S₂ : OrdinarySlopeSplitting R D₂ p n F₂ V₂) (φ : D₁ →ₗ[R] D₂) (hφ : φ.comp F₁ = F₂.comp φ) :
    ∀ x ∈ S₁.etaleSubmodule, φ x ∈ S₂.etaleSubmodule := by
  intro x hx
  rw [S₂.mem_etaleSubmodule_iff]
  exact (LinearMap.congr_fun (intertwine_etaleProj S₁ S₂ φ hφ) x).symm.trans
    (congrArg φ ((S₁.mem_etaleSubmodule_iff x).mp hx))
/-- $F$-equivariant maps preserve `ker etaleProj` (`\label{thm:bss-automatic-intertwining}`). -/
theorem mapsTo_connectedSubmodule_of_intertwine (S₁ : OrdinarySlopeSplitting R D₁ p n F₁ V₁)
    (S₂ : OrdinarySlopeSplitting R D₂ p n F₂ V₂) (φ : D₁ →ₗ[R] D₂) (hφ : φ.comp F₁ = F₂.comp φ) :
    ∀ x ∈ S₁.connectedSubmodule, φ x ∈ S₂.connectedSubmodule := by
  intro x hx
  have hx0 : S₁.etaleProj x = 0 := hx
  rw [S₂.mem_connectedSubmodule_iff]
  exact (LinearMap.congr_fun (intertwine_etaleProj S₁ S₂ φ hφ) x).symm.trans
    (by rw [LinearMap.comp_apply, hx0, map_zero])
/-- $F$-equivariant maps commute with `etaleFInv` (`\label{thm:bss-automatic-intertwining}`). -/
theorem intertwine_etaleFInv (S₁ : OrdinarySlopeSplitting R D₁ p n F₁ V₁)
    (S₂ : OrdinarySlopeSplitting R D₂ p n F₂ V₂) (φ : D₁ →ₗ[R] D₂) (hφ : φ.comp F₁ = F₂.comp φ) :
    φ.comp S₁.etaleFInv = S₂.etaleFInv.comp φ := by
  ext x
  simp only [LinearMap.comp_apply]
  have he : ∀ z : D₁, φ (S₁.etaleProj z) = S₂.etaleProj (φ z) :=
    LinearMap.congr_fun (intertwine_etaleProj S₁ S₂ φ hφ)
  have hF : ∀ z : D₁, φ (F₁ z) = F₂ (φ z) := LinearMap.congr_fun hφ
  have heG1 : S₁.etaleProj (S₁.etaleFInv x) = S₁.etaleFInv x :=
    LinearMap.congr_fun S₁.etaleProj_comp_etaleFInv x
  have hFG1 : F₁ (S₁.etaleFInv x) = S₁.etaleProj x :=
    LinearMap.congr_fun S₁.F_comp_etaleFInv x
  calc
    φ (S₁.etaleFInv x) = S₂.etaleProj (φ (S₁.etaleFInv x)) := by rw [← he, heG1]
    _ = S₂.etaleFInv (F₂ (S₂.etaleProj (φ (S₁.etaleFInv x)))) :=
      (LinearMap.congr_fun S₂.etaleFInv_comp_F_etaleProj _).symm
    _ = S₂.etaleFInv (S₂.etaleProj (F₂ (φ (S₁.etaleFInv x)))) := by
      have hcomm : S₂.etaleProj (F₂ (φ (S₁.etaleFInv x))) =
          F₂ (S₂.etaleProj (φ (S₁.etaleFInv x))) :=
        LinearMap.congr_fun S₂.etaleProj_comm_F _
      rw [hcomm]
    _ = S₂.etaleFInv (S₂.etaleProj (φ x)) := by rw [← hF, hFG1, he, S₂.etaleProj_apply_etaleProj]
    _ = S₂.etaleFInv (φ x) := LinearMap.congr_fun S₂.etaleFInv_comp_etaleProj (φ x)
/-- `(F, V)`-equivariant maps commute with `H` (`\label{thm:bss-automatic-intertwining}`). -/
theorem intertwine_connectedVInv (S₁ : OrdinarySlopeSplitting R D₁ p n F₁ V₁)
    (S₂ : OrdinarySlopeSplitting R D₂ p n F₂ V₂)
    (φ : D₁ →ₗ[R] D₂) (_hF : φ.comp F₁ = F₂.comp φ) (hV : φ.comp V₁ = V₂.comp φ) :
    φ.comp S₁.connectedVInv = S₂.connectedVInv.comp φ := intertwine_etaleFInv S₁.symm S₂.symm φ hV

end Intertwining

end OrdinarySlopeSplittingSection

/-! ### 4. Henselian Mod-`p^n` Idempotent Lifting and Frobenius Projector Recovery -/

section HenselIdempotent

variable {A : Type*} [Ring A]

/-- Cubic Newton–Hensel polynomial `3 * u ^ 2 - 2 * u ^ 3` (`\label{def:bss-hensel-step}`). -/
def henselIdempotentStep (u : A) : A := 3 * u ^ 2 - 2 * u ^ 3
/-- Definitional formula for `henselIdempotentStep` (`\label{def:bss-hensel-step}`). -/
theorem henselIdempotentStep_def (u : A) : henselIdempotentStep u = 3 * u ^ 2 - 2 * u ^ 3 := rfl
/-- Hensel defect cofactor `4 * u ^ 2 - 4 * u - 3` (`\label{def:bss-hensel-step}`). -/
def henselDefectFactor (u : A) : A := 4 * u ^ 2 - 4 * u - 3
/-- Definitional formula for `henselDefectFactor` (`\label{def:bss-hensel-step}`). -/
theorem henselDefectFactor_def (u : A) : henselDefectFactor u = 4 * u ^ 2 - 4 * u - 3 := rfl
/-- `k`-fold iterate of `henselIdempotentStep` (`\label{def:bss-hensel-step}`). -/
def henselIdempotentIter : ℕ → A → A
  | 0, u => u
  | k + 1, u => henselIdempotentStep (henselIdempotentIter k u)
@[scoped simp] theorem henselIdempotentIter_zero (u : A) : henselIdempotentIter 0 u = u := rfl
@[scoped simp] theorem henselIdempotentIter_succ (k : ℕ) (u : A) :
    henselIdempotentIter (k + 1) u = henselIdempotentStep (henselIdempotentIter k u) := rfl
@[scoped simp] theorem henselIdempotentStep_zero : henselIdempotentStep (0 : A) = 0 := by
  rw [henselIdempotentStep_def]
  noncomm_ring
@[scoped simp] theorem henselIdempotentStep_one : henselIdempotentStep (1 : A) = 1 := by
  rw [henselIdempotentStep_def]
  noncomm_ring
/-- Quadratic defect identity for `henselIdempotentStep` (`\label{thm:bss-hensel-doubling}`). -/
theorem henselIdempotentStep_sq_sub_self (u : A) :
    (henselIdempotentStep u) ^ 2 - henselIdempotentStep u =
      (u ^ 2 - u) ^ 2 * (4 * u ^ 2 - 4 * u - 3) := by
  rw [henselIdempotentStep_def]
  noncomm_ring
/-- Stepwise difference `(u ^ 2 - u) * (1 - 2 * u)` (`\label{thm:bss-hensel-doubling}`). -/
theorem henselIdempotentStep_sub_self (u : A) :
    henselIdempotentStep u - u = (u ^ 2 - u) * (1 - 2 * u) := by
  rw [henselIdempotentStep_def]
  noncomm_ring
/-- Complement symmetry `Φ(1 - u) = 1 - Φ(u)` (`\label{thm:bss-hensel-doubling}`). -/
theorem henselIdempotentStep_one_sub (u : A) :
    henselIdempotentStep (1 - u) = 1 - henselIdempotentStep u := by
  rw [henselIdempotentStep_def, henselIdempotentStep_def]
  noncomm_ring
private theorem henselIdempotentStep_of_sq_eq_self {u : A} (hu : u ^ 2 = u) :
    henselIdempotentStep u = u := by
  apply sub_eq_zero.mp
  rw [henselIdempotentStep_sub_self, hu, sub_self, zero_mul]
/-- Centralizer invariance for `henselIdempotentStep` (`\label{thm:bss-hensel-doubling}`). -/
theorem commute_henselIdempotentStep {v u : A} (h : Commute v u) :
    Commute v (henselIdempotentStep u) := by
  have h2 : v * u ^ 2 = u ^ 2 * v := h.pow_right 2
  have h3 : v * u ^ 3 = u ^ 3 * v := h.pow_right 3
  change v * (3 * u ^ 2 - 2 * u ^ 3) = (3 * u ^ 2 - 2 * u ^ 3) * v
  calc
    v * (3 * u ^ 2 - 2 * u ^ 3) = 3 * (v * u ^ 2) - 2 * (v * u ^ 3) := by noncomm_ring
    _ = 3 * (u ^ 2 * v) - 2 * (u ^ 3 * v) := by rw [h2, h3]
    _ = (3 * u ^ 2 - 2 * u ^ 3) * v := by noncomm_ring
private theorem commute_henselDefectFactor {v u : A} (h : Commute v u) :
    Commute v (henselDefectFactor u) := by
  have h1 : v * u = u * v := h
  have h2 : v * u ^ 2 = u ^ 2 * v := h.pow_right 2
  change v * (4 * u ^ 2 - 4 * u - 3) = (4 * u ^ 2 - 4 * u - 3) * v
  calc
    v * (4 * u ^ 2 - 4 * u - 3) = 4 * (v * u ^ 2) - 4 * (v * u) - 3 * v := by noncomm_ring
    _ = 4 * (u ^ 2 * v) - 4 * (u * v) - 3 * v := by rw [h2, h1]
    _ = (4 * u ^ 2 - 4 * u - 3) * v := by noncomm_ring
/-- Centralizer invariance for `henselIdempotentIter` (`\label{thm:bss-hensel-doubling}`). -/
theorem commute_henselIdempotentIter {v u : A} (h : Commute v u) (k : ℕ) :
    Commute v (henselIdempotentIter k u) := by
  induction k with
  | zero => exact h
  | succ k ih => exact commute_henselIdempotentStep ih
private theorem exists_henselIter_defect_aux (k : ℕ) (u : A) :
    ∃ c : A, (∀ v : A, Commute v u → Commute v c) ∧
      (henselIdempotentIter k u) ^ 2 - henselIdempotentIter k u =
        (u ^ 2 - u) ^ (2 ^ k) * c := by
  induction k with
  | zero => exact ⟨1, fun v _ => Commute.one_right v, by simp⟩
  | succ k ih =>
    rcases ih with ⟨c, hc, heq⟩
    refine ⟨c ^ 2 * henselDefectFactor (henselIdempotentIter k u), ?_, ?_⟩
    · exact fun v hv => ((hc v hv).pow_right 2).mul_right
        (commute_henselDefectFactor (commute_henselIdempotentIter hv k))
    · have hδu : Commute (u ^ 2 - u) u := by
        change (u ^ 2 - u) * u = u * (u ^ 2 - u)
        noncomm_ring
      have hδc : Commute ((u ^ 2 - u) ^ (2 ^ k)) c := (hc (u ^ 2 - u) hδu).pow_left (2 ^ k)
      have hsq : ((u ^ 2 - u) ^ (2 ^ k) * c) ^ 2 = (u ^ 2 - u) ^ (2 ^ (k + 1)) * c ^ 2 := by
        rw [hδc.mul_pow 2, ← pow_mul, ← pow_succ]
      rw [henselIdempotentIter_succ, henselIdempotentStep_sq_sub_self, ← henselDefectFactor_def,
        heq, hsq, mul_assoc]
/-- Defect factorization through `(u ^ 2 - u) ^ (2 ^ k)` (`\label{thm:bss-hensel-doubling}`). -/
theorem exists_henselIdempotentIter_sq_sub_self_eq (k : ℕ) (u : A) :
    ∃ c : A, Commute (u ^ 2 - u) c ∧ (henselIdempotentIter k u) ^ 2 - henselIdempotentIter k u =
        (u ^ 2 - u) ^ (2 ^ k) * c := by
  rcases exists_henselIter_defect_aux k u with ⟨c, hc, heq⟩
  have hδu : Commute (u ^ 2 - u) u := by
    change (u ^ 2 - u) * u = u * (u ^ 2 - u)
    noncomm_ring
  exact ⟨c, hc (u ^ 2 - u) hδu, heq⟩
/-- Quadratic ideal precision doubling in a commutative ring (`\label{thm:bss-hensel-doubling}`). -/
theorem henselIdempotentStep_mem_ideal_sq {B : Type*} [CommRing B] (I : Ideal B)
    {u : B} (hu : u ^ 2 - u ∈ I) :
    (henselIdempotentStep u) ^ 2 - henselIdempotentStep u ∈ I ^ 2 := by
  rw [henselIdempotentStep_sq_sub_self]
  exact Ideal.mul_mem_right _ (I ^ 2) (Ideal.pow_mem_pow hu 2)
/-- Iterated ideal precision `I ^ (2 ^ k)` after `k` steps (`\label{thm:bss-hensel-doubling}`). -/
theorem henselIdempotentIter_mem_ideal_pow {B : Type*} [CommRing B] (I : Ideal B)
    {u : B} (hu : u ^ 2 - u ∈ I) (k : ℕ) :
    (henselIdempotentIter k u) ^ 2 - henselIdempotentIter k u ∈ I ^ (2 ^ k) := by
  rcases exists_henselIdempotentIter_sq_sub_self_eq k u with ⟨c, _, heq⟩
  rw [heq]
  exact Ideal.mul_mem_right c (I ^ (2 ^ k)) (Ideal.pow_mem_pow hu (2 ^ k))
/-- Idempotency when `(u ^ 2 - u) ^ (2 ^ k) = 0` (`\label{thm:bss-hensel-doubling}`). -/
theorem henselIdempotentIter_isIdempotent_of_pow_eq_zero {u : A} {k : ℕ}
    (hnil : (u ^ 2 - u) ^ (2 ^ k) = 0) :
    (henselIdempotentIter k u) ^ 2 = henselIdempotentIter k u := by
  rcases exists_henselIdempotentIter_sq_sub_self_eq k u with ⟨c, _, heq⟩
  apply sub_eq_zero.mp
  rw [heq, hnil, zero_mul]
/-- Stabilization when `(u ^ 2 - u) ^ (2 ^ k) = 0` (`\label{thm:bss-hensel-doubling}`). -/
theorem henselIdempotentIter_eq_of_pow_eq_zero {u : A} {k m : ℕ}
    (hnil : (u ^ 2 - u) ^ (2 ^ k) = 0) (hkm : k ≤ m) :
    henselIdempotentIter m u = henselIdempotentIter k u := by
  have hidem : (henselIdempotentIter k u) ^ 2 = henselIdempotentIter k u :=
    henselIdempotentIter_isIdempotent_of_pow_eq_zero hnil
  have hadd : ∀ d : ℕ, henselIdempotentIter (k + d) u = henselIdempotentIter k u := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Nat.add_succ, henselIdempotentIter_succ, ih, henselIdempotentStep_of_sq_eq_self hidem]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  exact hadd d
/-- Quadratic convergence to an idempotent `e` (`\label{cor:bss-frobenius-projector-recovery}`). -/
theorem henselIdempotentStep_sub_idem {e u : A}
    (he : e ^ 2 = e) (heu : e * u = u) (hue : u * e = u) :
    henselIdempotentStep u - e = -((u - e) ^ 2 * (2 * u + e)) := by
  have hsq : (u - e) ^ 2 = u ^ 2 - 2 * u + e := by
    calc (u - e) ^ 2 = u ^ 2 - u * e - e * u + e ^ 2 := by noncomm_ring
      _ = u ^ 2 - u - u + e := by rw [hue, heu, he]
      _ = u ^ 2 - 2 * u + e := by noncomm_ring
  have hu2e : u ^ 2 * e = u ^ 2 := by rw [pow_two, mul_assoc, hue]
  calc
    henselIdempotentStep u - e = -(2 * u ^ 3 + u ^ 2 - 4 * u ^ 2 - 2 * u + 2 * u + e) := by
          rw [henselIdempotentStep_def]
          noncomm_ring
    _ = -(2 * u ^ 3 + u ^ 2 * e - 4 * u ^ 2 - 2 * (u * e) + 2 * (e * u) + e ^ 2) := by
          rw [hu2e, hue, heu, he]
    _ = -((u ^ 2 - 2 * u + e) * (2 * u + e)) := by noncomm_ring
    _ = -((u - e) ^ 2 * (2 * u + e)) := by rw [hsq]
private theorem henselIdempotentIter_step_comm (k : ℕ) (u : A) :
    henselIdempotentIter (k + 1) u = henselIdempotentIter k (henselIdempotentStep u) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [henselIdempotentIter_succ, ih, ← henselIdempotentIter_succ]
/-- Recovery of `e` if `(u - e) ^ (2 ^ k) = 0` (`\label{cor:bss-frobenius-projector-recovery}`). -/
theorem henselIdempotentIter_eq_idem_of_sub_pow_eq_zero {e u : A} {k : ℕ}
    (he : e ^ 2 = e) (heu : e * u = u) (hue : u * e = u) (hnil : (u - e) ^ (2 ^ k) = 0) :
    henselIdempotentIter k u = e := by
  induction k generalizing u with
  | zero =>
    rw [pow_zero, pow_one] at hnil
    exact sub_eq_zero.mp hnil
  | succ k ih =>
    rw [henselIdempotentIter_step_comm]
    apply ih
    · have h2 : e * u ^ 2 = u ^ 2 := by rw [pow_two, ← mul_assoc, heu]
      have h3 : e * u ^ 3 = u ^ 3 := by rw [pow_succ', ← mul_assoc, heu]
      calc
        e * henselIdempotentStep u = 3 * (e * u ^ 2) - 2 * (e * u ^ 3) := by
          rw [henselIdempotentStep_def]
          noncomm_ring
        _ = henselIdempotentStep u := by rw [h2, h3, henselIdempotentStep_def]
    · have h2 : u ^ 2 * e = u ^ 2 := by rw [pow_two, mul_assoc, hue]
      have h3 : u ^ 3 * e = u ^ 3 := by rw [pow_succ, mul_assoc, hue]
      calc
        henselIdempotentStep u * e = 3 * (u ^ 2 * e) - 2 * (u ^ 3 * e) := by
          rw [henselIdempotentStep_def]
          noncomm_ring
        _ = henselIdempotentStep u := by rw [h2, h3, henselIdempotentStep_def]
    · have hcomm : Commute ((u - e) ^ 2) (-(2 * u + e)) := by
        have hc1 : Commute (u - e) (-(2 * u + e)) := by
          change (u - e) * (-(2 * u + e)) = (-(2 * u + e)) * (u - e)
          calc
            (u - e) * (-(2 * u + e)) = -2 * u ^ 2 - u * e + 2 * (e * u) + e ^ 2 := by noncomm_ring
            _ = -2 * u ^ 2 - e * u + 2 * (u * e) + e ^ 2 := by rw [hue, heu]
            _ = (-(2 * u + e)) * (u - e) := by noncomm_ring
        exact hc1.pow_left 2
      have hstep : henselIdempotentStep u - e = (u - e) ^ 2 * (-(2 * u + e)) := by
        rw [henselIdempotentStep_sub_idem he heu hue]
        noncomm_ring
      rw [hstep, hcomm.mul_pow (2 ^ k), ← pow_mul, ← pow_succ', hnil, zero_mul]
/-- Frobenius-power recovery of `etaleProj` (`\label{cor:bss-frobenius-projector-recovery}`). -/
theorem OrdinarySlopeSplitting.henselIdempotentIter_pow_F_eq_etaleProj
    {R : Type*} [CommRing R] {D : Type*} [AddCommGroup D] [Module R D]
    {p n : ℕ} {F V : D →ₗ[R] D} (S : OrdinarySlopeSplitting R D p n F V)
    {d k : ℕ} (hd : 1 ≤ d) {W : D →ₗ[R] D}
    (hFd : (F ^ d - LinearMap.id).comp S.etaleProj = (p : R) • W) (hk : n ≤ 2 ^ k) :
    henselIdempotentIter k (F ^ (d * n)) = S.etaleProj := by
  cases n with
  | zero =>
    have h10 : (1 : R) = 0 := by simpa using S.p_pow_eq_zero
    ext x
    calc henselIdempotentIter k (F ^ (d * 0)) x
        = (1 : R) • (henselIdempotentIter k (F ^ (d * 0)) x) := (one_smul R _).symm
      _ = (1 : R) • (S.etaleProj x) := by rw [h10, zero_smul, zero_smul]
      _ = S.etaleProj x := one_smul R _
  | succ m =>
    set e : D →ₗ[R] D := S.etaleProj
    set u : D →ₗ[R] D := F ^ (d * (m + 1))
    have he2 : e ^ 2 = e := by simpa [pow_two, Module.End.mul_eq_comp] using S.etaleProj_idem
    have hdn : d * (m + 1) = (d - 1) * (m + 1) + (m + 1) := by
      simpa [Nat.add_mul, one_mul] using congrArg (· * (m + 1)) (Nat.sub_add_cancel hd).symm
    have huc : u.comp S.connectedProj = 0 := by
      rw [show u = F ^ ((d - 1) * (m + 1)) * F ^ (m + 1) by rw [← pow_add, ← hdn],
        Module.End.mul_eq_comp, LinearMap.comp_assoc, S.pow_n_F_comp_connectedProj,
        LinearMap.comp_zero]
    have hue : u * e = u := by
      calc
        u * e = u.comp (e + S.connectedProj) := by
          rw [LinearMap.comp_add, huc, add_zero]
          rfl
        _ = u := by rw [S.etaleProj_add_connectedProj, LinearMap.comp_id]
    have heu : e * u = u := (S.etaleProj_comm_pow_F (d * (m + 1))).trans hue
    have hpow_de : ∀ j : ℕ, (F ^ d * e) ^ (j + 1) = F ^ (d * (j + 1)) * e := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hcomm : e * F ^ d = F ^ d * e := S.etaleProj_comm_pow_F d
        have hee : e * e = e := S.etaleProj_idem
        calc
          (F ^ d * e) ^ (j + 2) = F ^ (d * (j + 1)) * (e * F ^ d) * e := by
            rw [pow_succ, ih]
            simp only [mul_assoc]
          _ = (F ^ (d * (j + 1)) * F ^ d) * (e * e) := by
            rw [hcomm]
            simp only [mul_assoc]
          _ = F ^ (d * (j + 2)) * e := by rw [← pow_add, ← Nat.mul_succ, hee]
    have hFd0 : F ^ d * e = e + (p : R) • W := by
      apply sub_eq_iff_eq_add'.mp
      have hsub : F ^ d * e - e = (F ^ d - LinearMap.id).comp e := by
        rw [LinearMap.sub_comp, LinearMap.id_comp]
        rfl
      exact hsub.trans hFd
    have hexQ : ∀ j : ℕ, ∃ Q : D →ₗ[R] D, (F ^ d * e) ^ (j + 1) = e + (p : R) • Q := by
      intro j
      induction j with
      | zero => exact ⟨W, by simpa using hFd0⟩
      | succ j ih =>
        rcases ih with ⟨Q, hQ⟩
        have hee : e * e = e := S.etaleProj_idem
        refine ⟨e * W + Q * e + (p : R) • (Q * W), ?_⟩
        rw [pow_succ, hQ, hFd0, add_mul, mul_add, mul_add, hee, mul_smul_comm, smul_mul_assoc,
          smul_mul_assoc, mul_smul_comm, smul_add, smul_add]
        abel
    rcases hexQ m with ⟨Q, hQ⟩
    have hue_sub : u - e = (p : R) • Q := by
      rw [hpow_de m, hue] at hQ
      exact sub_eq_iff_eq_add'.mpr hQ
    have hp2k : (p : R) ^ (2 ^ k) = 0 := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
      rw [hr, pow_add, S.p_pow_eq_zero, zero_mul]
    have hnil : (u - e) ^ (2 ^ k) = 0 := by rw [hue_sub, smul_pow, hp2k, zero_smul]
    exact henselIdempotentIter_eq_idem_of_sub_pow_eq_zero he2 heu hue hnil

end HenselIdempotent

/-! ### 5. Explicit Block-Matrix Ordinary Models and Supersingular Non-Splitting -/

section ModelsAndSupersingular

/-- Signature-`(a, b)` ordinary Frobenius matrix (`\label{con:bss-block-ordinary}`). -/
def blockOrdinaryFMatrix {a b : ℕ} {R : Type*} [CommRing R] (p : ℕ)
    (U_conn : (Matrix (Fin a) (Fin a) R)ˣ) (U_et : (Matrix (Fin b) (Fin b) R)ˣ) :
    Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R :=
  Matrix.fromBlocks ((p : R) • (↑U_conn⁻¹ : Matrix (Fin a) (Fin a) R)) 0 0
    (↑U_et : Matrix (Fin b) (Fin b) R)
/-- Signature-`(a, b)` ordinary Verschiebung matrix (`\label{con:bss-block-ordinary}`). -/
def blockOrdinaryVMatrix {a b : ℕ} {R : Type*} [CommRing R] (p : ℕ)
    (U_conn : (Matrix (Fin a) (Fin a) R)ˣ) (U_et : (Matrix (Fin b) (Fin b) R)ˣ) :
    Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R :=
  Matrix.fromBlocks (↑U_conn : Matrix (Fin a) (Fin a) R) 0 0
    ((p : R) • (↑U_et⁻¹ : Matrix (Fin b) (Fin b) R))
/-- Block-diagonal étale projector matrix `diag(0, I_b)` (`\label{con:bss-block-ordinary}`). -/
def blockEtaleProjMatrix (a b : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R := Matrix.fromBlocks 0 0 0 1
/-- Product `F_{a,b} * V_{a,b} = (p : R) • 1` (`\label{con:bss-block-ordinary}`). -/
theorem blockOrdinaryFMatrix_mul_V {a b : ℕ} {R : Type*} [CommRing R] (p : ℕ)
    (U_conn : (Matrix (Fin a) (Fin a) R)ˣ) (U_et : (Matrix (Fin b) (Fin b) R)ˣ) :
    blockOrdinaryFMatrix p U_conn U_et * blockOrdinaryVMatrix p U_conn U_et =
      (p : R) • (1 : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) R) := by
  rw [blockOrdinaryFMatrix, blockOrdinaryVMatrix, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, smul_mul_assoc,
    mul_smul_comm, Units.inv_mul, Units.mul_inv]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
  simp only [smul_zero]
/-- Linear automorphism from `U ∈ GL_m(R)` (`\label{con:bss-block-ordinary}`). -/
def matrixUnitLinearEquiv {m : ℕ} {R : Type*} [CommRing R]
    (U : (Matrix (Fin m) (Fin m) R)ˣ) : (Fin m → R) ≃ₗ[R] (Fin m → R) where
  toFun := Matrix.toLin' (↑U : Matrix (Fin m) (Fin m) R)
  map_add' := map_add (Matrix.toLin' (↑U : Matrix (Fin m) (Fin m) R))
  map_smul' := map_smul (Matrix.toLin' (↑U : Matrix (Fin m) (Fin m) R))
  invFun := Matrix.toLin' (↑U⁻¹ : Matrix (Fin m) (Fin m) R)
  left_inv x := by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  right_inv x := by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
/-- Signature-`(a, b)` ordinary Frobenius map (`\label{con:bss-block-ordinary}`). -/
def blockOrdinaryF {a b : ℕ} {R : Type*} [CommRing R] (p : ℕ)
    (U_conn : (Matrix (Fin a) (Fin a) R)ˣ) (U_et : (Matrix (Fin b) (Fin b) R)ˣ) :
    ((Fin a → R) × (Fin b → R)) →ₗ[R] ((Fin a → R) × (Fin b → R)) :=
  ((p : R) • Matrix.toLin' (↑U_conn⁻¹ : Matrix (Fin a) (Fin a) R)).prodMap
    (Matrix.toLin' (↑U_et : Matrix (Fin b) (Fin b) R))
/-- Signature-`(a, b)` ordinary Verschiebung map (`\label{con:bss-block-ordinary}`). -/
def blockOrdinaryV {a b : ℕ} {R : Type*} [CommRing R] (p : ℕ)
    (U_conn : (Matrix (Fin a) (Fin a) R)ˣ) (U_et : (Matrix (Fin b) (Fin b) R)ˣ) :
    ((Fin a → R) × (Fin b → R)) →ₗ[R] ((Fin a → R) × (Fin b → R)) :=
  (Matrix.toLin' (↑U_conn : Matrix (Fin a) (Fin a) R)).prodMap
    ((p : R) • Matrix.toLin' (↑U_et⁻¹ : Matrix (Fin b) (Fin b) R))
/-- Connected-block Barsotti–Tate pair `(p • U⁻¹, U)` (`\label{con:bss-block-ordinary}`). -/
theorem unitConnIsBarsottiTatePair {a : ℕ} {R : Type*} [CommRing R] (p : ℕ)
    (U : (Matrix (Fin a) (Fin a) R)ˣ) :
    IsBarsottiTatePair p ((p : R) • Matrix.toLin' (↑U⁻¹ : Matrix (Fin a) (Fin a) R))
      (Matrix.toLin' (↑U : Matrix (Fin a) (Fin a) R)) :=
  ⟨LinearMap.ext fun x => by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec],
   LinearMap.ext fun x => by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec]⟩
/-- Barsotti–Tate pair `(blockOrdinaryF, blockOrdinaryV)` (`\label{con:bss-block-ordinary}`). -/
theorem blockIsBarsottiTatePair {a b : ℕ} {R : Type*} [CommRing R] (p : ℕ)
    (U_conn : (Matrix (Fin a) (Fin a) R)ˣ) (U_et : (Matrix (Fin b) (Fin b) R)ˣ) :
    IsBarsottiTatePair p (blockOrdinaryF p U_conn U_et) (blockOrdinaryV p U_conn U_et) :=
  (unitConnIsBarsottiTatePair p U_conn).prod (unitConnIsBarsottiTatePair p U_et).symm
/-- In `ZMod (p ^ n)`, `(p : ZMod (p ^ n)) ^ n = 0` (`\label{con:bss-block-ordinary}`). -/
theorem zmod_p_pow_eq_zero (p n : ℕ) : ((p : ZMod (p ^ n)) ^ n) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]
/-- Signature-`(a, b)` block `OrdinarySlopeSplitting` (`\label{con:bss-block-ordinary}`). -/
def blockOrdinarySlopeSplitting (p n a b : ℕ) (U_conn : (Matrix (Fin a) (Fin a) (ZMod (p ^ n)))ˣ)
    (U_et : (Matrix (Fin b) (Fin b) (ZMod (p ^ n)))ˣ) : OrdinarySlopeSplitting (ZMod (p ^ n))
      ((Fin a → ZMod (p ^ n)) × (Fin b → ZMod (p ^ n))) p n
      (blockOrdinaryF p U_conn U_et) (blockOrdinaryV p U_conn U_et) :=
  (OrdinarySlopeSplitting.ofConnectedEquiv (zmod_p_pow_eq_zero p n)
    (unitConnIsBarsottiTatePair p U_conn) (matrixUnitLinearEquiv U_conn) rfl).prod
    (OrdinarySlopeSplitting.ofEtaleEquiv (zmod_p_pow_eq_zero p n)
      (unitConnIsBarsottiTatePair p U_et).symm (matrixUnitLinearEquiv U_et) rfl)
@[scoped simp] theorem etaleProj_blockOrdinarySlopeSplitting (p n a b : ℕ)
    (U_conn : (Matrix (Fin a) (Fin a) (ZMod (p ^ n)))ˣ)
    (U_et : (Matrix (Fin b) (Fin b) (ZMod (p ^ n)))ˣ) :
    (blockOrdinarySlopeSplitting p n a b U_conn U_et).etaleProj =
      (0 : (Fin a → ZMod (p ^ n)) →ₗ[ZMod (p ^ n)] (Fin a → ZMod (p ^ n))).prodMap
        LinearMap.id :=
  LinearMap.ext fun x => Prod.ext (sub_self x.1) rfl
/-- Extensionality for `1 × 1` matrices (`\label{prop:bss-concrete-ordinary-witnesses}`). -/
theorem matrix_fin1_ext {R : Type*} {M N : Matrix (Fin 1) (Fin 1) R}
    (h00 : M 0 0 = N 0 0) : M = N := by
  ext i j
  fin_cases i
  fin_cases j
  exact h00
/-- Extensionality for `2 × 2` matrices (`\label{prop:bss-concrete-ordinary-witnesses}`). -/
theorem matrix_fin2_ext {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11
/-- Connected unit `(2)` over `ZMod (3 ^ 2)` (`\label{prop:bss-concrete-ordinary-witnesses}`). -/
def unitConn3211 : (Matrix (Fin 1) (Fin 1) (ZMod (3 ^ 2)))ˣ where
  val := Matrix.of ![![(2 : ZMod (3 ^ 2))]]
  inv := Matrix.of ![![(5 : ZMod (3 ^ 2))]]
  val_inv := matrix_fin1_ext (by decide)
  inv_val := matrix_fin1_ext (by decide)
/-- Étale unit `(4)` over `ZMod (3 ^ 2)` (`\label{prop:bss-concrete-ordinary-witnesses}`). -/
def unitEt3211 : (Matrix (Fin 1) (Fin 1) (ZMod (3 ^ 2)))ˣ where
  val := Matrix.of ![![(4 : ZMod (3 ^ 2))]]
  inv := Matrix.of ![![(7 : ZMod (3 ^ 2))]]
  val_inv := matrix_fin1_ext (by decide)
  inv_val := matrix_fin1_ext (by decide)
/-- Witness for `(p, n, a, b) = (3, 2, 1, 1)` (`\label{prop:bss-concrete-ordinary-witnesses}`). -/
def witnessOrdinarySlopeSplitting3211 : OrdinarySlopeSplitting (ZMod (3 ^ 2))
      ((Fin 1 → ZMod (3 ^ 2)) × (Fin 1 → ZMod (3 ^ 2))) 3 2
      (blockOrdinaryF 3 unitConn3211 unitEt3211)
      (blockOrdinaryV 3 unitConn3211 unitEt3211) :=
  blockOrdinarySlopeSplitting 3 2 1 1 unitConn3211 unitEt3211
/-- Shear unit `[[1, 1], [0, 1]]` mod `5 ^ 2` (`\label{prop:bss-concrete-ordinary-witnesses}`). -/
def unitConn5221 : (Matrix (Fin 2) (Fin 2) (ZMod (5 ^ 2)))ˣ where
  val := Matrix.of ![![1, 1], ![0, 1]]
  inv := Matrix.of ![![1, -1], ![0, 1]]
  val_inv := matrix_fin2_ext (by decide) (by decide) (by decide) (by decide)
  inv_val := matrix_fin2_ext (by decide) (by decide) (by decide) (by decide)
/-- Étale unit `(2)` over `ZMod (5 ^ 2)` (`\label{prop:bss-concrete-ordinary-witnesses}`). -/
def unitEt5221 : (Matrix (Fin 1) (Fin 1) (ZMod (5 ^ 2)))ˣ where
  val := Matrix.of ![![(2 : ZMod (5 ^ 2))]]
  inv := Matrix.of ![![(13 : ZMod (5 ^ 2))]]
  val_inv := matrix_fin1_ext (by decide)
  inv_val := matrix_fin1_ext (by decide)
/-- Witness for `(p, n, a, b) = (5, 2, 2, 1)` (`\label{prop:bss-concrete-ordinary-witnesses}`). -/
def witnessOrdinarySlopeSplitting5221 : OrdinarySlopeSplitting (ZMod (5 ^ 2))
      ((Fin 2 → ZMod (5 ^ 2)) × (Fin 1 → ZMod (5 ^ 2))) 5 2
      (blockOrdinaryF 5 unitConn5221 unitEt5221)
      (blockOrdinaryV 5 unitConn5221 unitEt5221) :=
  blockOrdinarySlopeSplitting 5 2 2 1 unitConn5221 unitEt5221
private theorem p_ne_zero_zmod_sq {p : ℕ} (hp : 2 ≤ p) : (p : ZMod (p ^ 2)) ≠ 0 := by
  intro h0
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff p (p ^ 2)).mp h0)
  have hge : 2 * p ≤ p ^ 2 := (sq p).symm ▸ Nat.mul_le_mul_right p hp
  omega
private theorem one_ne_zero_zmod_sq {p : ℕ} (hp : 2 ≤ p) : (1 : ZMod (p ^ 2)) ≠ 0 := by
  intro h0
  have h0' : ((1 : ℕ) : ZMod (p ^ 2)) = 0 := by simpa using h0
  have hle : p ^ 2 ≤ 1 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 1 (p ^ 2)).mp h0')
  have hge : 4 ≤ p ^ 2 := (sq p).symm ▸ Nat.mul_le_mul hp hp
  omega
private theorem one_ne_zero_zmod {p : ℕ} (hp : 2 ≤ p) : (1 : ZMod p) ≠ 0 := by
  intro h0
  have h0' : ((1 : ℕ) : ZMod p) = 0 := by simpa using h0
  have hle : p ≤ 1 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 1 p).mp h0')
  omega
/-- Mod-`p` idempotent `[[p, p], [0, 1 + p]]` (`\label{prop:bss-concrete-ordinary-witnesses}`). -/
def upperApproxIdemModPSq (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) :=
  Matrix.of ![![(p : ZMod (p ^ 2)), (p : ZMod (p ^ 2))], ![0, 1 + (p : ZMod (p ^ 2))]]
/-- Non-idempotency of `upperApproxIdemModPSq` (`\label{prop:bss-concrete-ordinary-witnesses}`). -/
theorem upperApproxIdemModPSq_not_idem {p : ℕ} (hp : 2 ≤ p) :
    (upperApproxIdemModPSq p) ^ 2 ≠ upperApproxIdemModPSq p := by
  intro heq
  have h00 : ((upperApproxIdemModPSq p) ^ 2) 0 0 = upperApproxIdemModPSq p 0 0 :=
    congrFun (congrFun heq 0) 0
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    simpa [pow_two (p : ZMod (p ^ 2))] using zmod_p_pow_eq_zero p 2
  rw [pow_two (upperApproxIdemModPSq p)] at h00
  simp only [upperApproxIdemModPSq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, hp2] at h00
  exact p_ne_zero_zmod_sq hp h00.symm
/-- Mod-`p^2` idempotency after 1 Hensel step (`\label{prop:bss-concrete-ordinary-witnesses}`). -/
theorem henselStep_upperApproxIdemModPSq_isIdem (p : ℕ) :
    (henselIdempotentStep (upperApproxIdemModPSq p)) ^ 2 =
      henselIdempotentStep (upperApproxIdemModPSq p) := by
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    simpa [pow_two (p : ZMod (p ^ 2))] using zmod_p_pow_eq_zero p 2
  have hdef : (upperApproxIdemModPSq p) ^ 2 - upperApproxIdemModPSq p =
      Matrix.of ![![-(p : ZMod (p ^ 2)), 0], ![0, (p : ZMod (p ^ 2))]] := by
    rw [pow_two (upperApproxIdemModPSq p)]
    refine matrix_fin2_ext ?_ ?_ ?_ ?_
    · simp [upperApproxIdemModPSq, hp2]
    · simp [upperApproxIdemModPSq, mul_add, hp2]
    · simp [upperApproxIdemModPSq]
    · simp only [upperApproxIdemModPSq, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add]
      calc
        (1 + (p : ZMod (p ^ 2))) * (1 + (p : ZMod (p ^ 2))) - (1 + (p : ZMod (p ^ 2)))
          = (p : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by ring
        _ = (p : ZMod (p ^ 2)) := by rw [hp2, add_zero]
  have hnil : ((upperApproxIdemModPSq p) ^ 2 - upperApproxIdemModPSq p) ^ (2 ^ 1) = 0 := by
    rw [pow_one, hdef, pow_two (Matrix.of ![![-(p : ZMod (p ^ 2)), 0], ![0, (p : ZMod (p ^ 2))]])]
    refine matrix_fin2_ext ?_ ?_ ?_ ?_
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hp2]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hp2]
  exact henselIdempotentIter_isIdempotent_of_pow_eq_zero (k := 1) hnil
/-- Supersingular matrix `[[0, p], [1, 0]]` (`\label{thm:bss-supersingular-nonsplitting}`). -/
def supersingularMatrixModPSq (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) :=
  Matrix.of ![![0, (p : ZMod (p ^ 2))], ![1, 0]]
/-- Supersingular `F` on `Fin 2 → ZMod (p ^ 2)` (`\label{thm:bss-supersingular-nonsplitting}`). -/
def supersingularFModPSq (p : ℕ) : (Fin 2 → ZMod (p ^ 2)) →ₗ[ZMod (p ^ 2)] (Fin 2 → ZMod (p ^ 2)) :=
  Matrix.toLin' (supersingularMatrixModPSq p)
/-- Supersingular `V` on `Fin 2 → ZMod (p ^ 2)` (`\label{thm:bss-supersingular-nonsplitting}`). -/
def supersingularVModPSq (p : ℕ) : (Fin 2 → ZMod (p ^ 2)) →ₗ[ZMod (p ^ 2)] (Fin 2 → ZMod (p ^ 2)) :=
  Matrix.toLin' (supersingularMatrixModPSq p)
private theorem supersingularMatrixModPSq_mul_self (p : ℕ) :
    supersingularMatrixModPSq p * supersingularMatrixModPSq p =
      (p : ZMod (p ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_
  · simp [supersingularMatrixModPSq, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [supersingularMatrixModPSq, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [supersingularMatrixModPSq, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [supersingularMatrixModPSq, Matrix.mul_apply, Fin.sum_univ_two]
/-- Supersingular Barsotti–Tate pair mod `p ^ 2` (`\label{thm:bss-supersingular-nonsplitting}`). -/
theorem supersingularModPSq_isBarsottiTatePair (p : ℕ) :
    IsBarsottiTatePair p (supersingularFModPSq p) (supersingularVModPSq p) := by
  have hcomp : (supersingularFModPSq p).comp (supersingularVModPSq p) =
      (p : ZMod (p ^ 2)) • LinearMap.id := by
    rw [supersingularFModPSq, supersingularVModPSq, ← Matrix.toLin'_mul,
      supersingularMatrixModPSq_mul_self, map_smul, Matrix.toLin'_one]
  exact ⟨hcomp, hcomp⟩
/-- Index-`4` nilpotence of supersingular `F, V` (`\label{thm:bss-supersingular-nonsplitting}`). -/
theorem supersingularModPSq_pow_four_eq_zero (p : ℕ) :
    (supersingularFModPSq p) ^ 4 = 0 ∧ (supersingularVModPSq p) ^ 4 = 0 := by
  have h2 : (supersingularFModPSq p) ^ 2 = (p : ZMod (p ^ 2)) • LinearMap.id := by
    rw [pow_two (supersingularFModPSq p), Module.End.mul_eq_comp]
    exact (supersingularModPSq_isBarsottiTatePair p).1
  have h4 : (supersingularFModPSq p) ^ 4 = 0 := by
    calc
      (supersingularFModPSq p) ^ 4 = ((supersingularFModPSq p) ^ 2) ^ 2 := by
        rw [← pow_mul (supersingularFModPSq p) 2 2]
      _ = ((p : ZMod (p ^ 2)) ^ 2) • (LinearMap.id ^ 2) := by
        rw [h2, smul_pow (p : ZMod (p ^ 2)) LinearMap.id 2]
      _ = 0 := by rw [zmod_p_pow_eq_zero p 2, zero_smul]
  exact ⟨h4, h4⟩
/-- Non-existence of splitting mod `p ^ 2` (`\label{thm:bss-supersingular-nonsplitting}`). -/
theorem supersingularModPSq_isEmpty_ordinarySlopeSplitting {p : ℕ} (hp : 2 ≤ p) :
    IsEmpty (OrdinarySlopeSplitting (ZMod (p ^ 2)) (Fin 2 → ZMod (p ^ 2)) p 2
      (supersingularFModPSq p) (supersingularVModPSq p)) := by
  refine ⟨fun S => ?_⟩
  rcases supersingularModPSq_pow_four_eq_zero p with ⟨hF4, hV4⟩
  have he : S.etaleProj = 0 := by rw [← S.pow_F_mul_pow_etaleFInv 4, hF4, zero_mul]
  have hc : S.connectedProj = 0 := by
    change S.symm.etaleProj = 0
    rw [← S.symm.pow_F_mul_pow_etaleFInv 4, hV4, zero_mul]
  have hid :
      (LinearMap.id : (Fin 2 → ZMod (p ^ 2)) →ₗ[ZMod (p ^ 2)] (Fin 2 → ZMod (p ^ 2))) = 0 := by
    rw [← S.etaleProj_add_connectedProj, he, hc, add_zero]
  have h10 : (1 : ZMod (p ^ 2)) = 0 := by
    simpa using congrFun (LinearMap.congr_fun hid ![(1 : ZMod (p ^ 2)), 0]) 0
  exact one_ne_zero_zmod_sq hp h10
/-- Matrix `[[0, 0], [1, 0]]` over `ZMod p` (`\label{thm:bss-supersingular-nonsplitting}`). -/
def supersingularMatrixModP (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  Matrix.of ![![0, 0], ![1, 0]]
/-- Mod-`p` supersingular `F` on `Fin 2 → ZMod p` (`\label{thm:bss-supersingular-nonsplitting}`). -/
def supersingularFModP (p : ℕ) : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) :=
  Matrix.toLin' (supersingularMatrixModP p)
/-- Mod-`p` supersingular `V` on `Fin 2 → ZMod p` (`\label{thm:bss-supersingular-nonsplitting}`). -/
def supersingularVModP (p : ℕ) : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) :=
  Matrix.toLin' (supersingularMatrixModP p)
private theorem supersingularFModP_apply (p : ℕ) (x : Fin 2 → ZMod p) :
    supersingularFModP p x = ![0, x 0] := by
  ext i
  fin_cases i
  · simp [supersingularFModP, supersingularMatrixModP, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  · simp [supersingularFModP, supersingularMatrixModP, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
/-- Supersingular Barsotti–Tate pair mod `p` (`\label{thm:bss-supersingular-nonsplitting}`). -/
theorem supersingularModP_isBarsottiTatePair (p : ℕ) :
    IsBarsottiTatePair p (supersingularFModP p) (supersingularVModP p) := by
  have hcomp : (supersingularFModP p).comp (supersingularVModP p) =
      (p : ZMod p) • LinearMap.id := by
    rw [ZMod.natCast_self, zero_smul]
    refine LinearMap.ext fun x => funext fun i => ?_
    change supersingularFModP p (supersingularFModP p x) i = 0
    rw [supersingularFModP_apply, supersingularFModP_apply]
    fin_cases i
    · rfl
    · rfl
  exact ⟨hcomp, hcomp⟩
/-- Mod-`p` supersingular `range F = ker F` (`\label{thm:bss-supersingular-nonsplitting}`). -/
theorem supersingularModP_range_eq_ker (p : ℕ) :
    LinearMap.range (supersingularFModP p) = LinearMap.ker (supersingularFModP p) := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  refine ⟨fun ⟨x, hx⟩ => ?_, fun hv => ?_⟩
  · subst hx
    rw [supersingularFModP_apply, supersingularFModP_apply]
    ext i
    fin_cases i
    · rfl
    · rfl
  · have hv0 : v 0 = 0 := by
      have h1 := congrFun hv 1
      rw [supersingularFModP_apply] at h1
      simpa using h1
    refine ⟨![v 1, 0], ?_⟩
    rw [supersingularFModP_apply]
    ext i
    fin_cases i
    · exact hv0.symm
    · rfl
/-- Supersingular `range F ⊓ ker F ≠ ⊥` (`\label{thm:bss-supersingular-nonsplitting}`). -/
theorem supersingularModP_range_inf_ker_ne_bot {p : ℕ} (hp : 2 ≤ p) :
    LinearMap.range (supersingularFModP p) ⊓ LinearMap.ker (supersingularFModP p) ≠ ⊥ := by
  rw [supersingularModP_range_eq_ker, inf_idem]
  intro hbot
  have hmem : (![(0 : ZMod p), 1] : Fin 2 → ZMod p) ∈ LinearMap.ker (supersingularFModP p) := by
    rw [LinearMap.mem_ker, supersingularFModP_apply]
    ext i
    fin_cases i
    · rfl
    · rfl
  rw [hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero_zmod hp (congrFun hmem 1)
/-- Non-existence of splitting mod `p` (`\label{thm:bss-supersingular-nonsplitting}`). -/
theorem supersingularModP_isEmpty_ordinarySlopeSplitting {p : ℕ} (hp : 2 ≤ p) :
    IsEmpty (OrdinarySlopeSplitting (ZMod p) (Fin 2 → ZMod p) p 1
      (supersingularFModP p) (supersingularVModP p)) := by
  refine ⟨fun S => ?_⟩
  have hsq : (supersingularFModP p) ^ 2 = 0 := by
    rw [pow_two, Module.End.mul_eq_comp]
    have h1 := (supersingularModP_isBarsottiTatePair p).1
    rwa [ZMod.natCast_self, zero_smul] at h1
  have he : S.etaleProj = 0 := by rw [← S.pow_F_mul_pow_etaleFInv 2, hsq, zero_mul]
  have hc : S.connectedProj = 0 := by
    change S.symm.etaleProj = 0
    rw [← S.symm.pow_F_mul_pow_etaleFInv 2, show (supersingularVModP p) ^ 2 = 0 from hsq, zero_mul]
  have hid : (LinearMap.id : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p)) = 0 := by
    rw [← S.etaleProj_add_connectedProj, he, hc, add_zero]
  have h10 : (1 : ZMod p) = 0 := by
    simpa using congrFun (LinearMap.congr_fun hid ![(1 : ZMod p), 0]) 0
  exact one_ne_zero_zmod hp h10

end ModelsAndSupersingular

end UnitaryShimura.OrdinaryIgusaTrivialization.BarsottiSlopeSplitting
