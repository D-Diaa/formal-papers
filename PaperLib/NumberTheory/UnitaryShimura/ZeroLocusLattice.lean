module

public import PaperLib.NumberTheory.UnitaryShimura.LocalInvariant
public import PaperLib.NumberTheory.UnitaryShimura.SplitTrifurcation
public import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Basic
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.NumberTheory.Padics.LocalField
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import TauCeti.NumberTheory.HilbertSymbol.Archimedean
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Norm.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Split-Prime Zero-Type Lattice Correspondence and Concrete Witnesses over $\mathbb{Q}(\sqrt{-3})$

Completes the local-global linear algebra of self-dual $\mathcal{O}_K$-lattices at a split prime
$(p) = \mathfrak{p}\bar{\mathfrak{p}}$ in the $0$-type branch $\tilde{\mathfrak{a}}_0 =
x(\mathfrak{a}_0)$, constructing the modified lower-rank self-dual lattice
$\mathfrak{a}' = \mathfrak{p} \cdot b^\vee + b$ inside $W' = x(W_0)^\perp$ together with the index
formulas $[\tilde{\mathfrak{a}}_0 \oplus \mathfrak{a}' : \tilde{\mathfrak{a}}_0 \oplus b] = p$ and
$[\mathfrak{a} : \tilde{\mathfrak{a}}_0 \oplus b] = p^2$ and the canonical $\mathcal{O}_K$-linear
injection $(p^{-1}\tilde{\mathfrak{a}}_0 / \tilde{\mathfrak{a}}_0)[\mathfrak{p}] \hookrightarrow
(p^{-1}\mathfrak{a}' / \mathfrak{a}')[\mathfrak{p}]$. Instantiates the theory on concrete
signature-$(1, 1)$ and signature-$(2, 1)$ Hermitian spaces over $\mathbb{Q}(\sqrt{-3})$.

## Main declarations

* `UnitaryShimura.lattice_zero_decomposition`: in the $0$-type split-prime branch
  $\tilde{\mathfrak{a}}_0 = x(\mathfrak{a}_0)$, proves self-duality of
  $\mathfrak{a}' = \mathfrak{p} \cdot b^\vee + b$, the quotient index identities $p$ and $p^2$, and
  the $\mathfrak{p}$-torsion isomorphisms and canonical injection.
* `UnitaryShimura.QuadNeg3`, `UnitaryShimura.conjNeg3`, `UnitaryShimura.diagHermitianSpace`,
  `UnitaryShimura.stdLattice`, `UnitaryShimura.isRelevant_diagHermitianSpace`: concrete quadratic
  field $\mathbb{Q}(\sqrt{-3})$ and relevant unit-sign diagonal Hermitian spaces.
* `UnitaryShimura.sig11Space`, `UnitaryShimura.sig11Space_witness`,
  `UnitaryShimura.sig21Space`, `UnitaryShimura.sig21Space_witness`: concrete signature-$(1, 1)$ and
  signature-$(2, 1)$ relevant Hermitian spaces over $\mathbb{Q}(\sqrt{-3})$ verifying local
  invariants and norm-$7$ split-prime vectors.
-/

@[expose] public section

open scoped NumberField Pointwise

namespace UnitaryShimura

/-! ### Zero-Type Split-Prime Self-Dual Lattice Correspondence -/

section ZeroTypeDecomposition
variable {K : Type*} [Field K] [NumberField K] {σ : K ≃ₐ[ℚ] K}

private lemma zero_card_modified_quot
    {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    {W0K W'K : Submodule K V} (π' : V →ₗ[𝓞 K] W'K)
    (hπ'_W0 : ∀ v : W0K, π' v.1 = 0) (hπ'_W' : ∀ v : W'K, π' v.1 = v)
    {p : ℕ} {𝔭 𝔭bar : Ideal (𝓞 K)} (hcop : 𝔭 ⊔ 𝔭bar = ⊤)
    (hprod : 𝔭 * 𝔭bar = Ideal.span {(p : 𝓞 K)}) (hnorm𝔭bar : Ideal.absNorm 𝔭bar = p)
    {a0t : Submodule (𝓞 K) V} (ha0t_W0 : ∀ v ∈ a0t, v ∈ W0K)
    {b bDual : Submodule (𝓞 K) W'K} (hb_le_bDual : b ≤ bDual)
    (eB_ring : (↥bDual ⧸ Submodule.comap bDual.subtype b) ≃ₗ[𝓞 K]
      (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)})) :
    let a' : Submodule (𝓞 K) W'K := 𝔭 • bDual ⊔ b
    let incW' : W'K →ₗ[𝓞 K] V := W'K.subtype.restrictScalars (𝓞 K)
    let bV : Submodule (𝓞 K) V := Submodule.map incW' b
    let a'V : Submodule (𝓞 K) V := Submodule.map incW' a'
    Nat.card (↥(a0t ⊔ a'V) ⧸ Submodule.comap (a0t ⊔ a'V).subtype (a0t ⊔ bV)) = p := by
  intro a' incW' bV a'V
  have hmk_smul (J : Ideal (𝓞 K)) (r y : 𝓞 K) :
      r • Ideal.Quotient.mk J y = Ideal.Quotient.mk J (r * y) := rfl
  have htop_mem : (1 : 𝓞 K) ∈ 𝔭 ⊔ 𝔭bar := hcop.symm ▸ Submodule.mem_top
  let subB : Submodule (𝓞 K) ↥bDual := Submodule.comap bDual.subtype b
  let subA' : Submodule (𝓞 K) ↥a' := Submodule.comap a'.subtype b
  let subSup : Submodule (𝓞 K) ↥(a0t ⊔ a'V) := Submodule.comap (a0t ⊔ a'V).subtype (a0t ⊔ bV)
  let fMap : ↥a' →ₗ[𝓞 K] (↥(a0t ⊔ a'V) ⧸ subSup) :=
    (Submodule.mkQ subSup).comp
      ({ toFun := fun u ↦ ⟨u.1.1, (le_sup_right : a'V ≤ a0t ⊔ a'V) ⟨u.1, u.2, rfl⟩⟩
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : ↥a' →ₗ[𝓞 K] ↥(a0t ⊔ a'V))
  have hf_ker : LinearMap.ker fMap = subA' := by
    ext ⟨u, hu⟩
    simp only [LinearMap.mem_ker, fMap, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, subSup, subA', Submodule.coe_subtype]
    change u.1 ∈ a0t ⊔ bV ↔ u ∈ b
    constructor
    · intro hmem
      obtain ⟨v₀, hv₀, v', hv', hsum⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨w, hw, rfl⟩ := hv'
      have hπ'eq : π' u.1 = w := by
        rw [← hsum, map_add, hπ'_W0 ⟨v₀, ha0t_W0 v₀ hv₀⟩]
        change 0 + π' w.1 = w
        rw [hπ'_W' w, zero_add]
      rw [hπ'_W' u] at hπ'eq; rw [hπ'eq]; exact hw
    · intro hu'; exact (le_sup_right : bV ≤ a0t ⊔ bV) ⟨u, hu', rfl⟩
  have hf_surj : Function.Surjective fMap := by
    intro qz
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective subSup qz
    obtain ⟨z₀, hz₀, z', hz', hzz⟩ := Submodule.mem_sup.mp z.2
    obtain ⟨u, hu, rfl⟩ := hz'
    refine ⟨⟨u, hu⟩, ?_⟩
    change Submodule.Quotient.mk (p := subSup)
      ⟨u.1, (le_sup_right : a'V ≤ a0t ⊔ a'V) ⟨u, hu, rfl⟩⟩ =
      Submodule.Quotient.mk (p := subSup) z
    rw [Submodule.Quotient.eq]
    change u.1 - z.1 ∈ a0t ⊔ bV
    have hzz' : z₀ + u.1 = z.1 := hzz
    rw [← hzz', show u.1 - (z₀ + u.1) = -z₀ by abel]
    exact (a0t ⊔ bV).neg_mem ((le_sup_left : a0t ≤ a0t ⊔ bV) hz₀)
  let e_a' : (↥a' ⧸ subA') ≃ₗ[𝓞 K] (↥(a0t ⊔ a'V) ⧸ subSup) :=
    (Submodule.quotEquivOfEq subA' (LinearMap.ker fMap) hf_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective fMap hf_surj)
  rw [← Nat.card_congr e_a'.toEquiv]
  let pIdeal : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  let R𝔭 : Submodule (𝓞 K) (𝓞 K ⧸ pIdeal) := Submodule.map (Submodule.mkQ pIdeal) 𝔭
  have ha'_le_bDual : a' ≤ bDual :=
    sup_le (Submodule.smul_le.mpr fun r _ u hu ↦ bDual.smul_mem r hu) hb_le_bDual
  let incl : ↥a' →ₗ[𝓞 K] (𝓞 K ⧸ pIdeal) :=
    eB_ring.toLinearMap.comp ((Submodule.mkQ subB).comp (Submodule.inclusion ha'_le_bDual))
  have hincl_ker : LinearMap.ker incl = subA' := by
    ext ⟨u, hu⟩
    simp only [LinearMap.mem_ker, incl, LinearMap.comp_apply, LinearEquiv.coe_coe,
      map_eq_zero_iff _ eB_ring.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  have hincl_range : LinearMap.range incl = R𝔭 := by
    ext z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [LinearMap.mem_range, R𝔭, Submodule.mem_map, Submodule.mkQ_apply]
    constructor
    · rintro ⟨⟨u, hu⟩, hu_eq⟩
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
      have hmk : incl ⟨u₁ + u₂, hu⟩ = eB_ring (Submodule.Quotient.mk ⟨u₁,
          Submodule.smul_le.mpr (fun s _ w hw ↦ bDual.smul_mem s hw) hu₁⟩) := by
        change eB_ring (Submodule.Quotient.mk (p := subB) ⟨u₁ + u₂, ha'_le_bDual hu⟩) = _
        congr 1; rw [Submodule.Quotient.eq]
        change u₁ + u₂ - u₁ ∈ b; rw [add_sub_cancel_left]; exact hu₂
      rw [hmk] at hu_eq
      suffices ∀ w ∈ 𝔭 • bDual, ∃ hw : w ∈ bDual, ∃ s ∈ 𝔭,
          eB_ring (Submodule.Quotient.mk ⟨w, hw⟩) = Ideal.Quotient.mk pIdeal s by
        obtain ⟨_, s, hs, hs_eq⟩ := this u₁ hu₁
        exact ⟨s, hs, hs_eq.symm.trans hu_eq⟩
      intro w hw
      refine Submodule.smul_induction_on hw (fun s hs y hy ↦ ?_) (fun w₁ w₂ h₁ h₂ ↦ ?_)
      · obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (eB_ring (Submodule.Quotient.mk ⟨y, hy⟩))
        refine ⟨bDual.smul_mem s hy, s * t, 𝔭.mul_mem_right t hs, ?_⟩
        have hsm : Submodule.Quotient.mk (p := subB) ⟨s • y, bDual.smul_mem s hy⟩ =
            s • Submodule.Quotient.mk ⟨y, hy⟩ := rfl
        rw [hsm, map_smul, ← ht, hmk_smul]
      · obtain ⟨hw₁, s₁, hs₁, h1⟩ := h₁; obtain ⟨hw₂, s₂, hs₂, h2⟩ := h₂
        refine ⟨bDual.add_mem hw₁ hw₂, s₁ + s₂, 𝔭.add_mem hs₁ hs₂, ?_⟩
        have hadd : Submodule.Quotient.mk (p := subB) ⟨w₁ + w₂, bDual.add_mem hw₁ hw₂⟩ =
            Submodule.Quotient.mk ⟨w₁, hw₁⟩ + Submodule.Quotient.mk ⟨w₂, hw₂⟩ := rfl
        rw [hadd, map_add, h1, h2, map_add]
    · rintro ⟨s, hs, hsr⟩
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective subB
        (eB_ring.symm (Ideal.Quotient.mk pIdeal 1))
      refine ⟨⟨s • y.1, (le_sup_left : 𝔭 • bDual ≤ a') (Submodule.smul_mem_smul hs y.2)⟩, ?_⟩
      change eB_ring (Submodule.Quotient.mk (p := subB) (s • y)) = Ideal.Quotient.mk pIdeal r
      rw [Submodule.Quotient.mk_smul, map_smul, hy, eB_ring.apply_symm_apply, hmk_smul, mul_one]
      exact hsr
  let eRing : (𝓞 K ⧸ pIdeal) ≃+* (𝓞 K ⧸ 𝔭) × (𝓞 K ⧸ 𝔭bar) :=
    (Ideal.quotEquivOfEq hprod.symm).trans
      (Ideal.quotientMulEquivQuotientProd 𝔭 𝔭bar (Ideal.isCoprime_iff_sup_eq.mpr hcop))
  let gMap : ↥R𝔭 → (𝓞 K ⧸ 𝔭bar) := fun z ↦ (eRing z.1).2
  have hg_bij : Function.Bijective gMap := by
    constructor
    · rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
      apply Subtype.ext; apply eRing.injective
      obtain ⟨s₁, hs₁, hs₁_eq⟩ := hz₁; obtain ⟨s₂, hs₂, hs₂_eq⟩ := hz₂
      have h1 : (eRing (Ideal.Quotient.mk pIdeal s₁)).1 = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr hs₁
      have h2 : (eRing (Ideal.Quotient.mk pIdeal s₂)).1 = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr hs₂
      have heq1 : (eRing z₁).1 = (eRing z₂).1 := by
        rw [← hs₁_eq, ← hs₂_eq, Submodule.mkQ_apply, Submodule.mkQ_apply]
        exact h1.trans h2.symm
      exact Prod.ext heq1 heq
    · intro w
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective w
      obtain ⟨r₁, hr₁, s₁, hs₁, hrs⟩ := Submodule.mem_sup.mp htop_mem
      refine ⟨⟨Ideal.Quotient.mk pIdeal (r₁ * r), ⟨r₁ * r, 𝔭.mul_mem_right r hr₁, rfl⟩⟩, ?_⟩
      change Ideal.Quotient.mk 𝔭bar (r₁ * r) = Ideal.Quotient.mk 𝔭bar r
      rw [Ideal.Quotient.eq]
      have hsub : r₁ * r - r = -(s₁ * r) := by
        have h1 : r₁ * r + s₁ * r = r := by rw [← add_mul, hrs, one_mul]
        linear_combination h1
      rw [hsub]; exact 𝔭bar.neg_mem (𝔭bar.mul_mem_right r hs₁)
  let e_quot_range : (↥a' ⧸ subA') ≃ₗ[𝓞 K] ↥R𝔭 :=
    ((Submodule.quotEquivOfEq subA' (LinearMap.ker incl) hincl_ker.symm).trans
      (LinearMap.quotKerEquivRange incl)).trans (LinearEquiv.ofEq _ _ hincl_range)
  rw [Nat.card_congr e_quot_range.toEquiv, Nat.card_congr (Equiv.ofBijective gMap hg_bij),
    ← Ideal.absNorm_eq_natCard, hnorm𝔭bar]

omit [NumberField K] in
private lemma zero_torsion_injection
    {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    {W0K W'K : Submodule K V} {p : ℕ}
    (hpOK_ne : algebraMap (𝓞 K) K (p : 𝓞 K) ≠ 0)
    {𝔭 𝔭bar : Ideal (𝓞 K)} (htop_mem : (1 : 𝓞 K) ∈ 𝔭 ⊔ 𝔭bar)
    (hprod : 𝔭 * 𝔭bar = Ideal.span {(p : 𝓞 K)})
    {a : Submodule (𝓞 K) V} {b bDual : Submodule (𝓞 K) W'K}
    (hp_bDual : (p : 𝓞 K) • bDual ≤ b)
    (e0' : (↥(invScaleLattice p (restrictLattice W0K a)) ⧸
      Submodule.comap (invScaleLattice p (restrictLattice W0K a)).subtype
        (restrictLattice W0K a)) ≃ₗ[𝓞 K]
      (↥bDual ⧸ Submodule.comap bDual.subtype b)) :
    let a' : Submodule (𝓞 K) W'K := 𝔭 • bDual ⊔ b
    let a0t : Submodule (𝓞 K) V := a ⊓ W0K.restrictScalars (𝓞 K)
    Nonempty (torsionQuot p 𝔭 a0t ≃ₗ[𝓞 K]
      idealTorsion 𝔭 (M := ↥bDual ⧸ Submodule.comap bDual.subtype b)) ∧
    Nonempty (torsionQuot p 𝔭 b ≃ₗ[𝓞 K] torsionQuot p 𝔭 a') ∧
    ∃ t : torsionQuot p 𝔭 a0t →ₗ[𝓞 K] torsionQuot p 𝔭 a', Function.Injective t := by
  intro a' a0t
  let a0W : Submodule (𝓞 K) W0K := restrictLattice W0K a
  let subA0W : Submodule (𝓞 K) ↥(invScaleLattice p a0W) :=
    Submodule.comap (invScaleLattice p a0W).subtype a0W
  let subB : Submodule (𝓞 K) ↥bDual := Submodule.comap bDual.subtype b
  let e_a0t_W : ↥(invScaleLattice p a0t) ≃ₗ[𝓞 K] ↥(invScaleLattice p a0W) :=
    LinearEquiv.ofBijective
      ({ toFun := fun v : ↥(invScaleLattice p a0t) ↦
           have hvW0 : v.1 ∈ W0K := by
             have hpv : (p : 𝓞 K) • v.1 ∈ W0K := v.2.2
             have h1 : v.1 = (algebraMap (𝓞 K) K (p : 𝓞 K))⁻¹ • ((p : 𝓞 K) • v.1) := by
               rw [← algebraMap_smul K (p : 𝓞 K) v.1, smul_smul, inv_mul_cancel₀ hpOK_ne, one_smul]
             rw [h1]; exact W0K.smul_mem _ hpv
           ⟨⟨v.1, hvW0⟩, v.2.1⟩
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } :
        ↥(invScaleLattice p a0t) →ₗ[𝓞 K] ↥(invScaleLattice p a0W))
      ⟨fun v₁ v₂ h ↦ Subtype.ext (congrArg (fun z : ↥(invScaleLattice p a0W) ↦ z.1.1) h),
       fun ⟨⟨v, hvW⟩, hva⟩ ↦
         ⟨⟨v, hva, W0K.smul_mem (algebraMap (𝓞 K) K (p : 𝓞 K)) hvW |> fun h ↦ by
           rwa [algebraMap_smul] at h⟩, rfl⟩⟩
  have he_a0t_map :
      Submodule.map (e_a0t_W : ↥(invScaleLattice p a0t) →ₗ[𝓞 K] ↥(invScaleLattice p a0W))
        (Submodule.comap (invScaleLattice p a0t).subtype a0t) = subA0W := by
    ext ⟨⟨v, hvW⟩, hva⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, subA0W, Submodule.coe_subtype]
    refine ⟨fun ⟨u, hu, huv⟩ ↦ ?_, fun hv ↦ ?_⟩
    · have huv1 : u.1 = v := congrArg (fun z : ↥(invScaleLattice p a0W) ↦ z.1.1) huv
      change v ∈ a; rw [← huv1]; exact hu.1
    · refine ⟨⟨v, hva, ?_⟩, ⟨hv, hvW⟩, rfl⟩
      change (p : 𝓞 K) • v ∈ W0K
      rw [← algebraMap_smul K (p : 𝓞 K) v]; exact W0K.smul_mem _ hvW
  let e_a0t_bDual :
      (↥(invScaleLattice p a0t) ⧸ Submodule.comap (invScaleLattice p a0t).subtype a0t) ≃ₗ[𝓞 K]
      (↥bDual ⧸ subB) :=
    (Submodule.Quotient.equiv _ _ e_a0t_W he_a0t_map).trans e0'
  let e_tor₁ : torsionQuot p 𝔭 a0t ≃ₗ[𝓞 K] idealTorsion 𝔭 (M := ↥bDual ⧸ subB) :=
    { toFun := fun z ↦ ⟨e_a0t_bDual z.1, fun r hr ↦ by rw [← map_smul, z.2 r hr, map_zero]⟩
      invFun := fun z ↦ ⟨e_a0t_bDual.symm z.1, fun r hr ↦ by rw [← map_smul, z.2 r hr, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add e_a0t_bDual _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul e_a0t_bDual _ _)
      left_inv := fun z ↦ Subtype.ext (e_a0t_bDual.symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext (e_a0t_bDual.apply_symm_apply z.1) }
  have hb_le_a' : b ≤ a' := le_sup_right
  have hinv_b_le_a' : invScaleLattice p b ≤ invScaleLattice p a' := fun u hu ↦ hb_le_a' hu
  let subInvB : Submodule (𝓞 K) ↥(invScaleLattice p b) :=
    Submodule.comap (invScaleLattice p b).subtype b
  let subInvA' : Submodule (𝓞 K) ↥(invScaleLattice p a') :=
    Submodule.comap (invScaleLattice p a').subtype a'
  let incl_ba' : (↥(invScaleLattice p b) ⧸ subInvB) →ₗ[𝓞 K] (↥(invScaleLattice p a') ⧸ subInvA') :=
    Submodule.mapQ _ _ (Submodule.inclusion hinv_b_le_a') (fun _ hu ↦ hb_le_a' hu)
  let t_ba' : torsionQuot p 𝔭 b →ₗ[𝓞 K] torsionQuot p 𝔭 a' :=
    { toFun := fun z ↦ ⟨incl_ba' z.1, fun r hr ↦ by rw [← map_smul, z.2 r hr, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add incl_ba' _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul incl_ba' _ _) }
  have h𝔭bar_a' : ∀ s ∈ 𝔭bar, ∀ u ∈ a', s • u ∈ b := fun s hs u hu ↦ by
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
    rw [smul_add]
    refine b.add_mem ?_ (b.smul_mem s hu₂)
    have hmul : s • u₁ ∈ (𝔭bar * 𝔭) • bDual := by
      rw [Submodule.mul_smul]; exact Submodule.smul_mem_smul hs hu₁
    rw [mul_comm, hprod, Submodule.ideal_span_singleton_smul] at hmul
    exact hp_bDual hmul
  have ht_ba'_bij : Function.Bijective t_ba' := by
    obtain ⟨r₀, hr₀, s₀, hs₀, hrs₀⟩ := Submodule.mem_sup.mp htop_mem
    constructor
    · intro z₁ z₂ heq
      apply Subtype.ext
      have hdiff : incl_ba' (z₁.1 - z₂.1) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val heq)
      obtain ⟨u, hu_eq⟩ := Submodule.Quotient.mk_surjective subInvB (z₁.1 - z₂.1)
      rw [← hu_eq] at hdiff
      have hu_a' : u.1 ∈ a' := (Submodule.Quotient.mk_eq_zero subInvA').mp hdiff
      have hs₀u : s₀ • u.1 ∈ b := h𝔭bar_a' s₀ hs₀ u.1 hu_a'
      have hr₀u : r₀ • u.1 ∈ b := by
        have htor : r₀ • (z₁.1 - z₂.1) = 0 := by rw [smul_sub, z₁.2 r₀ hr₀, z₂.2 r₀ hr₀, sub_self]
        rw [← hu_eq, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at htor
        exact htor
      have hu_b : u.1 ∈ b := by
        rw [show u.1 = r₀ • u.1 + s₀ • u.1 by rw [← add_smul, hrs₀, one_smul]]
        exact b.add_mem hr₀u hs₀u
      have hzero_diff : z₁.1 - z₂.1 = 0 := by
        rw [← hu_eq, Submodule.Quotient.mk_eq_zero]; exact hu_b
      exact sub_eq_zero.mp hzero_diff
    · intro w
      obtain ⟨u, hu_eq⟩ := Submodule.Quotient.mk_surjective subInvA' w.1
      have hs₀u_mem : s₀ • u.1 ∈ invScaleLattice p b := by
        change (p : 𝓞 K) • (s₀ • u.1) ∈ b
        rw [smul_comm]; exact h𝔭bar_a' s₀ hs₀ ((p : 𝓞 K) • u.1) u.2
      have htor_s : ∀ r ∈ 𝔭,
          r • Submodule.Quotient.mk (p := subInvB) ⟨s₀ • u.1, hs₀u_mem⟩ = 0 := fun r hr ↦ by
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        change r • (s₀ • u.1) ∈ b
        have hru : r • u.1 ∈ a' := by
          have h0 := w.2 r hr
          rw [← hu_eq, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
          exact h0
        rw [smul_comm]; exact h𝔭bar_a' s₀ hs₀ (r • u.1) hru
      refine ⟨⟨Submodule.Quotient.mk ⟨s₀ • u.1, hs₀u_mem⟩, htor_s⟩, Subtype.ext ?_⟩
      change Submodule.Quotient.mk (p := subInvA')
        ⟨s₀ • u.1, hinv_b_le_a' hs₀u_mem⟩ = w.1
      have hsw : s₀ • w.1 = w.1 := by
        have h1 : (r₀ + s₀) • w.1 = w.1 := by rw [hrs₀, one_smul]
        rw [add_smul, w.2 r₀ hr₀, zero_add] at h1; exact h1
      rw [← hsw, ← hu_eq]; rfl
  let e_tor₂ : torsionQuot p 𝔭 b ≃ₗ[𝓞 K] torsionQuot p 𝔭 a' :=
    LinearEquiv.ofBijective t_ba' ht_ba'_bij
  have hbDual_le_inv : bDual ≤ invScaleLattice p b := fun u hu ↦
    hp_bDual (Submodule.smul_mem_pointwise_smul u (p : 𝓞 K) bDual hu)
  let jMap : (↥bDual ⧸ subB) →ₗ[𝓞 K] (↥(invScaleLattice p b) ⧸ subInvB) :=
    Submodule.mapQ _ _ (Submodule.inclusion hbDual_le_inv) (fun _ hu ↦ hu)
  have hj_inj : Function.Injective jMap := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective subB z
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact (Submodule.Quotient.mk_eq_zero subInvB).mp hz
  let jTor : idealTorsion 𝔭 (M := ↥bDual ⧸ subB) →ₗ[𝓞 K] torsionQuot p 𝔭 b :=
    { toFun := fun z ↦ ⟨jMap z.1, fun r hr ↦ by rw [← map_smul, z.2 r hr, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add jMap _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul jMap _ _) }
  have hjTor_inj : Function.Injective jTor := fun z₁ z₂ h ↦
    Subtype.ext (hj_inj (congrArg Subtype.val h))
  let t : torsionQuot p 𝔭 a0t →ₗ[𝓞 K] torsionQuot p 𝔭 a' :=
    e_tor₂.toLinearMap.comp (jTor.comp e_tor₁.toLinearMap)
  have ht_inj : Function.Injective t :=
    e_tor₂.injective.comp (hjTor_inj.comp e_tor₁.injective)
  exact ⟨⟨e_tor₁⟩, ⟨e_tor₂⟩, t, ht_inj⟩

private lemma ringConj_props [Algebra.IsQuadraticExtension ℚ K] (hσ : σ ≠ 1)
    {𝔭 𝔭bar : Ideal (𝓞 K)}
    (hconj : ∀ r : 𝓞 K, r ∈ 𝔭 ↔ NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv r ∈ 𝔭bar) :
    let σO : 𝓞 K ≃+* 𝓞 K := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
    (∀ r : 𝓞 K, algebraMap (𝓞 K) K (σO r) = σ (algebraMap (𝓞 K) K r)) ∧
    (∀ s : 𝓞 K, s ∈ 𝔭bar ↔ σO s ∈ 𝔭) := by
  intro σO
  have hσO_coe (r : 𝓞 K) : algebraMap (𝓞 K) K (σO r) = σ (algebraMap (𝓞 K) K r) := by
    change (σO r : K) = σ (r : K); simp [σO]
  have hσO_inv : Function.Involutive σO := fun r ↦
    FaithfulSMul.algebraMap_injective (𝓞 K) K <| by
      rw [hσO_coe, hσO_coe, involutive_of_ne_one hσ]
  exact ⟨hσO_coe, fun s ↦ by rw [hconj (σO s), hσO_inv s]⟩

private lemma zero_qpi0_surjective [Algebra.IsQuadraticExtension ℚ K]
    {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (H : HermitianSpace K σ V) (hσ : σ ≠ 1) {W0K : Submodule K V}
    (π₀ : V →ₗ[𝓞 K] W0K) (π' : V →ₗ[𝓞 K] H.orthoCompl W0K)
    (hsplit_v : ∀ v : V, (π₀ v : V) + (π' v : V) = v)
    {p : ℕ} (hpOK_ne : algebraMap (𝓞 K) K (p : 𝓞 K) ≠ 0)
    {𝔭 𝔭bar : Ideal (𝓞 K)} (h𝔭_max : 𝔭.IsMaximal) (h𝔭bar_max : 𝔭bar.IsMaximal)
    (hne : 𝔭 ≠ 𝔭bar) (hprod : 𝔭 * 𝔭bar = Ideal.span {(p : 𝓞 K)})
    (hconj : ∀ r : 𝓞 K, r ∈ 𝔭 ↔ NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv r ∈ 𝔭bar)
    {a : Submodule (𝓞 K) V} (ha_sd : IsSelfDual H a)
    (hπ₀_inv : ∀ v ∈ a, (p : 𝓞 K) • (π₀ v).1 ∈ a) :
    let a0W := restrictLattice W0K a
    let subA0W := Submodule.comap (invScaleLattice p a0W).subtype a0W
    (∀ u ∈ invScaleLattice p a0W, ∀ w ∈ a0W,
        H.form u.1 w.1 ∈ Set.range (algebraMap (𝓞 K) K)) →
      ((↥(invScaleLattice p a0W) ⧸ subA0W) ≃ₗ[𝓞 K]
        (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)})) →
      ∀ (qπ₀ : ↥a →ₗ[𝓞 K] (↥(invScaleLattice p a0W) ⧸ subA0W)),
      (∀ v : ↥a, qπ₀ v = Submodule.Quotient.mk ⟨π₀ v.1, hπ₀_inv v.1 v.2⟩) →
      Function.Surjective qπ₀ := by
  intro a0W subA0W hdual_a0W eQuotRing qπ₀ hqπ₀_apply
  have hmk_smul (J : Ideal (𝓞 K)) (r y : 𝓞 K) :
      r • Ideal.Quotient.mk J y = Ideal.Quotient.mk J (r * y) := rfl
  let σO : 𝓞 K ≃+* 𝓞 K := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
  obtain ⟨hσO_coe, hconj'⟩ := ringConj_props hσ hconj
  let pIdeal : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  let R := LinearMap.range (eQuotRing.toLinearMap.comp qπ₀)
  let I : Ideal (𝓞 K) := R.comap (Submodule.mkQ pIdeal)
  have hp_le_I : pIdeal ≤ I := fun r hr ↦ by
    rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero pIdeal).mpr hr]
    exact zero_mem R
  have hI_le_max : ∀ {Q Q' : Ideal (𝓞 K)}, Q.IsMaximal → Q * Q' = pIdeal →
      (∀ r : 𝓞 K, r ∈ Q ↔ σO r ∈ Q') → ¬ I ≤ Q := by
    intro Q Q' hQ hQQ' hQconj hIQ
    have hπ₀_in_Q : ∀ v ∈ a, π₀ v ∈ Q • invScaleLattice p a0W := fun v hv ↦ by
      have hmemR : eQuotRing (qπ₀ ⟨v, hv⟩) ∈ R := ⟨⟨v, hv⟩, rfl⟩
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (eQuotRing (qπ₀ ⟨v, hv⟩))
      have hrI : r ∈ I := by
        rw [Submodule.mem_comap, Submodule.mkQ_apply]
        change Ideal.Quotient.mk pIdeal r ∈ R; rw [hr]; exact hmemR
      have hrQ : r ∈ Q := hIQ hrI
      obtain ⟨⟨u₀, hu₀⟩, hu₀_mk⟩ := Submodule.Quotient.mk_surjective subA0W
        (eQuotRing.symm (Ideal.Quotient.mk pIdeal 1))
      have hq_eq : qπ₀ ⟨v, hv⟩ = Submodule.Quotient.mk (r • ⟨u₀, hu₀⟩) := by
        apply eQuotRing.injective
        rw [← hr, Submodule.Quotient.mk_smul, map_smul, hu₀_mk, eQuotRing.apply_symm_apply,
          hmk_smul, mul_one]
      rw [hqπ₀_apply, Submodule.Quotient.eq] at hq_eq
      have hsub_mem : π₀ v - r • u₀ ∈ a0W := hq_eq
      have ha0W_le : a0W ≤ Q • invScaleLattice p a0W := by
        have h1 : (p : 𝓞 K) • invScaleLattice p a0W ≤ Q • invScaleLattice p a0W := by
          rw [← Submodule.ideal_span_singleton_smul]
          change pIdeal • invScaleLattice p a0W ≤ Q • invScaleLattice p a0W
          rw [← hQQ']
          exact Submodule.smul_mono_left (Ideal.mul_le_left : Q * Q' ≤ Q)
        intro u hu
        refine h1 ?_
        let u' : W0K := ⟨(algebraMap (𝓞 K) K (p : 𝓞 K))⁻¹ • u.1, Submodule.smul_mem _ _ u.2⟩
        have hu' : u' ∈ invScaleLattice p a0W := by
          change ((p : 𝓞 K) • u').1 ∈ a
          have : ((p : 𝓞 K) • u').1 = u.1 := by
            change (p : 𝓞 K) • ((algebraMap (𝓞 K) K (p : 𝓞 K))⁻¹ • u.1) = u.1
            rw [← algebraMap_smul K (p : 𝓞 K), smul_smul, mul_inv_cancel₀ hpOK_ne, one_smul]
          rw [this]; exact hu
        exact ⟨u', hu', Subtype.ext (by
          change (p : 𝓞 K) • ((algebraMap (𝓞 K) K (p : 𝓞 K))⁻¹ • u.1) = u.1
          rw [← algebraMap_smul K (p : 𝓞 K), smul_smul, mul_inv_cancel₀ hpOK_ne, one_smul])⟩
      rw [show π₀ v = (π₀ v - r • u₀) + r • u₀ by abel]
      exact add_mem (ha0W_le hsub_mem) (Submodule.smul_mem_smul hrQ hu₀)
    have hQ_le_a : ∀ u ∈ Q • invScaleLattice p a0W, u.1 ∈ a := fun u hu ↦ by
      rw [← ha_sd, mem_hermitianDual_iff]; intro v hv
      have hsum : H.form u.1 v = H.form u.1 (π₀ v).1 := by
        conv_lhs => rw [← hsplit_v v]; rw [map_add, (π' v).2 u.1 u.2, add_zero]
      rw [hsum]
      have hvQ : π₀ v ∈ Q • invScaleLattice p a0W := hπ₀_in_Q v hv
      suffices ∀ z ∈ Q • invScaleLattice p a0W, ∀ y ∈ Q • invScaleLattice p a0W,
          H.form z.1 y.1 ∈ Set.range (algebraMap (𝓞 K) K) from this u hu (π₀ v) hvQ
      intro z hz
      refine Submodule.smul_induction_on hz (fun r hr z₀ hz₀ ↦ ?_) (fun z₁ z₂ h₁ h₂ ↦ ?_)
      · intro y hy
        refine Submodule.smul_induction_on hy (fun s hs y₀ hy₀ ↦ ?_) (fun y₁ y₂ h₁ h₂ ↦ ?_)
        · have hrs : r * σO s ∈ pIdeal := hQQ' ▸ Ideal.mul_mem_mul hr ((hQconj s).mp hs)
          obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hrs
          obtain ⟨c, hc⟩ := hdual_a0W y₀ hy₀ ((p : 𝓞 K) • z₀) hz₀
          change algebraMap (𝓞 K) K c = H.form y₀.1 ((p : 𝓞 K) • z₀.1) at hc
          refine ⟨q * σO c, ?_⟩
          have hsym : H.form ((p : 𝓞 K) • z₀.1) y₀.1 = algebraMap (𝓞 K) K (σO c) := by
            rw [H.symm, ← hc, hσO_coe]
          have hz₀_form :
              H.form z₀.1 y₀.1 = algebraMap (𝓞 K) K (σO c) / algebraMap (𝓞 K) K (p : 𝓞 K) := by
            rw [eq_div_iff hpOK_ne, mul_comm, ← H.form_smul_left, algebraMap_smul]; exact hsym
          symm
          change H.form (r • z₀.1) (s • y₀.1) = algebraMap (𝓞 K) K (q * σO c)
          rw [← algebraMap_smul K r z₀.1, ← algebraMap_smul K s y₀.1, H.form_smul_left,
            H.form_smul_right, ← hσO_coe s, ← mul_assoc, ← map_mul, hq, map_mul, hz₀_form,
            mul_comm (algebraMap (𝓞 K) K (p : 𝓞 K)), mul_assoc,
            mul_div_cancel₀ _ hpOK_ne, ← map_mul]
        · obtain ⟨c₁, hc₁⟩ := h₁; obtain ⟨c₂, hc₂⟩ := h₂
          exact ⟨c₁ + c₂, by simp only [Submodule.coe_add, map_add, ← hc₁, ← hc₂]⟩
      · intro y hy
        obtain ⟨c₁, hc₁⟩ := h₁ y hy; obtain ⟨c₂, hc₂⟩ := h₂ y hy
        exact ⟨c₁ + c₂, by
          simp only [Submodule.coe_add, map_add, LinearMap.add_apply, ← hc₁, ← hc₂]⟩
    obtain ⟨⟨u₀, hu₀⟩, hu₀_mk⟩ := Submodule.Quotient.mk_surjective subA0W
      (eQuotRing.symm (Ideal.Quotient.mk pIdeal 1))
    have hQ_le_p : Q ≤ pIdeal := fun r hr ↦ by
      have hr0 : Submodule.Quotient.mk (p := subA0W) (r • ⟨u₀, hu₀⟩) = 0 := by
        rw [Submodule.Quotient.mk_eq_zero]
        exact hQ_le_a (r • u₀) (Submodule.smul_mem_smul hr hu₀)
      have h1 := congrArg eQuotRing hr0
      rw [map_zero, Submodule.Quotient.mk_smul, map_smul, hu₀_mk, eQuotRing.apply_symm_apply,
        hmk_smul, mul_one] at h1
      exact (Ideal.Quotient.eq_zero_iff_mem).mp h1
    have hQ_eq : Q = pIdeal :=
      le_antisymm hQ_le_p (hQQ' ▸ (Ideal.mul_le_left : Q * Q' ≤ Q))
    have hQ'_top : Q' = ⊤ := by
      have h1 : (Q : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
          (Q' : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
          (Q : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) * 1 := by
        rw [mul_one, ← FractionalIdeal.coeIdeal_mul, hQQ', ← hQ_eq]
      have hQ_ne : (Q : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
        rw [hQ_eq, FractionalIdeal.coeIdeal_ne_zero]
        exact fun h ↦ hpOK_ne (by
          have : (p : 𝓞 K) = 0 := Ideal.mem_bot.mp (h ▸ Ideal.subset_span rfl)
          rw [this, map_zero])
      exact FractionalIdeal.coeIdeal_injective (K := K) (by
        dsimp only; rw [FractionalIdeal.coeIdeal_top]; exact mul_left_cancel₀ hQ_ne h1)
    have h1 : (1 : 𝓞 K) ∈ Q' := hQ'_top.symm ▸ Submodule.mem_top
    have huQ : (1 : 𝓞 K) ∈ Q := (hQconj 1).mpr (by rwa [map_one])
    exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q huQ isUnit_one)
  have hI_top : I = ⊤ := by
    rcases ideal_eq_of_split_prime_le h𝔭_max h𝔭bar_max hne hprod hp_le_I with h | h | h | h
    · exact h
    · exact absurd h.le (hI_le_max h𝔭_max hprod hconj)
    · exact absurd h.le (hI_le_max h𝔭bar_max (mul_comm 𝔭 𝔭bar ▸ hprod) hconj')
    · exact absurd (h.le.trans (hprod ▸ (Ideal.mul_le_left : 𝔭 * 𝔭bar ≤ 𝔭)))
        (hI_le_max h𝔭_max hprod hconj)
  intro y
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (eQuotRing y)
  have hrI : r ∈ I := hI_top.symm ▸ Submodule.mem_top
  obtain ⟨v, hv⟩ := hrI
  exact ⟨v, eQuotRing.injective (hv.trans hr)⟩

private lemma zero_modified_selfDual [Algebra.IsQuadraticExtension ℚ K]
    {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (H : HermitianSpace K σ V) (hσ : σ ≠ 1)
    {W0K : Submodule K V} (hnd' : ∀ x : H.orthoCompl W0K,
      (∀ y : H.orthoCompl W0K, H.form x.1 y.1 = 0) → x = 0)
    (π₀ : V →ₗ[𝓞 K] W0K) (π' : V →ₗ[𝓞 K] H.orthoCompl W0K)
    (hsplit_v : ∀ v : V, (π₀ v : V) + (π' v : V) = v)
    (hform_split : ∀ u v : V, H.form u v = H.form (π₀ u).1 (π₀ v).1 + H.form (π' u).1 (π' v).1)
    {p : ℕ} (hpOK : algebraMap (𝓞 K) K (p : 𝓞 K) = algebraMap ℚ K (p : ℚ))
    (hpOK_ne : algebraMap (𝓞 K) K (p : 𝓞 K) ≠ 0)
    {𝔭 𝔭bar : Ideal (𝓞 K)} (htop_mem : (1 : 𝓞 K) ∈ 𝔭 ⊔ 𝔭bar)
    (hprod : 𝔭 * 𝔭bar = Ideal.span {(p : 𝓞 K)})
    (hconj : ∀ r : 𝓞 K, r ∈ 𝔭 ↔ NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv r ∈ 𝔭bar)
    {a : Submodule (𝓞 K) V} (ha_sd : IsSelfDual H a)
    (hπ₀_inv : ∀ v ∈ a, (p : 𝓞 K) • (π₀ v).1 ∈ a) :
    let a0W := restrictLattice W0K a
    let subA0W := Submodule.comap (invScaleLattice p a0W).subtype a0W
    let H' := H.restrict (H.orthoCompl W0K) hnd'
    let b := restrictLattice (H.orthoCompl W0K) a
    let bDual := hermitianDual H' b
    let subB := Submodule.comap bDual.subtype b
    ∀ (hπ'_mem : ∀ v ∈ a, π' v ∈ bDual),
      ((↥(invScaleLattice p a0W) ⧸ subA0W) ≃ₗ[𝓞 K]
        (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)})) →
      ∀ (qπ₀ : ↥a →ₗ[𝓞 K] (↥(invScaleLattice p a0W) ⧸ subA0W)),
      (∀ v : ↥a, qπ₀ v = Submodule.Quotient.mk ⟨π₀ v.1, hπ₀_inv v.1 v.2⟩) →
      Function.Surjective qπ₀ →
      ∀ (qπ' : ↥a →ₗ[𝓞 K] (↥bDual ⧸ subB)),
      (∀ v : ↥a, qπ' v = Submodule.Quotient.mk ⟨π' v.1, hπ'_mem v.1 v.2⟩) →
      Function.Surjective qπ' →
      ∀ (e0' : (↥(invScaleLattice p a0W) ⧸ subA0W) ≃ₗ[𝓞 K] (↥bDual ⧸ subB)),
      (∀ z : ↥a, e0' (qπ₀ z) = qπ' z) →
      ((p : 𝓞 K) • bDual ≤ b) ∧ IsSelfDual H' (𝔭 • bDual ⊔ b) := by
  intro a0W subA0W H' b bDual subB hπ'_mem eQuotRing qπ₀ hqπ₀_apply hqπ₀_surj qπ' hqπ'_apply
    hqπ'_surj e0' he0'_compat
  have hmk_smul (J : Ideal (𝓞 K)) (r y : 𝓞 K) :
      r • Ideal.Quotient.mk J y = Ideal.Quotient.mk J (r * y) := rfl
  let σO : 𝓞 K ≃+* 𝓞 K := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
  obtain ⟨hσO_coe, hconj'⟩ := ringConj_props hσ hconj
  have hb_le_bDual : b ≤ bDual := fun u hu v hv ↦
    (ha_sd.symm ▸ hu : (u : V) ∈ hermitianDual H a) v.1 hv
  let a' : Submodule (𝓞 K) (H.orthoCompl W0K) := 𝔭 • bDual ⊔ b
  have hp_bDual : (p : 𝓞 K) • bDual ≤ b := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨v, hv⟩ := hqπ'_surj (Submodule.Quotient.mk ⟨y, hy⟩)
    rw [hqπ'_apply v, Submodule.Quotient.eq] at hv
    have hsub : π' v.1 - y ∈ b := hv
    have hpv' : (p : 𝓞 K) • π' v.1 ∈ b := by
      change ((p : 𝓞 K) • π' v.1).1 ∈ a
      have h1 : (p : 𝓞 K) • (π₀ v.1).1 ∈ a := hπ₀_inv v.1 v.2
      have h2 : (p : 𝓞 K) • v.1 - (p : 𝓞 K) • (π₀ v.1).1 = ((p : 𝓞 K) • π' v.1).1 := by
        nth_rw 1 [← hsplit_v v.1]
        change (p : 𝓞 K) • ((π₀ v.1).1 + (π' v.1).1) - (p : 𝓞 K) • (π₀ v.1).1 =
          (p : 𝓞 K) • (π' v.1).1
        rw [smul_add]; abel
      rw [← h2]; exact a.sub_mem (a.smul_mem (p : 𝓞 K) v.2) h1
    have hpy : (p : 𝓞 K) • y = (p : 𝓞 K) • π' v.1 - (p : 𝓞 K) • (π' v.1 - y) := by
      rw [smul_sub]; abel
    change (p : 𝓞 K) • y ∈ b
    rw [hpy]; exact b.sub_mem hpv' (b.smul_mem (p : 𝓞 K) hsub)
  refine ⟨hp_bDual, le_antisymm ?_ ?_⟩
  · intro y hy_dual
    have hy_bDual : y ∈ bDual := fun z hz ↦
      hy_dual z ((le_sup_right : b ≤ a') hz)
    obtain ⟨v, hv_eq⟩ := hqπ'_surj (Submodule.Quotient.mk ⟨y, hy_bDual⟩)
    rw [hqπ'_apply v, Submodule.Quotient.eq] at hv_eq
    have hy_sub : π' v.1 - y ∈ b := hv_eq
    have h𝔭bar_kill : ∀ s ∈ 𝔭bar, s • qπ₀ v = 0 := fun s hs ↦ by
      rw [hqπ₀_apply v, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      change (s • (π₀ v.1)).1 ∈ a
      have hdual : (s • (π₀ v.1)).1 ∈ hermitianDual H a :=
        (mem_hermitianDual_iff H).mpr fun v' hv' ↦ by
          have horth : H.form (s • (π₀ v.1)).1 v' = H.form (s • (π₀ v.1)).1 (π₀ v').1 := by
            conv_lhs => rw [← hsplit_v v']; rw [map_add, (π' v').2 _ (s • π₀ v.1).2, add_zero]
          rw [horth]
          have h1 : H.form (s • (π₀ v.1)).1 (π₀ v').1 =
              algebraMap (𝓞 K) K s * H.form v.1 v' -
                H.form (π' v.1).1 ((σO s • π' v').1) := by
            have hsp := hform_split v.1 v'
            change H.form (s • (π₀ v.1).1) (π₀ v').1 = _
            rw [← algebraMap_smul K s (π₀ v.1).1, H.form_smul_left,
              show ((σO s • π' v').1 : V) = σO s • (π' v').1 from rfl,
              ← algebraMap_smul K (σO s) (π' v').1, H.form_smul_right, hσO_coe,
              involutive_of_ne_one hσ, hsp]
            ring
          rw [h1]
          obtain ⟨c₁, hc₁⟩ := (ha_sd.symm ▸ v.2 : v.1 ∈ hermitianDual H a) v' hv'
          have hπ'v_dual : π' v.1 ∈ hermitianDual H' a' := by
            rw [show π' v.1 = y + (π' v.1 - y) by abel]
            exact add_mem hy_dual (fun z hz ↦ by
              have h1 : z ∈ bDual :=
                sup_le (Submodule.smul_le.mpr fun r _ u hu ↦ bDual.smul_mem r hu) hb_le_bDual hz
              obtain ⟨d, hd⟩ := h1 (π' v.1 - y) hy_sub
              exact ⟨σO d, by rw [hσO_coe, hd, ← H'.symm]⟩)
          have hmem_a' : σO s • π' v' ∈ a' :=
            (le_sup_left : 𝔭 • bDual ≤ a')
              (Submodule.smul_mem_smul ((hconj' s).mp hs) (hπ'_mem v' hv'))
          obtain ⟨c₂, hc₂⟩ := hπ'v_dual (σO s • π' v') hmem_a'
          rw [HermitianSpace.restrict_form] at hc₂
          exact ⟨s * c₁ - c₂, by rw [map_sub, map_mul, hc₁, hc₂]⟩
      rw [ha_sd] at hdual; exact hdual
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (eQuotRing (qπ₀ v))
    have hr𝔭 : r ∈ 𝔭 := by
      have hmul_p : ∀ s ∈ 𝔭bar, s * r ∈ Ideal.span {(p : 𝓞 K)} := fun s hs ↦ by
        have h0 := congrArg eQuotRing (h𝔭bar_kill s hs)
        rw [map_zero, map_smul, ← hr, hmk_smul] at h0
        exact (Ideal.Quotient.eq_zero_iff_mem).mp h0
      obtain ⟨r₁, hr₁, s₁, hs₁, hrs⟩ := Submodule.mem_sup.mp htop_mem
      have hsr : s₁ * r ∈ 𝔭 :=
        (hprod ▸ (Ideal.mul_le_left : 𝔭 * 𝔭bar ≤ 𝔭)) (hmul_p s₁ hs₁)
      rw [show r = r₁ * r + s₁ * r by rw [← add_mul, hrs, one_mul]]
      exact add_mem (𝔭.mul_mem_right r hr₁) hsr
    obtain ⟨v₁, hv₁⟩ := hqπ₀_surj (eQuotRing.symm (Ideal.Quotient.mk _ 1))
    have hq₀_eq : qπ₀ v = r • qπ₀ v₁ := by
      apply eQuotRing.injective
      rw [← hr, map_smul, hv₁, eQuotRing.apply_symm_apply, hmk_smul, mul_one]
    have hq'_eq : qπ' v = r • qπ' v₁ := by
      have := congrArg e0' hq₀_eq
      rw [map_smul, he0'_compat v, he0'_compat v₁] at this; exact this
    rw [hqπ'_apply v, hqπ'_apply v₁, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.eq] at hq'_eq
    have hsub : π' v.1 - r • π' v₁.1 ∈ b := hq'_eq
    rw [show y = r • π' v₁.1 + ((π' v.1 - r • π' v₁.1) - (π' v.1 - y)) by abel]
    exact Submodule.add_mem_sup (Submodule.smul_mem_smul hr𝔭 (hπ'_mem v₁.1 v₁.2))
      (b.sub_mem hsub hy_sub)
  · refine sup_le ?_ (fun y hy z hz ↦ ?_)
    · rw [Submodule.smul_le]; intro r hr u hu
      rw [mem_hermitianDual_iff]; intro z hz
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add]
      obtain ⟨d₂, hd₂⟩ := (bDual.smul_mem r hu) z₂ hz₂
      have hz₁_mem : H'.form (r • u) z₁ ∈ Set.range (algebraMap (𝓞 K) K) := by
        refine Submodule.smul_induction_on hz₁ (fun s hs w hw ↦ ?_) (fun w₁ w₂ h₁ h₂ ↦ ?_)
        · have hrs : r * σO s ∈ Ideal.span {(p : 𝓞 K)} :=
            hprod ▸ Ideal.mul_mem_mul hr ((hconj s).mp hs)
          obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hrs
          have hpw_mem : (p : 𝓞 K) • w ∈ b :=
            hp_bDual (Submodule.smul_mem_pointwise_smul w (p : 𝓞 K) bDual hw)
          obtain ⟨c, hc⟩ := hu ((p : 𝓞 K) • w) hpw_mem
          refine ⟨q * c, ?_⟩
          have hpw : H'.form u ((p : 𝓞 K) • w) =
              algebraMap (𝓞 K) K (p : 𝓞 K) * H'.form u w := by
            rw [← algebraMap_smul K (p : 𝓞 K) w, H'.form_smul_right, hpOK, σ.commutes, ← hpOK]
          have huw : H'.form u w = algebraMap (𝓞 K) K c / algebraMap (𝓞 K) K (p : 𝓞 K) := by
            rw [eq_div_iff hpOK_ne, mul_comm, ← hpw, hc]
          symm
          rw [← algebraMap_smul K r u, ← algebraMap_smul K s w, H'.form_smul_left,
            H'.form_smul_right, ← hσO_coe s, ← mul_assoc, ← map_mul, hq, map_mul, huw,
            mul_comm (algebraMap (𝓞 K) K (p : 𝓞 K)), mul_assoc,
            mul_div_cancel₀ _ hpOK_ne, ← map_mul]
        · obtain ⟨c₁, hc₁⟩ := h₁; obtain ⟨c₂, hc₂⟩ := h₂
          exact ⟨c₁ + c₂, by rw [map_add, hc₁, hc₂, map_add]⟩
      obtain ⟨d₁, hd₁⟩ := hz₁_mem
      exact ⟨d₁ + d₂, by rw [map_add, hd₁, hd₂]⟩
    · have hz_bDual : z ∈ bDual :=
        sup_le (Submodule.smul_le.mpr fun r _ u hu ↦ bDual.smul_mem r hu) hb_le_bDual hz
      obtain ⟨d, hd⟩ := hz_bDual y hy
      exact ⟨σO d, by rw [hσO_coe, hd, ← H'.symm]⟩

/-- **Split-prime $0$-type lattice correspondence**: For a split prime
$(p) = \mathfrak{p}\bar{\mathfrak{p}}$ with $\sigma(\mathfrak{p}) = \bar{\mathfrak{p}}$,
$|\mathcal{O}_K / \mathfrak{p}| = |\mathcal{O}_K / \bar{\mathfrak{p}}| = p$, and a rank-one
norm-$p$ embedding $x : W_0 \to_K W$ mapping a self-dual lattice $\mathfrak{a}_0$ into a self-dual
lattice $\mathfrak{a}$ with $\tilde{\mathfrak{a}}_0 = x(\mathfrak{a}_0)$ for
$\tilde{\mathfrak{a}}_0 = \mathfrak{a} \cap x(W_0)$, $b = \mathfrak{a} \cap W'$
($W' = x(W_0)^\perp$), and $\mathfrak{a}' = \mathfrak{p} \cdot b^\vee + b$:
1. $\mathfrak{a}'$ is self-dual with respect to $H|_{W'}$,
2. $\tilde{\mathfrak{a}}_0 \oplus b \le \tilde{\mathfrak{a}}_0 \oplus \mathfrak{a}'$ with quotient
   cardinality $p$,
3. $\tilde{\mathfrak{a}}_0 \oplus b \le \mathfrak{a}$ with quotient cardinality $p^2$,
4. there are canonical $\mathcal{O}_K$-linear isomorphisms
   $(p^{-1}\tilde{\mathfrak{a}}_0 / \tilde{\mathfrak{a}}_0)[\mathfrak{p}] \simeq_{\mathcal{O}_K}
    (b^\vee / b)[\mathfrak{p}]$ and
   $(p^{-1} b / b)[\mathfrak{p}] \simeq_{\mathcal{O}_K}
    (p^{-1}\mathfrak{a}' / \mathfrak{a}')[\mathfrak{p}]$, composing with the natural inclusion
   $(b^\vee / b)[\mathfrak{p}] \hookrightarrow (p^{-1} b / b)[\mathfrak{p}]$ to an
   $\mathcal{O}_K$-linear injection
   $(p^{-1}\tilde{\mathfrak{a}}_0 / \tilde{\mathfrak{a}}_0)[\mathfrak{p}] \hookrightarrow
    (p^{-1}\mathfrak{a}' / \mathfrak{a}')[\mathfrak{p}]$. -/
theorem lattice_zero_decomposition [Algebra.IsQuadraticExtension ℚ K]
    {V₀ V : Type*} [AddCommGroup V₀] [Module K V₀] [Module (𝓞 K) V₀] [IsScalarTower (𝓞 K) K V₀]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (H₀ : HermitianSpace K σ V₀) (H : HermitianSpace K σ V) (hσ : σ ≠ 1)
    {p : ℕ} (hp : p.Prime) {𝔭 𝔭bar : Ideal (𝓞 K)}
    (h𝔭_max : 𝔭.IsMaximal) (h𝔭bar_max : 𝔭bar.IsMaximal) (hne : 𝔭 ≠ 𝔭bar)
    (hprod : 𝔭 * 𝔭bar = Ideal.span {(p : 𝓞 K)})
    (hnorm𝔭 : Ideal.absNorm 𝔭 = p) (hnorm𝔭bar : Ideal.absNorm 𝔭bar = p)
    (hconj : ∀ r : 𝓞 K, r ∈ 𝔭 ↔ NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv r ∈ 𝔭bar)
    {a₀ : Submodule (𝓞 K) V₀} (ha₀_sd : IsSelfDual H₀ a₀)
    (ha₀_ne : ∃ w ∈ a₀, w ≠ 0)
    (hspan₀ : ∀ w₁ w₂ : V₀, w₁ ≠ 0 → ∃ c : K, w₂ = c • w₁)
    {a : Submodule (𝓞 K) V} (ha_sd : IsSelfDual H a)
    (x : V₀ →ₗ[K] V) (hx_map : ∀ w ∈ a₀, x w ∈ a)
    (hx_norm : ∀ w w' : V₀, H.form (x w) (x w') = algebraMap ℚ K (p : ℚ) * H₀.form w w')
    (hzero : a ⊓ (LinearMap.range x).restrictScalars (𝓞 K) =
      Submodule.map (x.restrictScalars (𝓞 K)) a₀) :
    let W0K : Submodule K V := LinearMap.range x
    let W'K : Submodule K V := H.orthoCompl W0K
    have hcompl : IsCompl W0K W'K := by
      obtain ⟨w₀, _, hw₀_ne⟩ := ha₀_ne
      have hw₀_form : H₀.form w₀ w₀ ≠ 0 := fun h0 ↦ hw₀_ne <| H₀.nondegenerate w₀ fun u ↦ by
        obtain ⟨c, rfl⟩ := hspan₀ w₀ u hw₀_ne; rw [H₀.form_smul_right, h0, mul_zero]
      have hW0_eq : W0K = Submodule.span K {x w₀} := by
        ext v; simp only [W0K, LinearMap.mem_range, Submodule.mem_span_singleton]
        refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨c • w₀, by rw [map_smul, hc]⟩⟩
        obtain ⟨c, rfl⟩ := hspan₀ w₀ u hw₀_ne; exact ⟨c, by rw [← hu, map_smul]⟩
      have hx0 : H.form (x w₀) (x w₀) ≠ 0 := by
        rw [hx_norm]; exact mul_ne_zero
          ((map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr (Nat.cast_ne_zero.mpr hp.ne_zero))
          hw₀_form
      rw [show W'K = H.orthoCompl W0K from rfl, hW0_eq]
      exact H.isCompl_span_singleton_orthoCompl hx0
    let H' := H.restrict W'K (H.nondegenerate_orthoCompl hcompl)
    let b : Submodule (𝓞 K) W'K := restrictLattice W'K a
    let bDual : Submodule (𝓞 K) W'K := hermitianDual H' b
    let a' : Submodule (𝓞 K) W'K := 𝔭 • bDual ⊔ b
    let a0t : Submodule (𝓞 K) V := a ⊓ W0K.restrictScalars (𝓞 K)
    let incW' : W'K →ₗ[𝓞 K] V := W'K.subtype.restrictScalars (𝓞 K)
    let bV : Submodule (𝓞 K) V := Submodule.map incW' b
    let a'V : Submodule (𝓞 K) V := Submodule.map incW' a'
    IsSelfDual H' a' ∧
    a0t ⊔ bV ≤ a0t ⊔ a'V ∧
    Nat.card (↥(a0t ⊔ a'V) ⧸ Submodule.comap (a0t ⊔ a'V).subtype (a0t ⊔ bV)) = p ∧
    a0t ⊔ bV ≤ a ∧
    Nat.card (↥a ⧸ Submodule.comap a.subtype (a0t ⊔ bV)) = p ^ 2 ∧
    Nonempty (torsionQuot p 𝔭 a0t ≃ₗ[𝓞 K]
      idealTorsion 𝔭 (M := ↥bDual ⧸ Submodule.comap bDual.subtype b)) ∧
    Nonempty (torsionQuot p 𝔭 b ≃ₗ[𝓞 K] torsionQuot p 𝔭 a') ∧
    ∃ t : torsionQuot p 𝔭 a0t →ₗ[𝓞 K] torsionQuot p 𝔭 a', Function.Injective t := by
  intro W0K W'K hcompl H' b bDual a' a0t incW' bV a'V
  have hzero' : a0t = Submodule.map (x.restrictScalars (𝓞 K)) a₀ := hzero
  have hmk_smul (J : Ideal (𝓞 K)) (r y : 𝓞 K) :
      r • Ideal.Quotient.mk J y = Ideal.Quotient.mk J (r * y) := rfl
  let H0t := H.restrict W0K (H.nondegenerate_of_isCompl_orthoCompl hcompl)
  let σO : 𝓞 K ≃+* 𝓞 K := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
  obtain ⟨hσO_coe, hconj'⟩ := ringConj_props hσ hconj
  have hpK : algebraMap ℚ K (p : ℚ) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hpOK : algebraMap (𝓞 K) K (p : 𝓞 K) = algebraMap ℚ K (p : ℚ) := by simp
  have hpOK_ne : algebraMap (𝓞 K) K (p : 𝓞 K) ≠ 0 := hpOK.symm ▸ hpK
  have hcop : 𝔭 ⊔ 𝔭bar = ⊤ := h𝔭_max.coprime_of_ne h𝔭bar_max hne
  have htop_mem : (1 : 𝓞 K) ∈ 𝔭 ⊔ 𝔭bar := hcop.symm ▸ Submodule.mem_top
  have hx_inj : Function.Injective x := fun w₁ w₂ hw ↦ sub_eq_zero.mp <|
    H₀.nondegenerate (w₁ - w₂) fun u ↦ by
      have h0 : H.form (x (w₁ - w₂)) (x u) = 0 := by rw [map_sub, hw, sub_self, H.form_zero_left]
      rw [hx_norm] at h0; exact (mul_eq_zero.mp h0).resolve_left hpK
  let eSplit : (↥W0K × ↥W'K) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl W0K W'K hcompl
  let π₀ : V →ₗ[𝓞 K] W0K :=
    ((LinearMap.fst K W0K W'K).comp eSplit.symm.toLinearMap).restrictScalars (𝓞 K)
  let π' : V →ₗ[𝓞 K] W'K :=
    ((LinearMap.snd K W0K W'K).comp eSplit.symm.toLinearMap).restrictScalars (𝓞 K)
  have hsplit_v (v : V) : (π₀ v : V) + (π' v : V) = v := by
    simpa [π₀, π', eSplit] using eSplit.apply_symm_apply v
  have hπ₀_W0 (v : W0K) : π₀ v.1 = v := by
    have h : eSplit (v, 0) = v.1 := by simp [eSplit]
    simpa [π₀] using (congrArg (fun z ↦ (eSplit.symm z).1) h).symm
  have hπ'_W' (v : W'K) : π' v.1 = v := by
    have h : eSplit (0, v) = v.1 := by simp [eSplit]
    simpa [π'] using (congrArg (fun z ↦ (eSplit.symm z).2) h).symm
  have hπ₀_W' (v : W'K) : π₀ v.1 = 0 := by
    have h : eSplit (0, v) = v.1 := by simp [eSplit]
    simpa [π₀] using (congrArg (fun z ↦ (eSplit.symm z).1) h).symm
  have hπ'_W0 (v : W0K) : π' v.1 = 0 := by
    have h : eSplit (v, 0) = v.1 := by simp [eSplit]
    simpa [π'] using (congrArg (fun z ↦ (eSplit.symm z).2) h).symm
  have hform_split (u v : V) :
      H.form u v = H.form (π₀ u).1 (π₀ v).1 + H.form (π' u).1 (π' v).1 := by
    conv_lhs => rw [← hsplit_v u, ← hsplit_v v]
    rw [map_add (H.form _), map_add H.form, LinearMap.add_apply, LinearMap.add_apply,
      (π' v).2 (π₀ u).1 (π₀ u).2, (H.mem_orthoCompl_iff_left).mp (π' u).2 (π₀ v).1 (π₀ v).2,
      add_zero, zero_add]
  let a0W : Submodule (𝓞 K) W0K := restrictLattice W0K a
  have ha0W_dual : hermitianDual H0t a0W = invScaleLattice p a0W := by
    ext ⟨v, hvW⟩; obtain ⟨w, rfl⟩ := hvW
    simp only [mem_hermitianDual_iff, mem_invScaleLattice_iff]
    constructor
    · intro hdual; change (p : 𝓞 K) • x w ∈ a
      have hpw : (p : 𝓞 K) • w ∈ a₀ := by
        rw [← ha₀_sd, mem_hermitianDual_iff]; intro u hu
        have hmem := hdual ⟨x u, ⟨u, rfl⟩⟩ (hx_map u hu)
        change H.form (x w) (x u) ∈ Set.range (algebraMap (𝓞 K) K) at hmem
        rwa [hx_norm w u, ← hpOK, ← H₀.form_smul_left, algebraMap_smul] at hmem
      have := hx_map ((p : 𝓞 K) • w) hpw
      rwa [← algebraMap_smul K (p : 𝓞 K) w, map_smul, algebraMap_smul] at this
    · intro hpv ⟨u, huW⟩ hua
      have hu_a0t : u ∈ a0t := ⟨hua, huW⟩
      rw [hzero'] at hu_a0t
      obtain ⟨w', hw', rfl⟩ := hu_a0t
      have hp_a0t : (p : 𝓞 K) • x w ∈ a0t := ⟨hpv, ⟨(p : 𝓞 K) • w, by
        rw [← algebraMap_smul K (p : 𝓞 K) w, map_smul, algebraMap_smul]⟩⟩
      rw [hzero'] at hp_a0t
      obtain ⟨w₁, hw₁, hw₁eq⟩ := hp_a0t
      have hpw_mem : (p : 𝓞 K) • w ∈ a₀ := by
        suffices w₁ = (p : 𝓞 K) • w from this ▸ hw₁
        apply hx_inj
        rw [← algebraMap_smul K (p : 𝓞 K) w, map_smul, algebraMap_smul]
        exact hw₁eq
      have hform := (ha₀_sd.symm ▸ hpw_mem : (p : 𝓞 K) • w ∈ hermitianDual H₀ a₀) w' hw'
      rw [HermitianSpace.restrict_form]
      rwa [← algebraMap_smul K (p : 𝓞 K) w, H₀.form_smul_left, hpOK, ← hx_norm w w'] at hform
  have hb_le_bDual : b ≤ bDual := fun u hu v hv ↦
    (ha_sd.symm ▸ hu : (u : V) ∈ hermitianDual H a) v.1 hv
  have ha0b_le_a : a0t ⊔ bV ≤ a := sup_le inf_le_left (by rintro _ ⟨u, hu, rfl⟩; exact hu)
  have hπ₀_mem : ∀ v ∈ a, π₀ v ∈ hermitianDual H0t a0W := fun v hv u hu ↦ by
    have hsum : H.form v u.1 = H.form (π₀ v).1 u.1 := by
      conv_lhs => rw [← hsplit_v v]
      rw [map_add, LinearMap.add_apply, (H.mem_orthoCompl_iff_left).mp (π' v).2 u.1 u.2, add_zero]
    rw [HermitianSpace.restrict_form, ← hsum]
    exact (ha_sd.symm ▸ hv : v ∈ hermitianDual H a) u.1 hu
  have hπ₀_inv (v : V) (hv : v ∈ a) : (p : 𝓞 K) • (π₀ v).1 ∈ a := by
    have h0 := hπ₀_mem v hv; rw [ha0W_dual] at h0; exact h0
  have hπ'_mem : ∀ v ∈ a, π' v ∈ bDual := fun v hv u hu ↦ by
    have hsum : H.form v u.1 = H.form (π' v).1 u.1 := by
      conv_lhs => rw [← hsplit_v v]
      rw [map_add, LinearMap.add_apply, u.2 (π₀ v).1 (π₀ v).2, zero_add]
    rw [HermitianSpace.restrict_form, ← hsum]
    exact (ha_sd.symm ▸ hv : v ∈ hermitianDual H a) u.1 hu
  -- Scaling isomorphism `p⁻¹ a0W / a0W ≃ a₀ / p a₀ ≃ 𝓞 K / (p)`.
  let xW : V₀ →ₗ[𝓞 K] W0K :=
    { toFun := fun w ↦ ⟨x w, ⟨w, rfl⟩⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext (map_add x w₁ w₂)
      map_smul' := fun r w ↦ Subtype.ext (by
        change x (r • w) = r • x w; rw [← algebraMap_smul K r w, map_smul, algebraMap_smul]) }
  have hmul_p_a0W : ∀ u ∈ invScaleLattice p a0W, ∃ w ∈ a₀, (p : 𝓞 K) • u = xW w := fun u hu ↦ by
    have hmem : ((p : 𝓞 K) • u).1 ∈ a0t := ⟨hu, ((p : 𝓞 K) • u).2⟩
    rw [hzero'] at hmem; obtain ⟨w, hw, hwu⟩ := hmem
    exact ⟨w, hw, Subtype.ext hwu.symm⟩
  obtain ⟨toA0, htoA0_spec⟩ : ∃ f : ↥(invScaleLattice p a0W) →ₗ[𝓞 K] ↥a₀,
      ∀ u, x (f u).1 = (p : 𝓞 K) • u.1.1 :=
    ⟨{ toFun := fun u ↦ ⟨(hmul_p_a0W u.1 u.2).choose, (hmul_p_a0W u.1 u.2).choose_spec.1⟩
       map_add' := fun u₁ u₂ ↦ Subtype.ext <| hx_inj <| by
         have h1 : (p : 𝓞 K) • u₁.1.1 = x (hmul_p_a0W u₁.1 u₁.2).choose :=
           congrArg Subtype.val (hmul_p_a0W u₁.1 u₁.2).choose_spec.2
         have h2 : (p : 𝓞 K) • u₂.1.1 = x (hmul_p_a0W u₂.1 u₂.2).choose :=
           congrArg Subtype.val (hmul_p_a0W u₂.1 u₂.2).choose_spec.2
         have h12 : (p : 𝓞 K) • (u₁ + u₂).1.1 = x (hmul_p_a0W (u₁ + u₂).1 (u₁ + u₂).2).choose :=
           congrArg Subtype.val (hmul_p_a0W (u₁ + u₂).1 (u₁ + u₂).2).choose_spec.2
         change x (hmul_p_a0W (u₁ + u₂).1 (u₁ + u₂).2).choose =
           x ((hmul_p_a0W u₁.1 u₁.2).choose + (hmul_p_a0W u₂.1 u₂.2).choose)
         rw [map_add, ← h1, ← h2, ← h12]; exact smul_add (p : 𝓞 K) u₁.1.1 u₂.1.1
       map_smul' := fun r u ↦ Subtype.ext <| hx_inj <| by
         have h1 : (p : 𝓞 K) • u.1.1 = x (hmul_p_a0W u.1 u.2).choose :=
           congrArg Subtype.val (hmul_p_a0W u.1 u.2).choose_spec.2
         have hr : (p : 𝓞 K) • (r • u).1.1 = x (hmul_p_a0W (r • u).1 (r • u).2).choose :=
           congrArg Subtype.val (hmul_p_a0W (r • u).1 (r • u).2).choose_spec.2
         change x (hmul_p_a0W (r • u).1 (r • u).2).choose =
           x (r • (hmul_p_a0W u.1 u.2).choose)
         rw [← algebraMap_smul K r (hmul_p_a0W u.1 u.2).choose, map_smul, algebraMap_smul,
           ← h1, ← hr]
         exact smul_comm (p : 𝓞 K) r u.1.1 },
     fun u ↦ (congrArg Subtype.val (hmul_p_a0W u.1 u.2).choose_spec.2).symm⟩
  have htoA0_bij : Function.Bijective toA0 := by
    refine ⟨fun u₁ u₂ h ↦ Subtype.ext <| Subtype.ext ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · have hval : (p : 𝓞 K) • u₁.1.1 = (p : 𝓞 K) • u₂.1.1 := by
        rw [← htoA0_spec u₁, ← htoA0_spec u₂, h]
      rw [← algebraMap_smul K (p : 𝓞 K) u₁.1.1, ← algebraMap_smul K (p : 𝓞 K) u₂.1.1] at hval
      exact smul_right_injective V hpOK_ne hval
    · let u : W0K := ⟨(algebraMap (𝓞 K) K (p : 𝓞 K))⁻¹ • x w,
        ⟨(algebraMap (𝓞 K) K (p : 𝓞 K))⁻¹ • w, by rw [map_smul]⟩⟩
      have hu : u ∈ invScaleLattice p a0W := by
        change ((p : 𝓞 K) • u).1 ∈ a
        have hpu : ((p : 𝓞 K) • u).1 = x w := by
          change (p : 𝓞 K) • ((algebraMap (𝓞 K) K (p : 𝓞 K))⁻¹ • x w) = x w
          rw [← algebraMap_smul K (p : 𝓞 K), smul_smul, mul_inv_cancel₀ hpOK_ne, one_smul]
        rw [hpu]; exact hx_map w hw
      refine ⟨⟨u, hu⟩, Subtype.ext <| hx_inj ?_⟩
      rw [htoA0_spec ⟨u, hu⟩]
      change (p : 𝓞 K) • ((algebraMap (𝓞 K) K (p : 𝓞 K))⁻¹ • x w) = x w
      rw [← algebraMap_smul K (p : 𝓞 K), smul_smul, mul_inv_cancel₀ hpOK_ne, one_smul]
  obtain ⟨eToA0, heToA0_spec⟩ : ∃ e : ↥(invScaleLattice p a0W) ≃ₗ[𝓞 K] ↥a₀,
      ∀ u, x (e u).1 = (p : 𝓞 K) • u.1.1 :=
    ⟨LinearEquiv.ofBijective toA0 htoA0_bij, htoA0_spec⟩
  have heToA0_map : Submodule.map (eToA0 : ↥(invScaleLattice p a0W) →ₗ[𝓞 K] ↥a₀)
      (Submodule.comap (invScaleLattice p a0W).subtype a0W) =
      Submodule.comap a₀.subtype ((p : 𝓞 K) • a₀) := by
    ext ⟨w, hw⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨u, hu⟩, hua, huw⟩
      have hxw : x w = (p : 𝓞 K) • u.1 :=
        (congrArg (fun z : ↥a₀ ↦ x z.1) huw).symm.trans (heToA0_spec ⟨u, hu⟩)
      have hua0t : u.1 ∈ a0t := ⟨hua, u.2⟩
      rw [hzero'] at hua0t; obtain ⟨w', hw', hw'u⟩ := hua0t
      have hw_eq : w = (p : 𝓞 K) • w' := hx_inj <| by
        rw [hxw, ← hw'u]; change (p : 𝓞 K) • x w' = x ((p : 𝓞 K) • w')
        rw [← algebraMap_smul K (p : 𝓞 K) w', map_smul, algebraMap_smul]
      rw [hw_eq]; exact Submodule.smul_mem_pointwise_smul w' (p : 𝓞 K) a₀ hw'
    · intro hwp
      obtain ⟨w', hw', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists w (p : 𝓞 K) a₀).mp hwp
      have hxw'_mem : xW w' ∈ invScaleLattice p a0W := a.smul_mem (p : 𝓞 K) (hx_map w' hw')
      refine ⟨⟨xW w', hxw'_mem⟩, hx_map w' hw', Subtype.ext <| hx_inj ?_⟩
      change x (eToA0 ⟨xW w', hxw'_mem⟩).1 = x ((p : 𝓞 K) • w')
      rw [heToA0_spec ⟨xW w', hxw'_mem⟩]
      change (p : 𝓞 K) • x w' = x ((p : 𝓞 K) • w')
      rw [← algebraMap_smul K (p : 𝓞 K) w', map_smul, algebraMap_smul]
  let subA0W : Submodule (𝓞 K) ↥(invScaleLattice p a0W) :=
    Submodule.comap (invScaleLattice p a0W).subtype a0W
  let subPA0 : Submodule (𝓞 K) ↥a₀ := Submodule.comap a₀.subtype ((p : 𝓞 K) • a₀)
  obtain ⟨eQuotA0, heQuotA0_mk⟩ :
      ∃ e : (↥(invScaleLattice p a0W) ⧸ subA0W) ≃ₗ[𝓞 K] (↥a₀ ⧸ subPA0),
        ∀ u, e (Submodule.Quotient.mk u) = Submodule.Quotient.mk (eToA0 u) :=
    ⟨Submodule.Quotient.equiv _ _ eToA0 heToA0_map, fun _ ↦ rfl⟩
  obtain ⟨⟨eA0Ring⟩, hcardp, _, _⟩ :=
    card_quot_rankOne_split H₀ hp h𝔭_max h𝔭bar_max hne hprod hnorm𝔭 hnorm𝔭bar ha₀_sd ha₀_ne hspan₀
  obtain ⟨eQuotRing, heQuotRing_def⟩ :
      ∃ e : (↥(invScaleLattice p a0W) ⧸ subA0W) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}),
        ∀ z, e z = eA0Ring (eQuotA0 z) :=
    ⟨eQuotA0.trans eA0Ring, fun _ ↦ rfl⟩
  -- Step 3: Prove `π₀ : a → invScaleLattice p a0W ⧸ a0W` is surjective with kernel `a0t ⊔ bV`.
  obtain ⟨qπ₀, hqπ₀_apply⟩ :
      ∃ f : ↥a →ₗ[𝓞 K] (↥(invScaleLattice p a0W) ⧸ subA0W),
        ∀ v : ↥a, f v = Submodule.Quotient.mk ⟨π₀ v.1, hπ₀_inv v.1 v.2⟩ :=
    ⟨(Submodule.mkQ subA0W).comp
      ({ toFun := fun v ↦ ⟨π₀ v.1, hπ₀_inv v.1 v.2⟩
         map_add' := fun v₁ v₂ ↦ Subtype.ext (map_add π₀ v₁.1 v₂.1)
         map_smul' := fun r v ↦ Subtype.ext (map_smul π₀ r v.1) } :
        ↥a →ₗ[𝓞 K] ↥(invScaleLattice p a0W)), fun _ ↦ rfl⟩
  have hqπ₀_ker : LinearMap.ker qπ₀ = Submodule.comap a.subtype (a0t ⊔ bV) := by
    ext ⟨v, hv⟩
    rw [LinearMap.mem_ker, hqπ₀_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.coe_subtype]
    change (π₀ v).1 ∈ a ↔ v ∈ a0t ⊔ bV
    constructor
    · intro h0
      have hv' : (π' v).1 ∈ a := by
        have hsub := a.sub_mem hv h0
        nth_rw 1 [← hsplit_v v] at hsub
        rwa [add_sub_cancel_left] at hsub
      rw [← hsplit_v v]
      exact Submodule.add_mem_sup ⟨h0, (π₀ v).2⟩ ⟨π' v, hv', rfl⟩
    · intro hmem
      obtain ⟨v₀, hv₀, v', hv', hsum⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨u, hu, rfl⟩ := hv'
      have hπ₀_eq : π₀ v = ⟨v₀, hv₀.2⟩ := by
        rw [← hsum, map_add, hπ₀_W0 ⟨v₀, hv₀.2⟩]
        change ⟨v₀, hv₀.2⟩ + π₀ u.1 = ⟨v₀, hv₀.2⟩
        rw [hπ₀_W' u, add_zero]
      rw [hπ₀_eq]; exact hv₀.1
  have hqπ₀_surj : Function.Surjective qπ₀ :=
    zero_qpi0_surjective H hσ π₀ π' hsplit_v hpOK_ne h𝔭_max h𝔭bar_max hne hprod hconj ha_sd
      hπ₀_inv
      (fun u hu w hw ↦ by
        have hu' : u ∈ hermitianDual H0t a0W := ha0W_dual.symm ▸ hu
        exact hu' w hw)
      eQuotRing qπ₀ hqπ₀_apply
  -- Step 4: Prove `π' : a → bDual ⧸ b` is surjective with kernel `a0t ⊔ bV`.
  let subB : Submodule (𝓞 K) ↥bDual := Submodule.comap bDual.subtype b
  obtain ⟨qπ', hqπ'_apply⟩ :
      ∃ f : ↥a →ₗ[𝓞 K] (↥bDual ⧸ subB),
        ∀ v : ↥a, f v = Submodule.Quotient.mk ⟨π' v.1, hπ'_mem v.1 v.2⟩ :=
    ⟨(Submodule.mkQ subB).comp
      ({ toFun := fun v ↦ ⟨π' v.1, hπ'_mem v.1 v.2⟩
         map_add' := fun v₁ v₂ ↦ Subtype.ext (map_add π' v₁.1 v₂.1)
         map_smul' := fun r v ↦ Subtype.ext (map_smul π' r v.1) } :
        ↥a →ₗ[𝓞 K] ↥bDual), fun _ ↦ rfl⟩
  have hqπ'_ker : LinearMap.ker qπ' = Submodule.comap a.subtype (a0t ⊔ bV) := by
    ext ⟨v, hv⟩
    rw [LinearMap.mem_ker, hqπ'_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.coe_subtype]
    change (π' v).1 ∈ a ↔ v ∈ a0t ⊔ bV
    constructor
    · intro h'
      have hv0 : (π₀ v).1 ∈ a := by
        have hsub := a.sub_mem hv h'
        nth_rw 1 [← hsplit_v v] at hsub
        rwa [add_sub_cancel_right] at hsub
      rw [← hsplit_v v]; exact Submodule.add_mem_sup ⟨hv0, (π₀ v).2⟩ ⟨π' v, h', rfl⟩
    · intro hmem
      obtain ⟨v₀, hv₀, v', hv', hsum⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨u, hu, rfl⟩ := hv'
      have hπ'_eq : π' v = u := by
        rw [← hsum, map_add, hπ'_W0 ⟨v₀, hv₀.2⟩]
        change 0 + π' u.1 = u
        rw [hπ'_W' u, zero_add]
      rw [hπ'_eq]; exact hu
  have hqπ'_surj : Function.Surjective qπ' := by
    obtain ⟨v₀, hv₀_eq⟩ := hqπ₀_surj (eQuotRing.symm (Ideal.Quotient.mk _ 1))
    let u₀ : ↥(invScaleLattice p a0W) := ⟨π₀ v₀.1, hπ₀_inv v₀.1 v₀.2⟩
    let w₀ : ↥a₀ := eToA0 u₀
    have hw₀_eq : (p : 𝓞 K) • (π₀ v₀.1).1 = x w₀.1 := (heToA0_spec u₀).symm
    -- Show `J₀ := {r ∈ 𝓞 K | ∃ w ∈ a₀, r = h₀(w, w₀)}` is coprime to `(p)`.
    let J₀ : Ideal (𝓞 K) :=
      { carrier := {r : 𝓞 K | ∃ w ∈ a₀, algebraMap (𝓞 K) K r = H₀.form w w₀.1}
        zero_mem' := ⟨0, a₀.zero_mem, by rw [map_zero, H₀.form_zero_left]⟩
        add_mem' := fun {r₁ r₂} ⟨w₁, hw₁, h1⟩ ⟨w₂, hw₂, h2⟩ ↦
          ⟨w₁ + w₂, a₀.add_mem hw₁ hw₂, by rw [map_add, h1, h2, map_add, LinearMap.add_apply]⟩
        smul_mem' := fun c {r} ⟨w, hw, h⟩ ↦
          ⟨c • w, a₀.smul_mem c hw, by
            change algebraMap (𝓞 K) K (c * r) = _
            rw [map_mul, h, ← algebraMap_smul K c w, H₀.form_smul_left]⟩ }
    have hJ₀_sup : J₀ ⊔ Ideal.span {(p : 𝓞 K)} = ⊤ := by
      have hnot_le : ∀ {Q Q' : Ideal (𝓞 K)}, Q.IsMaximal → Q * Q' = Ideal.span {(p : 𝓞 K)} →
          (∀ r : 𝓞 K, r ∈ Q ↔ σO r ∈ Q') → ¬ J₀ ≤ Q := fun {Q Q'} hQ hQQ' hQconj hle ↦ by
        have hQ_kill : ∀ r ∈ Q, r • w₀.1 ∈ (p : 𝓞 K) • a₀ := fun r hr ↦ by
          let z : V₀ := (algebraMap (𝓞 K) K (p : 𝓞 K))⁻¹ • (r • w₀.1)
          have hz : z ∈ a₀ := by
            rw [← ha₀_sd, mem_hermitianDual_iff]; intro w hw
            obtain ⟨c, hc⟩ := (ha₀_sd.symm ▸ hw : w ∈ hermitianDual H₀ a₀) w₀.1 w₀.2
            have hσcQ' : σO c ∈ Q' := (hQconj c).mp (hle ⟨w, hw, hc⟩)
            obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hQQ' ▸ Ideal.mul_mem_mul hr hσcQ')
            refine ⟨q, ?_⟩
            have hsym : H₀.form w₀.1 w = algebraMap (𝓞 K) K (σO c) := by
              rw [H₀.symm, ← hc, hσO_coe]
            change algebraMap (𝓞 K) K q =
              H₀.form ((algebraMap (𝓞 K) K (p : 𝓞 K))⁻¹ • (r • w₀.1)) w
            rw [H₀.form_smul_left, ← algebraMap_smul K r w₀.1, H₀.form_smul_left, hsym,
              ← map_mul, hq, map_mul, inv_mul_cancel_left₀ hpOK_ne]
          refine ⟨z, hz, ?_⟩
          change (p : 𝓞 K) • ((algebraMap (𝓞 K) K (p : 𝓞 K))⁻¹ • (r • w₀.1)) = r • w₀.1
          rw [← algebraMap_smul K (p : 𝓞 K), smul_smul, mul_inv_cancel₀ hpOK_ne, one_smul]
        have hQ_le_p : Q ≤ Ideal.span {(p : 𝓞 K)} := fun r hr ↦ by
          have h0 : Submodule.Quotient.mk (p := subPA0) (r • w₀) = 0 :=
            (Submodule.Quotient.mk_eq_zero subPA0).mpr (hQ_kill r hr)
          have h1 := congrArg eA0Ring h0
          have hw₀_mk : eA0Ring (Submodule.Quotient.mk w₀) = Ideal.Quotient.mk _ 1 := by
            have hq : eQuotRing (qπ₀ v₀) = Ideal.Quotient.mk _ 1 := by
              rw [hv₀_eq, eQuotRing.apply_symm_apply]
            rw [heQuotRing_def, hqπ₀_apply v₀, heQuotA0_mk u₀] at hq
            exact hq
          rw [map_zero, Submodule.Quotient.mk_smul, map_smul, hw₀_mk, hmk_smul, mul_one] at h1
          exact (Ideal.Quotient.eq_zero_iff_mem).mp h1
        have hQ_eq : Q = Ideal.span {(p : 𝓞 K)} :=
          le_antisymm hQ_le_p (hQQ' ▸ (Ideal.mul_le_left : Q * Q' ≤ Q))
        have hQ_ne : (Q : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
          rw [hQ_eq, FractionalIdeal.coeIdeal_ne_zero]
          exact fun h ↦ hpOK_ne (by
            have : (p : 𝓞 K) = 0 := Ideal.mem_bot.mp (h ▸ Ideal.subset_span rfl)
            rw [this, map_zero])
        have hQ'_top : Q' = ⊤ := FractionalIdeal.coeIdeal_injective (K := K) <| by
          dsimp only; rw [FractionalIdeal.coeIdeal_top]
          exact mul_left_cancel₀ hQ_ne (by
            rw [mul_one, ← FractionalIdeal.coeIdeal_mul, hQQ', ← hQ_eq])
        have h1 : (1 : 𝓞 K) ∈ Q' := hQ'_top.symm ▸ Submodule.mem_top
        have huQ : (1 : 𝓞 K) ∈ Q := (hQconj 1).mpr (by rwa [map_one])
        exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q huQ isUnit_one)
      rcases ideal_eq_of_split_prime_le h𝔭_max h𝔭bar_max hne hprod le_sup_right with h | h | h | h
      · exact h
      · exact absurd (le_sup_left.trans_eq h) (hnot_le h𝔭_max hprod hconj)
      · exact absurd (le_sup_left.trans_eq h) (hnot_le h𝔭bar_max (mul_comm 𝔭 𝔭bar ▸ hprod) hconj')
      · exact absurd (le_sup_left.trans (h.le.trans (hprod ▸ (Ideal.mul_le_left : 𝔭 * 𝔭bar ≤ 𝔭))))
          (hnot_le h𝔭_max hprod hconj)
    intro qy
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective subB qy
    have hp_v₀' : (p : 𝓞 K) • π' v₀.1 ∈ b := by
      change ((p : 𝓞 K) • π' v₀.1).1 ∈ a
      have h1 : (p : 𝓞 K) • (π₀ v₀.1).1 ∈ a := hπ₀_inv v₀.1 v₀.2
      have h2 : (p : 𝓞 K) • v₀.1 - (p : 𝓞 K) • (π₀ v₀.1).1 = ((p : 𝓞 K) • π' v₀.1).1 := by
        nth_rw 1 [← hsplit_v v₀.1]
        change (p : 𝓞 K) • ((π₀ v₀.1).1 + (π' v₀.1).1) - (p : 𝓞 K) • (π₀ v₀.1).1 =
          (p : 𝓞 K) • (π' v₀.1).1
        rw [smul_add]; abel
      rw [← h2]; exact a.sub_mem (a.smul_mem (p : 𝓞 K) v₀.2) h1
    obtain ⟨c, hc⟩ := y.2 ((p : 𝓞 K) • π' v₀.1) hp_v₀'
    rw [HermitianSpace.restrict_form] at hc
    have hy_form : H.form y.1 (π' v₀.1).1 =
        algebraMap (𝓞 K) K c / algebraMap (𝓞 K) K (p : 𝓞 K) := by
      rw [eq_div_iff hpOK_ne, mul_comm]
      have h1 : H.form y.1 (((p : 𝓞 K) • π' v₀.1).1) =
          algebraMap (𝓞 K) K (p : 𝓞 K) * H.form y.1 (π' v₀.1).1 := by
        change H.form y.1 ((p : 𝓞 K) • (π' v₀.1).1) = _
        rw [← algebraMap_smul K (p : 𝓞 K), H.form_smul_right, hpOK, σ.commutes, ← hpOK]
      rw [← h1]; exact hc.symm
    obtain ⟨r₁, hr₁, r₂, hr₂, hr12⟩ :=
      Submodule.mem_sup.mp (hJ₀_sup.symm ▸ (Submodule.mem_top : (-c : 𝓞 K) ∈ ⊤))
    obtain ⟨w, hw, hw_eq⟩ := hr₁
    obtain ⟨q₂, hq₂⟩ := Ideal.mem_span_singleton.mp hr₂
    let pInv : K := (algebraMap (𝓞 K) K (p : 𝓞 K))⁻¹
    let u : W0K := ⟨pInv • x w, ⟨pInv • w, by rw [map_smul]⟩⟩
    have hu_dual : u ∈ hermitianDual H0t a0W := by
      rw [ha0W_dual]; change ((p : 𝓞 K) • u).1 ∈ a
      have : ((p : 𝓞 K) • u).1 = x w := by
        change (p : 𝓞 K) • (pInv • x w) = x w
        rw [← algebraMap_smul K (p : 𝓞 K), smul_smul, mul_inv_cancel₀ hpOK_ne, one_smul]
      rw [this]; exact hx_map w hw
    have huy_v₀ : H.form (u.1 + y.1) v₀.1 ∈ Set.range (algebraMap (𝓞 K) K) := by
      have hπ₀_uy : π₀ (u.1 + y.1) = u := by
        rw [map_add, hπ₀_W0 u, hπ₀_W' y.1, add_zero]
      have hπ'_uy : π' (u.1 + y.1) = y.1 := by
        rw [map_add, hπ'_W0 u, hπ'_W' y.1, zero_add]
      rw [hform_split, hπ₀_uy, hπ'_uy, hy_form]
      have hu_form : H.form u.1 (π₀ v₀.1).1 =
          algebraMap (𝓞 K) K r₁ / algebraMap (𝓞 K) K (p : 𝓞 K) := by
        apply mul_left_cancel₀ hpOK_ne
        rw [mul_div_cancel₀ _ hpOK_ne]
        have h1 : algebraMap (𝓞 K) K (p : 𝓞 K) * H.form u.1 (π₀ v₀.1).1 =
            H.form (x w) (π₀ v₀.1).1 := by
          change algebraMap (𝓞 K) K (p : 𝓞 K) * H.form (pInv • x w) _ = _
          rw [H.form_smul_left, ← mul_assoc, mul_inv_cancel₀ hpOK_ne, one_mul]
        have h2 : algebraMap (𝓞 K) K (p : 𝓞 K) * H.form (x w) (π₀ v₀.1).1 =
            H.form (x w) (x w₀.1) := by
          rw [← hw₀_eq, ← algebraMap_smul K (p : 𝓞 K) (π₀ v₀.1).1, H.form_smul_right,
            hpOK, σ.commutes, ← hpOK]
        have h3 : H.form (x w) (x w₀.1) =
            algebraMap (𝓞 K) K (p : 𝓞 K) * algebraMap (𝓞 K) K r₁ := by
          rw [hx_norm, hpOK, hw_eq]
        rw [h1]
        exact mul_left_cancel₀ hpOK_ne (h2.trans h3)
      rw [hu_form, ← add_div]
      refine ⟨-q₂, ?_⟩
      have hsum : r₁ + c = -((p : 𝓞 K) * q₂) := by
        have h0 : r₁ + (p : 𝓞 K) * q₂ = -c := by rw [← hq₂]; exact hr12
        linear_combination h0
      rw [← map_add, hsum]
      symm
      rw [map_neg, map_mul, neg_div, mul_div_cancel_left₀ _ hpOK_ne, map_neg]
    have huy_a : u.1 + y.1 ∈ a := by
      have hdual : u.1 + y.1 ∈ hermitianDual H a := (mem_hermitianDual_iff H).mpr fun v hv ↦ by
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (eQuotRing (qπ₀ ⟨v, hv⟩))
        have hdiff_ker : ⟨v, hv⟩ - r • v₀ ∈ LinearMap.ker qπ₀ := by
          rw [LinearMap.mem_ker, map_sub, map_smul]
          apply eQuotRing.injective
          rw [map_sub, map_smul, map_zero, ← hr, hv₀_eq, eQuotRing.apply_symm_apply,
            hmk_smul, mul_one, sub_self]
        rw [hqπ₀_ker] at hdiff_ker
        let w_diff : V := v - r • v₀.1
        have hw_diff_mem : w_diff ∈ a0t ⊔ bV := hdiff_ker
        have hv_decomp : v = r • v₀.1 + w_diff := by simp [w_diff]
        rw [hv_decomp, map_add, ← algebraMap_smul K r v₀.1, H.form_smul_right]
        obtain ⟨d₁, hd₁⟩ := huy_v₀
        obtain ⟨z₀, hz₀, z', hz', hzsum⟩ := Submodule.mem_sup.mp hw_diff_mem
        obtain ⟨z'W, hz'W, rfl⟩ := hz'
        have hz_form : H.form (u.1 + y.1) w_diff ∈ Set.range (algebraMap (𝓞 K) K) := by
          have hzsum' : z₀ + z'W.1 = w_diff := hzsum
          rw [← hzsum', map_add (H.form _), map_add H.form, LinearMap.add_apply,
            LinearMap.add_apply, (H.mem_orthoCompl_iff_left).mp y.1.2 z₀ hz₀.2, z'W.2 u.1 u.2,
            add_zero, zero_add]
          obtain ⟨d₂, hd₂⟩ := hu_dual ⟨z₀, hz₀.2⟩ hz₀.1
          obtain ⟨d₃, hd₃⟩ := y.2 z'W hz'W
          rw [HermitianSpace.restrict_form] at hd₂ hd₃
          exact ⟨d₂ + d₃, by rw [map_add, hd₂, hd₃]⟩
        obtain ⟨d₂, hd₂⟩ := hz_form
        exact ⟨σO r * d₁ + d₂, by rw [map_add, map_mul, hσO_coe, hd₁, hd₂]⟩
      exact ha_sd ▸ hdual
    refine ⟨⟨u.1 + y.1, huy_a⟩, ?_⟩
    rw [hqπ'_apply]
    have hπ'uy : π' (u.1 + y.1) = y.1 := by
      rw [map_add, hπ'_W0 u, hπ'_W' y.1, zero_add]
    congr 1; exact Subtype.ext hπ'uy
  -- Step 5: Assemble `e0`, `e'`, `e0'` and conclude via helper lemmas.
  let K_ab : Submodule (𝓞 K) ↥a := Submodule.comap a.subtype (a0t ⊔ bV)
  obtain ⟨e0, he0_mk⟩ :
      ∃ e : (↥a ⧸ K_ab) ≃ₗ[𝓞 K] (↥(invScaleLattice p a0W) ⧸ subA0W),
        ∀ z : ↥a, e (Submodule.Quotient.mk z) = qπ₀ z :=
    ⟨(Submodule.quotEquivOfEq K_ab (LinearMap.ker qπ₀) hqπ₀_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective qπ₀ hqπ₀_surj), fun _ ↦ rfl⟩
  obtain ⟨e', he'_mk⟩ :
      ∃ e : (↥a ⧸ K_ab) ≃ₗ[𝓞 K] (↥bDual ⧸ subB),
        ∀ z : ↥a, e (Submodule.Quotient.mk z) = qπ' z :=
    ⟨(Submodule.quotEquivOfEq K_ab (LinearMap.ker qπ') hqπ'_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective qπ' hqπ'_surj), fun _ ↦ rfl⟩
  obtain ⟨e0', he0'_compat⟩ :
      ∃ e : (↥(invScaleLattice p a0W) ⧸ subA0W) ≃ₗ[𝓞 K] (↥bDual ⧸ subB),
        ∀ z : ↥a, e (qπ₀ z) = qπ' z :=
    ⟨e0.symm.trans e', fun z ↦ by
      change e' (e0.symm (qπ₀ z)) = qπ' z
      rw [← he0_mk z, LinearEquiv.symm_apply_apply, he'_mk z]⟩
  obtain ⟨hp_bDual, ha'_sd⟩ :=
    zero_modified_selfDual H hσ (H.nondegenerate_orthoCompl hcompl) π₀ π' hsplit_v hform_split
      hpOK hpOK_ne htop_mem hprod hconj ha_sd hπ₀_inv hπ'_mem eQuotRing qπ₀ hqπ₀_apply hqπ₀_surj
      qπ' hqπ'_apply hqπ'_surj e0' he0'_compat
  have ha0b_le_a' : a0t ⊔ bV ≤ a0t ⊔ a'V :=
    sup_le_sup_left (Submodule.map_mono le_sup_right) a0t
  have hcard_a : Nat.card (↥a ⧸ K_ab) = p ^ 2 := by
    rw [Nat.card_congr (e0.trans eQuotA0).toEquiv, hcardp]
  have hcard_a' : Nat.card (↥(a0t ⊔ a'V) ⧸ Submodule.comap (a0t ⊔ a'V).subtype (a0t ⊔ bV)) = p :=
    zero_card_modified_quot π' hπ'_W0 hπ'_W' hcop hprod hnorm𝔭bar (a0t := a0t) (fun _ hv ↦ hv.2)
      hb_le_bDual (e0'.symm.trans eQuotRing)
  obtain ⟨htor₁, htor₂, t, ht_inj⟩ :=
    zero_torsion_injection hpOK_ne htop_mem hprod hp_bDual e0'
  exact ⟨ha'_sd, ha0b_le_a', hcard_a', ha0b_le_a, hcard_a, htor₁, htor₂, t, ht_inj⟩

end ZeroTypeDecomposition

/-! ### Concrete Witnesses over $\mathbb{Q}(\sqrt{-3})$ -/

section ConcreteWitnesses

/-- $-3$ is not a square in $\mathbb{Z}$. -/
instance instFactNotIsSquareNeg3 : Fact (¬ IsSquare (-3 : ℤ)) :=
  ⟨by rintro ⟨r, hr⟩; nlinarith [sq_nonneg r]⟩

/-- The imaginary quadratic field $K = \mathbb{Q}(\sqrt{-3})$ of odd discriminant $-3$. -/
abbrev QuadNeg3 : Type := QuadraticAlgebra ℚ ((-3 : ℤ) : ℚ) 0

/-- `QuadNeg3` is a quadratic extension of $\mathbb{Q}$. -/
instance instIsQuadraticExtensionQuadNeg3 : Algebra.IsQuadraticExtension ℚ QuadNeg3 :=
  ⟨NumberField.finrank_rat_eq_two (QuadraticAlgebra.minpoly_integralSqrt_omega (d := -3))
    (QuadraticAlgebra.adjoin_integralSqrt_omega (d := -3))⟩

/-- Complex conjugation on $\mathbb{Q}(\sqrt{-3})$, sending $\sqrt{-3} \mapsto -\sqrt{-3}$. -/
noncomputable def conjNeg3 : QuadNeg3 ≃ₐ[ℚ] QuadNeg3 :=
  NumberField.quadraticConj (QuadraticAlgebra.minpoly_integralSqrt_omega (d := -3))
    (QuadraticAlgebra.adjoin_integralSqrt_omega (d := -3))

/-- `conjNeg3` is nontrivial. -/
theorem conjNeg3_ne_one : conjNeg3 ≠ 1 :=
  NumberField.quadraticConj_ne_one (QuadraticAlgebra.minpoly_integralSqrt_omega (d := -3))
    (QuadraticAlgebra.adjoin_integralSqrt_omega (d := -3))

/-- Diagonal Hermitian form $\sum_i \varepsilon_i x_i \overline{y_i}$ on `Fin n → K` for
an involutive $\sigma$ and unit signs $\varepsilon : \mathrm{Fin}\,n \to \{\pm 1\}$. -/
def diagHermitianSpace {K : Type*} [Field K] [Algebra ℚ K] (σ : K ≃ₐ[ℚ] K)
    (hσ : Function.Involutive σ) {n : ℕ} (sgn : Fin n → ℤˣ) :
    HermitianSpace K σ (Fin n → K) where
  form :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ∑ i : Fin n, ((sgn i : ℤ) : K) * x i * σ (y i)
          map_add' := fun y₁ y₂ ↦ by
            simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
          map_smul' := fun a y ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change ((sgn i : ℤ) : K) * x i * (σ a * σ (y i)) =
              σ a * (((sgn i : ℤ) : K) * x i * σ (y i))
            ring }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        change (∑ i, ((sgn i : ℤ) : K) * (x₁ i + x₂ i) * σ (y i)) =
          (∑ i, ((sgn i : ℤ) : K) * x₁ i * σ (y i)) + (∑ i, ((sgn i : ℤ) : K) * x₂ i * σ (y i))
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      map_smul' := fun a x ↦ by
        ext y
        change (∑ i, ((sgn i : ℤ) : K) * (a * x i) * σ (y i)) =
          a * (∑ i, ((sgn i : ℤ) : K) * x i * σ (y i))
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring }
  symm := fun x y ↦ by
    change (∑ i, ((sgn i : ℤ) : K) * y i * σ (x i)) =
      σ (∑ i, ((sgn i : ℤ) : K) * x i * σ (y i))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_mul, map_intCast, hσ (y i)]; ring
  nondegenerate := fun x hx ↦ by
    ext i
    have hi := hx (Pi.single i (1 : K))
    change ∑ j, ((sgn j : ℤ) : K) * x j * σ ((Pi.single i (1 : K) : Fin n → K) j) = 0 at hi
    rw [Finset.sum_eq_single i] at hi
    · rw [Pi.single_eq_same, map_one, mul_one] at hi
      have hsgn : ((sgn i : ℤ) : K) ≠ 0 := by
        rcases Int.units_eq_one_or (sgn i) with h | h <;> rw [h] <;> simp
      exact (mul_eq_zero.mp hi).resolve_left hsgn
    · intro j _ hji; rw [Pi.single_eq_of_ne hji, map_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim

@[simp, grind =] theorem diagHermitianSpace_form {K : Type*} [Field K] [Algebra ℚ K]
    (σ : K ≃ₐ[ℚ] K) (hσ : Function.Involutive σ) {n : ℕ} (sgn : Fin n → ℤˣ)
    (x y : Fin n → K) :
    (diagHermitianSpace σ hσ sgn).form x y = ∑ i : Fin n, ((sgn i : ℤ) : K) * x i * σ (y i) := rfl

/-- Concrete signature-$(1, 1)$ Hermitian space over $\mathbb{Q}(\sqrt{-3})$ with diagonal form
$x_0 \overline{y_0} - x_1 \overline{y_1}$. -/
noncomputable def sig11Space : HermitianSpace QuadNeg3 conjNeg3 (Fin 2 → QuadNeg3) :=
  diagHermitianSpace conjNeg3 (involutive_of_ne_one conjNeg3_ne_one) ![1, -1]

/-- Defining formula for `sig11Space`. -/
theorem sig11Space_def :
    sig11Space = diagHermitianSpace conjNeg3 (involutive_of_ne_one conjNeg3_ne_one) ![1, -1] := rfl

/-- Concrete signature-$(2, 1)$ Hermitian space over $\mathbb{Q}(\sqrt{-3})$ with diagonal form
$x_0 \overline{y_0} + x_1 \overline{y_1} - x_2 \overline{y_2}$. -/
noncomputable def sig21Space : HermitianSpace QuadNeg3 conjNeg3 (Fin 3 → QuadNeg3) :=
  diagHermitianSpace conjNeg3 (involutive_of_ne_one conjNeg3_ne_one) ![1, 1, -1]

/-- Defining formula for `sig21Space`. -/
theorem sig21Space_def :
    sig21Space =
      diagHermitianSpace conjNeg3 (involutive_of_ne_one conjNeg3_ne_one) ![1, 1, -1] := rfl

/-- Standard integral lattice $\mathcal{O}_K^n \subset K^n$. -/
def stdLattice (K : Type*) [Field K] (n : ℕ) : Submodule (𝓞 K) (Fin n → K) where
  carrier := {v | ∀ i, v i ∈ Set.range (algebraMap (𝓞 K) K)}
  zero_mem' := by intro _; exact ⟨0, map_zero _⟩
  add_mem' := fun {u v} hu hv i ↦ by
    obtain ⟨a, ha⟩ := hu i; obtain ⟨b, hb⟩ := hv i
    exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩
  smul_mem' := fun c {v} hv i ↦ by
    obtain ⟨a, ha⟩ := hv i
    refine ⟨c * a, ?_⟩
    rw [map_mul, ha]
    change algebraMap (𝓞 K) K c * v i = c • v i
    rw [Algebra.smul_def]

@[simp, grind =] theorem mem_stdLattice_iff {K : Type*} [Field K] {n : ℕ}
    {v : Fin n → K} :
    v ∈ stdLattice K n ↔ ∀ i, v i ∈ Set.range (algebraMap (𝓞 K) K) := Iff.rfl

/-- Every diagonal unit-sign Hermitian space `diagHermitianSpace` is **relevant**, witnessed by
the standard full self-dual lattice $\mathcal{O}_K^n$. -/
theorem isRelevant_diagHermitianSpace {K : Type*} [Field K] [NumberField K]
    {σ : K ≃ₐ[ℚ] K} (hσ : Function.Involutive σ) {n : ℕ} (sgn : Fin n → ℤˣ) :
    IsRelevant (diagHermitianSpace σ hσ sgn) := by
  let L := stdLattice K n
  have hfull : IsFullLattice (K := K) L := by
    constructor
    · rw [eq_top_iff]; intro v _
      have hv : v = ∑ i : Fin n, v i • (Pi.single i (1 : K) : Fin n → K) := by
        ext j; simp [Pi.single_apply]
      rw [hv]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (v i) (Submodule.subset_span ?_)
      intro j; by_cases hji : j = i
      · subst hji; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [Pi.single_eq_of_ne hji]⟩
    · let eL : (Fin n → 𝓞 K) ≃ₗ[𝓞 K] ↥L :=
        { toFun := fun f ↦ ⟨fun i ↦ algebraMap (𝓞 K) K (f i), fun i ↦ ⟨f i, rfl⟩⟩
          invFun := fun v i ↦ (v.2 i).choose
          map_add' := fun _ _ ↦ Subtype.ext (funext fun i ↦ map_add _ _ _)
          map_smul' := fun c f ↦ Subtype.ext (funext fun i ↦ by
            change algebraMap (𝓞 K) K (c * f i) = c • algebraMap (𝓞 K) K (f i)
            rw [map_mul, Algebra.smul_def])
          left_inv := fun f ↦ funext fun i ↦ by
            have hf : ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = algebraMap (𝓞 K) K (f i) := ⟨f i, rfl⟩
            exact FaithfulSMul.algebraMap_injective (𝓞 K) K hf.choose_spec
          right_inv := fun v ↦ Subtype.ext (funext fun i ↦ (v.2 i).choose_spec) }
      exact Module.Finite.equiv eL
  have hsd : IsSelfDual (diagHermitianSpace σ hσ sgn) L := by
    apply le_antisymm
    · intro x hx i
      have hsingle : (Pi.single i (1 : K) : Fin n → K) ∈ L := fun j ↦ by
        by_cases hji : j = i
        · subst hji; exact ⟨1, by simp⟩
        · exact ⟨0, by simp [Pi.single_eq_of_ne hji]⟩
      obtain ⟨c, hc⟩ := hx (Pi.single i (1 : K)) hsingle
      have heval :
          (diagHermitianSpace σ hσ sgn).form x (Pi.single i (1 : K)) =
            ((sgn i : ℤ) : K) * x i := by
        rw [diagHermitianSpace_form, Finset.sum_eq_single i]
        · rw [Pi.single_eq_same, map_one, mul_one]
        · intro j _ hji; rw [Pi.single_eq_of_ne hji, map_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [heval] at hc
      refine ⟨(sgn i : ℤ) * c, ?_⟩
      rw [map_mul, map_intCast, hc, ← mul_assoc]
      rcases Int.units_eq_one_or (sgn i) with h | h <;> rw [h] <;> simp
    · intro x hx y hy
      let σO : 𝓞 K ≃+* 𝓞 K := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
      have hterm : ∀ i : Fin n, ∃ c : 𝓞 K,
          algebraMap (𝓞 K) K c = ((sgn i : ℤ) : K) * x i * σ (y i) := fun i ↦ by
        obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i
        refine ⟨(sgn i : ℤ) * a * σO b, ?_⟩
        have hσOb : algebraMap (𝓞 K) K (σO b) = σ (algebraMap (𝓞 K) K b) := by
          change (σO b : K) = σ (b : K); simp [σO]
        rw [map_mul, map_mul, map_intCast, ha, hσOb, hb]
      choose f hf using hterm
      refine ⟨∑ i : Fin n, f i, ?_⟩
      rw [map_sum, diagHermitianSpace_form]
      exact Finset.sum_congr rfl fun i _ ↦ hf i
  exact ⟨L, hfull, hsd⟩

private lemma quadNeg3_gen_props :
    let δ : QuadNeg3 := QuadraticAlgebra.omega
    δ ^ 2 = algebraMap ℚ QuadNeg3 (-((3 : ℕ) : ℚ)) ∧
    δ ∉ Set.range (algebraMap ℚ QuadNeg3) ∧
    conjNeg3 δ = -δ := by
  let θ := NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -3))
  have hθ : (θ : QuadNeg3) = QuadraticAlgebra.omega :=
    NumberField.algebraMap_integralSqrt _
  refine ⟨?_, ?_, ?_⟩
  · rw [show (-((3 : ℕ) : ℚ)) = ((-3 : ℤ) : ℚ) by norm_num, ← hθ]
    exact NumberField.coe_gen_sq_ratCast (QuadraticAlgebra.minpoly_integralSqrt_omega (d := -3))
  · rw [← hθ]
    exact NumberField.gen_notMem_range (QuadraticAlgebra.minpoly_integralSqrt_omega (d := -3))
  · rw [← hθ]
    exact NumberField.quadraticConj_gen (QuadraticAlgebra.minpoly_integralSqrt_omega (d := -3))
      (QuadraticAlgebra.adjoin_integralSqrt_omega (d := -3))

/-- Concrete witness: `sig11Space` over $\mathbb{Q}(\sqrt{-3})$ is relevant, has
$\mathrm{inv}_\infty = -1$, $\mathrm{inv}_3 = -1$, and $\mathrm{inv}_\ell = 1$ for all
primes $\ell \neq 3$. -/
theorem sig11Space_witness :
    IsRelevant sig11Space ∧
    archLocalInv sig11Space conjNeg3_ne_one 3 (by norm_num) = -1 ∧
    (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 3 → localInv sig11Space conjNeg3_ne_one 3 (by norm_num) ℓ = 1) ∧
    (have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
     localInv sig11Space conjNeg3_ne_one 3 (by norm_num) 3 = -1) := by
  obtain ⟨hδ2, hδQ, hσδ⟩ := quadNeg3_gen_props
  let b := Pi.basisFun QuadNeg3 (Fin 2)
  have hG : gramMatrix sig11Space b = Matrix.diagonal ![1, -1] := by
    refine Matrix.ext fun i j ↦ ?_
    rw [gramMatrix_apply, sig11Space, diagHermitianSpace_form, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [b, Matrix.diagonal]
  have hdet : gramDet sig11Space conjNeg3_ne_one b = -1 :=
    Units.ext <| (algebraMap ℚ QuadNeg3).injective <| by
      rw [algebraMap_gramDet, hG, Matrix.det_diagonal, Fin.prod_univ_two]; simp
  have harch : archLocalInv sig11Space conjNeg3_ne_one 3 (by norm_num) = -1 := by
    rw [archLocalInv_eq_of_basis sig11Space conjNeg3_ne_one (by norm_num) hδ2 hδQ hσδ b, hdet,
      TauCeti.hilbertSymbol_real_eq_neg_one_iff]
    norm_num
  have hinv3 : (have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      localInv sig11Space conjNeg3_ne_one 3 (by norm_num) 3 = -1) := by
    dsimp only
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [localInv_eq_of_basis sig11Space conjNeg3_ne_one (by norm_num) hδ2 hδQ hσδ b 3, hdet]
    have h1 := Padic.hilbertSymbol_neg_one_eq_neg_one_of_mod_four_eq_three 3 (by norm_num)
    have hneg : TauCeti.hilbertSymbol (-1 : ℚ_[3]ˣ)
        (Units.mk0 (-((3 : ℕ) : ℚ_[3])) (by norm_num)) =
        TauCeti.hilbertSymbol (-1 : ℚ_[3]ˣ) (Units.mk0 ((3 : ℕ) : ℚ_[3]) (by norm_num)) := by
      rw [show (Units.mk0 (-((3 : ℕ) : ℚ_[3])) (by norm_num)) =
        (-1 : ℚ_[3]ˣ) * Units.mk0 ((3 : ℕ) : ℚ_[3]) (by norm_num) from Units.ext (by simp),
        TauCeti.hilbertSymbol_mul_right two_ne_zero]
      have hneg1 : TauCeti.hilbertSymbol (-1 : ℚ_[3]ˣ) (-1) = 1 := by
        have h := TauCeti.Padic.hilbertSymbol_intCast_intCast_eq_one (p := 3) (by norm_num)
          (m := -1) (n := -1) (by norm_num) (by norm_num)
        convert h using 2 <;> ext <;> simp
      rw [hneg1, one_mul]
    rw [← hneg] at h1
    convert h1 using 2 <;> ext <;> simp
  have hunram : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 3 →
      localInv sig11Space conjNeg3_ne_one 3 (by norm_num) ℓ = 1 := by
    intro ℓ _ hℓ3
    rw [localInv_eq_of_basis sig11Space conjNeg3_ne_one (by norm_num) hδ2 hδQ hσδ b ℓ, hdet]
    by_cases hℓ2 : ℓ = 2
    · subst hℓ2
      have h32 : ¬ (2 : ℤ) ∣ (-3 : ℤ) := by omega
      have hu3 : IsUnit (((-3 : ℤ) : ℤ_[2])) := PadicInt.isUnit_intCast_iff.mpr h32
      have heps : TauCeti.serreEps hu3.unit = 0 := by
        rw [TauCeti.serreEps_eq_zero_iff]; right
        change PadicInt.toZModPow 3 (hu3.unit : ℤ_[2]) = 5
        rw [hu3.unit_spec, map_intCast]
        decide
      have h := TauCeti.hilbertSymbol_padicTwo
        (a := Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom (-1 : ℚˣ))
        (b := Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom
          (Units.mk0 (-((3 : ℕ) : ℚ)) (by norm_num)))
        (α := 0) (β := 0) (u := -1) (v := hu3.unit) (by simp)
        (by simp; rfl)
      rw [h, heps]; simp
    · have hℓ1 : ¬ (ℓ : ℤ) ∣ (-1 : ℤ) := by
        rw [Int.dvd_neg]; exact_mod_cast (Fact.out : ℓ.Prime).not_dvd_one
      have hℓ3z : ¬ (ℓ : ℤ) ∣ (-3 : ℤ) := by
        rw [Int.dvd_neg]; intro h
        exact hℓ3 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp (by exact_mod_cast h))
      have h := TauCeti.Padic.hilbertSymbol_intCast_intCast_eq_one hℓ2 hℓ1 hℓ3z
      convert h using 2 <;> ext <;> simp
  exact ⟨isRelevant_diagHermitianSpace _ ![1, -1], harch, hunram, hinv3⟩

/-- Concrete witness: `sig21Space` over $\mathbb{Q}(\sqrt{-3})$ is relevant with
$\mathrm{inv}_\infty = -1$, and admits a vector $v = (2, 2, 1)$ of norm
$h(v, v) = 2^2 + 2^2 - 1^2 = 7$ at the split prime $p = 7$ satisfying `lattice_trifurcation`. -/
theorem sig21Space_witness :
    IsRelevant sig21Space ∧
    archLocalInv sig21Space conjNeg3_ne_one 3 (by norm_num) = -1 ∧
    ∃ v ∈ stdLattice QuadNeg3 3, sig21Space.form v v = algebraMap ℚ QuadNeg3 7 := by
  obtain ⟨hδ2, hδQ, hσδ⟩ := quadNeg3_gen_props
  let b := Pi.basisFun QuadNeg3 (Fin 3)
  have hG : gramMatrix sig21Space b = Matrix.diagonal ![1, 1, -1] := by
    refine Matrix.ext fun i j ↦ ?_
    rw [gramMatrix_apply, sig21Space, diagHermitianSpace_form, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [b, Matrix.diagonal]
  have hdet : gramDet sig21Space conjNeg3_ne_one b = -1 :=
    Units.ext <| (algebraMap ℚ QuadNeg3).injective <| by
      rw [algebraMap_gramDet, hG, Matrix.det_diagonal, Fin.prod_univ_three]; simp
  have harch : archLocalInv sig21Space conjNeg3_ne_one 3 (by norm_num) = -1 := by
    rw [archLocalInv_eq_of_basis sig21Space conjNeg3_ne_one (by norm_num) hδ2 hδQ hσδ b, hdet,
      TauCeti.hilbertSymbol_real_eq_neg_one_iff]
    norm_num
  refine ⟨isRelevant_diagHermitianSpace _ ![1, 1, -1], harch, ![2, 2, 1], ?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨2, map_ofNat _ 2⟩
    · exact ⟨2, map_ofNat _ 2⟩
    · exact ⟨1, map_one _⟩
  · rw [sig21Space, diagHermitianSpace_form, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, map_ofNat,
      map_one]
    norm_num

end ConcreteWitnesses

end UnitaryShimura
