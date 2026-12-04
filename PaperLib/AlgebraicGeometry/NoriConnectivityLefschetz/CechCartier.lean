/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.CartierCochain
public import Mathlib.Order.Hom.Basic
import Mathlib.Tactic.Ring

/-!
# Global Deligne–Illusie Čech–de Rham Quasi-Isomorphism (`d < p`)

This module glues the local affine Frobenius-lift Cartier splittings `(φ_u, h_{u,v})` over an
indexed affine open cover `{U_0, ..., U_{N-1}}` into a filtered quasi-isomorphism of total
complexes of first-quadrant double complexes:
* `K`: `K^{a,b} = ∏_{τ : Fin (b+1) ↪o Fin N} Ω^a_{B'(τ)/k} ⊗_{B'(τ)} M(τ)`,
  with `dH = 0` and `dV = δ_Čech`;
* `L`: `L^{a,b} = ∏_{τ : Fin (b+1) ↪o Fin N} Ω^a_{B(τ)/k} ⊗_{B'(τ)} M(τ)`,
  with `dH = d_B ⊗ id` and `dV = δ_Čech`;
* `Ψ : K.tot ⟶ L.tot`, constructed via the antisymmetrized `a`-fold cup product
  `(1/a!) Alt(ψ^⋆a)` from `CartierCochain` (valid for `a ≤ d < p`).

Using `isQuasiIso_exteriorWedgeMap_rTensor` on every row graded piece and
`DoubleComplex.isQuasiIso_of_rowGraded_isQuasiIso`, we deduce that `Ψ` is a quasi-isomorphism and
transfer column acyclicity from `L` to `K`: if `H^b(L^{a,•}) = 0` for all `a + b = m`, then
`H^b(K^{a,•}) = 0` for all `a + b = m`.
-/

@[expose] public section

open scoped BigOperators TensorProduct

namespace AlgebraicGeometry.NoriConnectivityLefschetz

namespace CechCartier

universe u

/-! ### 1. Ordered Simplices and Gluing Data -/

/-- Nonempty subsets of `Fin N`, indexing nonempty intersections `U_I = ⋂_{u ∈ I} U_u`. -/
abbrev Idx (N : ℕ) := {I : Finset (Fin N) // I.Nonempty}

/-- Support of an ordered simplex `τ : Fin (b + 1) ↪o Fin N` as a nonempty finset. -/
def supp {N b : ℕ} (τ : Fin (b + 1) ↪o Fin N) : Idx N :=
  ⟨Finset.image τ Finset.univ, Finset.univ_nonempty.image τ⟩

/-- The `i`-th coface order embedding `Fin (b + 1) ↪o Fin (b + 2)`. -/
def faceEmb {b : ℕ} (i : Fin (b + 2)) : Fin (b + 1) ↪o Fin (b + 2) :=
  OrderEmbedding.ofStrictMono i.succAbove (Fin.strictMono_succAbove i)

/-- The `i`-th face of an ordered simplex `τ : Fin (b + 2) ↪o Fin N`. -/
def face {N b : ℕ} (τ : Fin (b + 2) ↪o Fin N) (i : Fin (b + 2)) : Fin (b + 1) ↪o Fin N :=
  (faceEmb i).trans τ

lemma supp_face_subset {N b : ℕ} (τ : Fin (b + 2) ↪o Fin N) (i : Fin (b + 2)) :
    (supp (face τ i)).1 ⊆ (supp τ).1 := by
  intro x hx
  simp only [supp, face, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨j, rfl⟩ := hx
  exact ⟨i.succAbove j, rfl⟩

/-- Front vertices `τ(0), ..., τ(r)` viewed inside `supp τ`. -/
def frontVert {N b' : ℕ} (r : Fin (b' + 1)) (τ : Fin (b' + 1) ↪o Fin N) :
    Fin (r.1 + 1) → {u : Fin N // u ∈ (supp τ).1} :=
  fun j ↦ ⟨τ ⟨j.1, by omega⟩, Finset.mem_image_of_mem τ (Finset.mem_univ _)⟩

/-- Back face order embedding `j ↦ τ(r + j)` of length `b' - r + 1`. -/
def backEmb {N b' : ℕ} (r : Fin (b' + 1)) (τ : Fin (b' + 1) ↪o Fin N) :
    Fin (b' - r.1 + 1) ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun j ↦ τ ⟨r.1 + j.1, by omega⟩)
    (fun j₁ j₂ h ↦ τ.strictMono (Fin.mk_lt_mk.mpr (by omega)))

lemma backEmb_supp_le {N b' : ℕ} (r : Fin (b' + 1)) (τ : Fin (b' + 1) ↪o Fin N) :
    (supp (backEmb r τ)).1 ⊆ (supp τ).1 := by
  intro x hx
  simp only [supp, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨j, rfl⟩ := hx
  exact ⟨⟨r.1 + j.1, by omega⟩, rfl⟩

/-- Back sub-simplex of `τ : Fin (b + 2) ↪o Fin N` starting at `r.1 + 1`, typed directly on
`Fin (b - r.1 + 1)` to avoid `b + 1 - (r.1 + 1) = b - r.1` dependent casts. -/
def backEmbSucc {N b : ℕ} (r : Fin (b + 1)) (τ : Fin (b + 2) ↪o Fin N) :
    Fin (b - r.1 + 1) ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun j ↦ τ ⟨r.1 + 1 + j.1, by omega⟩) fun i j hij ↦
    τ.strictMono (Fin.mk_lt_mk.mpr (by omega))

lemma backEmbSucc_supp_le {N b : ℕ} (r : Fin (b + 1)) (τ : Fin (b + 2) ↪o Fin N) :
    (supp (backEmbSucc r τ)).1 ⊆ (supp τ).1 := by
  intro x hx
  simp only [supp, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨j, rfl⟩ := hx
  exact ⟨⟨r.1 + 1 + j.1, by omega⟩, rfl⟩

/-- Packaged algebraic data for a finite affine open cover `{U_0, ..., U_{N-1}}` of a smooth
scheme `Y / k` of dimension `d < p` equipped with local Frobenius lifts `(φ, h)` and a
quasi-coherent module `M` on the Frobenius twist `Y'`. -/
structure CechCartierAtlas (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [ExpChar k p]
    [PerfectRing k p] (d N : ℕ) where
  hk : (p : k) = 0
  hdp : d < p
  /-- Coordinate rings of finite intersections of the affine cover of `Y`. -/
  B : Idx N → Type u
  /-- Coordinate rings of finite intersections of the affine cover of the Frobenius twist `Y'`. -/
  B' : Idx N → Type u
  /-- Commutative ring structure on `B I`. -/
  instCommRingB : ∀ I, CommRing (B I)
  /-- Commutative ring structure on `B' I`. -/
  instCommRingB' : ∀ I, CommRing (B' I)
  /-- Base `k`-algebra structure on `B I`. -/
  instAlgebraKB : ∀ I, Algebra k (B I)
  /-- Base `k`-algebra structure on `B' I`. -/
  instAlgebraKB' : ∀ I, Algebra k (B' I)
  /-- Relative Frobenius algebra structure `B' I → B I`. -/
  instAlgebraB'B : ∀ I, Algebra (B' I) (B I)
  instScalarTower : ∀ I, IsScalarTower k (B' I) (B I)
  /-- Restriction `k`-algebra homomorphisms on `Y`. -/
  resB : ∀ {I J : Idx N}, I.1 ⊆ J.1 → B I →ₐ[k] B J
  /-- Restriction `k`-algebra homomorphisms on `Y'`. -/
  resB' : ∀ {I J : Idx N}, I.1 ⊆ J.1 → B' I →ₐ[k] B' J
  resB_id : ∀ (I : Idx N) (x : B I), resB (Finset.Subset.refl I.1) x = x
  resB_comp : ∀ {I J K : Idx N} (hIJ : I.1 ⊆ J.1) (hJK : J.1 ⊆ K.1) (x : B I),
    resB (hIJ.trans hJK) x = resB hJK (resB hIJ x)
  resB'_id : ∀ (I : Idx N) (x : B' I), resB' (Finset.Subset.refl I.1) x = x
  resB'_comp : ∀ {I J K : Idx N} (hIJ : I.1 ⊆ J.1) (hJK : J.1 ⊆ K.1) (x : B' I),
    resB' (hIJ.trans hJK) x = resB' hJK (resB' hIJ x)
  res_comm : ∀ {I J : Idx N} (hIJ : I.1 ⊆ J.1) (b' : B' I),
    resB hIJ (algebraMap (B' I) (B I) b') = algebraMap (B' J) (B J) (resB' hIJ b')
  /-- Frobenius-semilinear ring isomorphism `B I ≃+* B' I`. -/
  w : ∀ I, B I ≃+* B' I
  hw : ∀ I (c : k), w I (algebraMap k (B I) c) = algebraMap k (B' I) (c ^ p)
  hF : ∀ I (b : B I), algebraMap (B' I) (B I) (w I b) = b ^ p
  /-- Local étale coordinate map `k[x₁, ..., x_d] →ₐ[k] B I`. -/
  η : ∀ I, Poly k d →ₐ[k] B I
  hη : ∀ I, (η I).toRingHom.Etale
  /-- Local Cartier splittings `Ω¹_{B'_I/k} →ₗ[B'_I] Ω¹_{B_I/k}` for each chart `u ∈ I`. -/
  φ : ∀ (I : Idx N), {u : Fin N // u ∈ I.1} → (Ω[B' I⁄k] →ₗ[B' I] Ω[B I⁄k])
  /-- Local homotopy operators `Ω¹_{B'_I/k} →ₗ[B'_I] B_I` comparing Frobenius lifts. -/
  h : ∀ (I : Idx N), {u : Fin N // u ∈ I.1} → {u : Fin N // u ∈ I.1} →
    (Ω[B' I⁄k] →ₗ[B' I] B I)
  hφ_d : ∀ I u ω, deRhamAlgDiff k (B I) (ExteriorAlgebra.ι (B I) (φ I u ω)) = 0
  hφ_coord : ∀ I u (j : Fin d), ∃ z : B I,
    φ I u (KaehlerDifferential.D k (B' I)
      (twistedEtaleCoords (w I) (hw I) (η I) (toPolyTwist k d p (MvPolynomial.X j)))) =
      (η I (MvPolynomial.X j)) ^ (p - 1) •
        KaehlerDifferential.D k (B I) (η I (MvPolynomial.X j)) +
        KaehlerDifferential.D k (B I) z
  hD_h : ∀ I u v ω, KaehlerDifferential.D k (B I) (h I u v ω) = φ I v ω - φ I u ω
  hh_cocycle : ∀ I u v w' ω, h I u v ω + h I v w' ω = h I u w' ω
  hφ_nat : ∀ {I J : Idx N} (hIJ : I.1 ⊆ J.1) (u : {u // u ∈ I.1}) (ω : Ω[B' I⁄k]),
    kaehlerMapAlgHom (resB hIJ) (φ I u ω) =
      φ J ⟨u.1, hIJ u.2⟩ (kaehlerMapAlgHom (resB' hIJ) ω)
  hh_nat : ∀ {I J : Idx N} (hIJ : I.1 ⊆ J.1) (u v : {u // u ∈ I.1}) (ω : Ω[B' I⁄k]),
    resB hIJ (h I u v ω) =
      h J ⟨u.1, hIJ u.2⟩ ⟨v.1, hIJ v.2⟩ (kaehlerMapAlgHom (resB' hIJ) ω)
  /-- Sections of the quasi-coherent module `M` on `Y'` over finite intersections. -/
  M : Idx N → Type u
  /-- Additive group structure on `M I`. -/
  instAddCommGroupM : ∀ I, AddCommGroup (M I)
  /-- `B' I`-module structure on `M I`. -/
  instModuleM : ∀ I, Module (B' I) (M I)
  /-- Restriction maps on sections of `M`. -/
  resM : ∀ {I J : Idx N}, I.1 ⊆ J.1 → M I →+ M J
  resM_smul : ∀ {I J : Idx N} (hIJ : I.1 ⊆ J.1) (b' : B' I) (m : M I),
    resM hIJ (b' • m) = resB' hIJ b' • resM hIJ m
  resM_id : ∀ (I : Idx N) (m : M I), resM (Finset.Subset.refl I.1) m = m
  resM_comp : ∀ {I J K : Idx N} (hIJ : I.1 ⊆ J.1) (hJK : J.1 ⊆ K.1) (m : M I),
    resM (hIJ.trans hJK) m = resM hJK (resM hIJ m)

namespace CechCartierAtlas

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [ExpChar k p] [PerfectRing k p]
  {d N : ℕ} (D : CechCartierAtlas k p d N)

attribute [local instance] CechCartierAtlas.instCommRingB CechCartierAtlas.instCommRingB'
  CechCartierAtlas.instAlgebraKB CechCartierAtlas.instAlgebraKB'
  CechCartierAtlas.instAlgebraB'B CechCartierAtlas.instScalarTower
  CechCartierAtlas.instAddCommGroupM CechCartierAtlas.instModuleM

/-! ### 2. Local Components `psiForm`, Restrictions `resK`/`resL`, and Tensor Cocycles -/

lemma hD_Frel (I : Idx N) (b' : D.B' I) :
    KaehlerDifferential.D k (D.B I) (algebraMap (D.B' I) (D.B I) b') = 0 := by
  obtain ⟨b, rfl⟩ := (D.w I).surjective b'
  rw [D.hF I b, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (D.B I),
    ← map_natCast (algebraMap k (D.B I)), D.hk, map_zero, zero_smul]

/-- `B' I`-linear de Rham differential on `⋀[B I]^a Ω[B I⁄k]`. -/
noncomputable def dBLin (I : Idx N) (a : ℕ) :
    ⋀[D.B I]^a Ω[D.B I⁄k] →ₗ[D.B' I] ⋀[D.B I]^(a + 1) Ω[D.B I⁄k] where
  toFun := deRhamDiff k (D.B I) a
  map_add' := (deRhamDiff k (D.B I) a).map_add'
  map_smul' b' x := by
    change deRhamDiff k (D.B I) a (b' • x) = b' • deRhamDiff k (D.B I) a x
    rw [← algebraMap_smul (D.B I) b', ← algebraMap_smul (D.B I) b']
    exact deRhamDiff_smul_of_D_eq_zero k (D.B I) a (D.hD_Frel I b') x

/-- Component `psiForm I a' r σ` from `⋀^(a'+r) Ω[B' I/k]` to `⋀^a' Ω[B I/k]`,
vanishing for `a' + r > d` (where the domain is already subsingleton). -/
noncomputable def psiForm (I : Idx N) (a' r : ℕ)
    (σ : Fin (r + 1) → {u : Fin N // u ∈ I.1}) :
    ⋀[D.B' I]^(a' + r) Ω[D.B' I⁄k] →ₗ[D.B' I] ⋀[D.B I]^a' Ω[D.B I⁄k] :=
  if hle : a' + r ≤ d then
    { toFun := fun ω ↦
        ⟨psiAlt (D.φ I) (D.h I) (a' + r) ω r σ, by
          have hmem := psiAlt_mem_exteriorPower (D.φ I) (D.h I) (a' + r) ω r σ (by omega)
          simpa [Nat.add_sub_cancel] using hmem⟩
      map_add' := fun ω₁ ω₂ ↦ Subtype.ext (by simp)
      map_smul' := fun b' ω ↦ Subtype.ext (by
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
        rfl) }
  else 0

lemma coe_psiForm_of_le (I : Idx N) {a' r : ℕ} (hle : a' + r ≤ d)
    (σ : Fin (r + 1) → {u : Fin N // u ∈ I.1}) (ω : ⋀[D.B' I]^(a' + r) Ω[D.B' I⁄k]) :
    (D.psiForm I a' r σ ω : ExteriorAlgebra (D.B I) Ω[D.B I⁄k]) =
      psiAlt (D.φ I) (D.h I) (a' + r) ω r σ := by
  simp [psiForm, dite_eq_left hle]

lemma psiForm_zero_eq_exteriorWedgeMap (I : Idx N) (a : ℕ) (u : {u : Fin N // u ∈ I.1}) :
    D.psiForm I a 0 (fun _ ↦ u) = exteriorWedgeMap (D.φ I u) a := by
  by_cases hle : a ≤ d
  · refine LinearMap.ext fun ω ↦ Subtype.ext ?_
    rw [D.coe_psiForm_of_le I (by simpa using hle)]
    have hdp := D.hdp
    exact psiAlt_zero_eq_exteriorWedgeMap D.hk (D.φ I) (D.h I) a (by omega) u ω
  · have hsub : Subsingleton (⋀[D.B' I]^a Ω[D.B' I⁄k]) := by
      let η' := twistedEtaleCoords (D.w I) (D.hw I) (D.η I)
      have hη' := twistedEtaleCoords_etale (D.w I) (D.hw I) (D.η I) (D.hη I)
      let e : Poly k d ≃ₐ[k] PolyTwist k d p := toPolyTwist k d p
      have hcomp : (η'.comp e.toAlgHom).toRingHom.Etale :=
        RingHom.Etale.respectsIso.2 η'.toRingHom e.toRingEquiv hη'
      exact subsingleton_exteriorPower_of_etale_of_lt (η'.comp e.toAlgHom) hcomp (by omega)
    refine LinearMap.ext fun ω ↦ ?_
    rw [hsub.elim ω 0, map_zero, map_zero]

lemma dBLin_comp_psiForm_zero (I : Idx N) (a : ℕ) (u : {u : Fin N // u ∈ I.1})
    (ω : ⋀[D.B' I]^a Ω[D.B' I⁄k]) :
    D.dBLin I a (D.psiForm I a 0 (fun _ ↦ u) ω) = 0 := by
  by_cases hle : a ≤ d
  · apply Subtype.ext
    change deRhamAlgDiff k (D.B I) (D.psiForm I a 0 (fun _ ↦ u) ω).1 = 0
    rw [D.coe_psiForm_of_le I (by simpa using hle)]
    have hcoc := congrFun (congrFun (localDTot_psiAlt (D.hD_Frel I) (D.φ I) (D.h I)
      (D.hφ_d I) (D.hD_h I) (D.hh_cocycle I) a ω) 0) (fun _ ↦ u)
    simpa [localDTot_apply, localDH_apply, localDV_zero] using hcoc
  · simp [psiForm, hle]

/-- Unified cocycle identity for `psiForm` (covering both `a' = 0` and `a' = a + 1`):
for `σ : Fin (r + 2) → I`,
`lhsTerm + (-1)^a' • ∑ i, (-1)^i • psiForm a' r (σ ∘ δ_i) = 0`. -/
lemma psiForm_cocycle (I : Idx N) (a' r : ℕ)
    (σ : Fin (r + 2) → {u : Fin N // u ∈ I.1}) (ω : ⋀[D.B' I]^(a' + r) Ω[D.B' I⁄k]) :
    (match a' with
      | 0 => (0 : ⋀[D.B I]^0 Ω[D.B I⁄k])
      | a + 1 => D.dBLin I a (D.psiForm I a (r + 1) σ
          ((by omega : a + 1 + r = a + (r + 1)) ▸ ω))) +
      (-1 : ℤ) ^ a' • ∑ i : Fin (r + 2), (-1 : ℤ) ^ i.1 •
        D.psiForm I a' r (σ ∘ i.succAbove) ω = 0 := by
  by_cases hle : a' + r ≤ d
  · apply Subtype.ext
    have hz : ∀ (z : ℤ) (v : ⋀[D.B I]^a' Ω[D.B I⁄k]), (z • v).1 = z • v.1 :=
      fun z v ↦ map_zsmul (⋀[D.B I]^a' Ω[D.B I⁄k]).subtype.toAddMonoidHom z v
    have hsum : ∀ (f : Fin (r + 2) → ⋀[D.B I]^a' Ω[D.B I⁄k]),
        (∑ i : Fin (r + 2), f i).1 = ∑ i : Fin (r + 2), (f i).1 := fun f ↦
      map_sum (⋀[D.B I]^a' Ω[D.B I⁄k]).subtype.toAddMonoidHom f Finset.univ
    rw [Submodule.coe_add, hz, hsum, Submodule.coe_zero]
    have hcoc := congrFun (congrFun (localDTot_psiAlt (D.hD_Frel I) (D.φ I) (D.h I)
      (D.hφ_d I) (D.hD_h I) (D.hh_cocycle I) (a' + r) ω) (r + 1)) σ
    simp only [localDTot_apply, Pi.zero_apply, localDH_apply, localDV_succ] at hcoc
    have h2 : (-1 : ℤ) ^ a' • ∑ i : Fin (r + 2),
          (((-1 : ℤ) ^ i.1 • D.psiForm I a' r (σ ∘ i.succAbove) ω :
              ⋀[D.B I]^a' Ω[D.B I⁄k]) :
            ExteriorAlgebra (D.B I) Ω[D.B I⁄k]) =
        ∑ i : Fin (r + 2), (-1 : ℤ) ^ i.1 •
          exteriorParity k (D.B I)
            (psiAlt (D.φ I) (D.h I) (a' + r) ω r (σ ∘ i.succAbove)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hz, smul_comm, ← D.coe_psiForm_of_le I hle (σ ∘ i.succAbove) ω]
      congr 1
      exact (exteriorParity_mem_exteriorPower k (D.B I)
        (D.psiForm I a' r (σ ∘ i.succAbove) ω)).symm
    rw [h2]
    cases a' with
    | zero =>
      simp only [Submodule.coe_zero]
      rw [psiAlt_eq_zero_of_lt (D.φ I) (D.h I) (0 + r) ω (r + 1) σ (by omega), map_zero] at hcoc
      exact hcoc
    | succ a =>
      change deRhamAlgDiff k (D.B I)
        (D.psiForm I a (r + 1) σ ((by omega : a + 1 + r = a + (r + 1)) ▸ ω)).1 + _ = 0
      rw [D.coe_psiForm_of_le I (by omega)]
      have hcast : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (z : ⋀[D.B' I]^n₁ Ω[D.B' I⁄k]),
          psiAlt (D.φ I) (D.h I) n₂ (hn ▸ z) (r + 1) σ =
            psiAlt (D.φ I) (D.h I) n₁ z (r + 1) σ := by
        rintro _ _ rfl _; rfl
      rw [hcast (a + 1 + r) (a + (r + 1)) (by omega) ω]
      exact hcoc
  · have hzero : ∀ σ', D.psiForm I a' r σ' ω = 0 := fun σ' ↦ by
      simp [psiForm, dite_eq_right hle]
    simp only [hzero, zsmul_zero, Finset.sum_const_zero, add_zero]
    cases a' with
    | zero => rfl
    | succ a =>
      have hle' : ¬ a + (r + 1) ≤ d := by omega
      simp [psiForm, dite_eq_right hle']

lemma extFormHom_psiForm {I J : Idx N} (hIJ : I.1 ⊆ J.1) (a' r : ℕ)
    (σ : Fin (r + 1) → {u : Fin N // u ∈ I.1}) (ω : ⋀[D.B' I]^(a' + r) Ω[D.B' I⁄k]) :
    extFormHom (D.resB hIJ) a' (D.psiForm I a' r σ ω) =
      D.psiForm J a' r (fun j ↦ ⟨(σ j).1, hIJ (σ j).2⟩)
        (extFormHom (D.resB' hIJ) (a' + r) ω) := by
  by_cases hle : a' + r ≤ d
  · apply Subtype.ext
    rw [coe_extFormHom, D.coe_psiForm_of_le I hle, D.coe_psiForm_of_le J hle]
    exact extAlgHom_psiAlt (D.resB hIJ) (D.resB' hIJ) (D.res_comm hIJ)
      (fun u ↦ ⟨u.1, hIJ u.2⟩) (D.φ I) (D.h I) (D.φ J) (D.h J)
      (D.hφ_nat hIJ) (D.hh_nat hIJ) (a' + r) ω r σ
  · simp [psiForm, dite_eq_right hle]

/-- Restriction morphism on `K`-fibers `(⋀[B' I]^a Ω[B' I⁄k]) ⊗[B' I] M I`. -/
noncomputable def resK {I J : Idx N} (hIJ : I.1 ⊆ J.1) (a : ℕ) :
    ((⋀[D.B' I]^a Ω[D.B' I⁄k]) ⊗[D.B' I] D.M I) →+
      ((⋀[D.B' J]^a Ω[D.B' J⁄k]) ⊗[D.B' J] D.M J) := by
  let _ : Module (D.B' I) ((⋀[D.B' J]^a Ω[D.B' J⁄k]) ⊗[D.B' J] D.M J) :=
    Module.compHom _ (D.resB' hIJ).toRingHom
  let bil : ⋀[D.B' I]^a Ω[D.B' I⁄k] →ₗ[D.B' I] D.M I →ₗ[D.B' I]
      ((⋀[D.B' J]^a Ω[D.B' J⁄k]) ⊗[D.B' J] D.M J) :=
    { toFun := fun ω ↦
        { toFun := fun m ↦ extFormHom (D.resB' hIJ) a ω ⊗ₜ[D.B' J] D.resM hIJ m
          map_add' := fun m₁ m₂ ↦ by rw [map_add, TensorProduct.tmul_add]
          map_smul' := fun b' m ↦ by
            simp only [RingHom.id_apply, D.resM_smul, TensorProduct.tmul_smul]
            rfl }
      map_add' := fun ω₁ ω₂ ↦ LinearMap.ext fun m ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          TensorProduct.add_tmul]
      map_smul' := fun b' ω ↦ LinearMap.ext fun m ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          extFormHom_smul]
        rfl }
  exact (TensorProduct.lift bil).toAddMonoidHom

@[simp]
lemma resK_tmul {I J : Idx N} (hIJ : I.1 ⊆ J.1) (a : ℕ)
    (ω : ⋀[D.B' I]^a Ω[D.B' I⁄k]) (m : D.M I) :
    D.resK hIJ a (ω ⊗ₜ[D.B' I] m) =
      extFormHom (D.resB' hIJ) a ω ⊗ₜ[D.B' J] D.resM hIJ m := rfl

lemma resK_id (I : Idx N) (a : ℕ) (x : (⋀[D.B' I]^a Ω[D.B' I⁄k]) ⊗[D.B' I] D.M I) :
    D.resK (Finset.Subset.refl I.1) a x = x := by
  induction x with
  | tmul ω m =>
    rw [resK_tmul, D.resM_id]
    have hres : D.resB' (Finset.Subset.refl I.1) = AlgHom.id k (D.B' I) :=
      AlgHom.ext (D.resB'_id I)
    rw [hres, extFormHom_id]
  | add x y hx hy => rw [map_add, hx, hy]

lemma resK_comp {I J K : Idx N} (hIJ : I.1 ⊆ J.1) (hJK : J.1 ⊆ K.1) (a : ℕ)
    (x : (⋀[D.B' I]^a Ω[D.B' I⁄k]) ⊗[D.B' I] D.M I) :
    D.resK (hIJ.trans hJK) a x = D.resK hJK a (D.resK hIJ a x) := by
  induction x with
  | tmul ω m =>
    rw [resK_tmul, resK_tmul, resK_tmul, D.resM_comp hIJ hJK]
    have hres : D.resB' (hIJ.trans hJK) = (D.resB' hJK).comp (D.resB' hIJ) :=
      AlgHom.ext (D.resB'_comp hIJ hJK)
    rw [hres, extFormHom_comp]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Restriction morphism on `L`-fibers `(⋀[B I]^a Ω[B I⁄k]) ⊗[B' I] M I`. -/
noncomputable def resL {I J : Idx N} (hIJ : I.1 ⊆ J.1) (a : ℕ) :
    ((⋀[D.B I]^a Ω[D.B I⁄k]) ⊗[D.B' I] D.M I) →+
      ((⋀[D.B J]^a Ω[D.B J⁄k]) ⊗[D.B' J] D.M J) := by
  let _ : Module (D.B' I) ((⋀[D.B J]^a Ω[D.B J⁄k]) ⊗[D.B' J] D.M J) :=
    Module.compHom _ (D.resB' hIJ).toRingHom
  let bil : ⋀[D.B I]^a Ω[D.B I⁄k] →ₗ[D.B' I] D.M I →ₗ[D.B' I]
      ((⋀[D.B J]^a Ω[D.B J⁄k]) ⊗[D.B' J] D.M J) :=
    { toFun := fun ω ↦
        { toFun := fun m ↦ extFormHom (D.resB hIJ) a ω ⊗ₜ[D.B' J] D.resM hIJ m
          map_add' := fun m₁ m₂ ↦ by rw [map_add, TensorProduct.tmul_add]
          map_smul' := fun b' m ↦ by
            simp only [RingHom.id_apply, D.resM_smul, TensorProduct.tmul_smul]
            rfl }
      map_add' := fun ω₁ ω₂ ↦ LinearMap.ext fun m ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          TensorProduct.add_tmul]
      map_smul' := fun b' ω ↦ LinearMap.ext fun m ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [← algebraMap_smul (D.B I) b', extFormHom_smul, D.res_comm hIJ, algebraMap_smul]
        rfl }
  exact (TensorProduct.lift bil).toAddMonoidHom

@[simp]
lemma resL_tmul {I J : Idx N} (hIJ : I.1 ⊆ J.1) (a : ℕ)
    (ω : ⋀[D.B I]^a Ω[D.B I⁄k]) (m : D.M I) :
    D.resL hIJ a (ω ⊗ₜ[D.B' I] m) =
      extFormHom (D.resB hIJ) a ω ⊗ₜ[D.B' J] D.resM hIJ m := rfl

lemma resL_comp {I J K : Idx N} (hIJ : I.1 ⊆ J.1) (hJK : J.1 ⊆ K.1) (a : ℕ)
    (x : (⋀[D.B I]^a Ω[D.B I⁄k]) ⊗[D.B' I] D.M I) :
    D.resL (hIJ.trans hJK) a x = D.resL hJK a (D.resL hIJ a x) := by
  induction x with
  | tmul ω m =>
    rw [resL_tmul, resL_tmul, resL_tmul, D.resM_comp hIJ hJK]
    have hres : D.resB (hIJ.trans hJK) = (D.resB hJK).comp (D.resB hIJ) :=
      AlgHom.ext (D.resB_comp hIJ hJK)
    rw [hres, extFormHom_comp]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

lemma resL_dBLin {I J : Idx N} (hIJ : I.1 ⊆ J.1) (a : ℕ)
    (x : (⋀[D.B I]^a Ω[D.B I⁄k]) ⊗[D.B' I] D.M I) :
    D.resL hIJ (a + 1) (((D.dBLin I a).rTensor (D.M I)) x) =
      ((D.dBLin J a).rTensor (D.M J)) (D.resL hIJ a x) := by
  induction x with
  | tmul ω m =>
    change extFormHom (D.resB hIJ) (a + 1) (deRhamDiff k (D.B I) a ω) ⊗ₜ[D.B' J] D.resM hIJ m =
      deRhamDiff k (D.B J) a (extFormHom (D.resB hIJ) a ω) ⊗ₜ[D.B' J] D.resM hIJ m
    rw [extFormHom_deRhamDiff]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- `psiForm` tensored with `M I`. -/
noncomputable def psiFormTensor (I : Idx N) (a' r : ℕ)
    (σ : Fin (r + 1) → {u : Fin N // u ∈ I.1}) :
    ((⋀[D.B' I]^(a' + r) Ω[D.B' I⁄k]) ⊗[D.B' I] D.M I) →+
      ((⋀[D.B I]^a' Ω[D.B I⁄k]) ⊗[D.B' I] D.M I) :=
  ((D.psiForm I a' r σ).rTensor (D.M I)).toAddMonoidHom

lemma resL_psiFormTensor {I J : Idx N} (hIJ : I.1 ⊆ J.1) (a' r : ℕ)
    (σ : Fin (r + 1) → {u : Fin N // u ∈ I.1})
    (x : (⋀[D.B' I]^(a' + r) Ω[D.B' I⁄k]) ⊗[D.B' I] D.M I) :
    D.resL hIJ a' (D.psiFormTensor I a' r σ x) =
      D.psiFormTensor J a' r (fun j ↦ ⟨(σ j).1, hIJ (σ j).2⟩) (D.resK hIJ (a' + r) x) := by
  induction x with
  | tmul ω m =>
    change extFormHom (D.resB hIJ) a' (D.psiForm I a' r σ ω) ⊗ₜ[D.B' J] D.resM hIJ m =
      D.psiForm J a' r (fun j ↦ ⟨(σ j).1, hIJ (σ j).2⟩)
        (extFormHom (D.resB' hIJ) (a' + r) ω) ⊗ₜ[D.B' J] D.resM hIJ m
    rw [D.extFormHom_psiForm]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

lemma dBLin_psiFormTensor_zero (I : Idx N) (a : ℕ) (u : {u : Fin N // u ∈ I.1})
    (x : (⋀[D.B' I]^a Ω[D.B' I⁄k]) ⊗[D.B' I] D.M I) :
    ((D.dBLin I a).rTensor (D.M I)) (D.psiFormTensor I a 0 (fun _ ↦ u) x) = 0 := by
  induction x with
  | tmul ω m =>
    change D.dBLin I a (D.psiForm I a 0 (fun _ ↦ u) ω) ⊗ₜ[D.B' I] m = 0
    rw [D.dBLin_comp_psiForm_zero, TensorProduct.zero_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

lemma psiFormTensor_cocycle (I : Idx N) (a' r : ℕ)
    (σ : Fin (r + 2) → {u : Fin N // u ∈ I.1})
    (x : (⋀[D.B' I]^(a' + r) Ω[D.B' I⁄k]) ⊗[D.B' I] D.M I) :
    (match a' with
      | 0 => (0 : (⋀[D.B I]^0 Ω[D.B I⁄k]) ⊗[D.B' I] D.M I)
      | a + 1 => ((D.dBLin I a).rTensor (D.M I))
          (D.psiFormTensor I a (r + 1) σ ((by omega : a + 1 + r = a + (r + 1)) ▸ x))) +
      (-1 : ℤ) ^ a' • ∑ i : Fin (r + 2), (-1 : ℤ) ^ i.1 •
        D.psiFormTensor I a' r (σ ∘ i.succAbove) x = 0 := by
  cases a' with
  | zero =>
    dsimp only
    induction x with
    | tmul ω m =>
      let φ : (⋀[D.B I]^0 Ω[D.B I⁄k]) →+
          ((⋀[D.B I]^0 Ω[D.B I⁄k]) ⊗[D.B' I] D.M I) :=
        ((TensorProduct.mk (D.B' I) (⋀[D.B I]^0 Ω[D.B I⁄k]) (D.M I)).flip m).toAddMonoidHom
      have h0 := congrArg φ (D.psiForm_cocycle I 0 r σ ω)
      simp only [map_add, map_zero, map_zsmul, map_sum] at h0
      exact h0
    | add x y hx hy =>
      simp only [zero_add, map_add, smul_add, Finset.sum_add_distrib] at hx hy ⊢
      rw [hx, hy, add_zero]
  | succ a =>
    dsimp only
    induction x with
    | tmul ω m =>
      let φ : (⋀[D.B I]^(a + 1) Ω[D.B I⁄k]) →+
          ((⋀[D.B I]^(a + 1) Ω[D.B I⁄k]) ⊗[D.B' I] D.M I) :=
        ((TensorProduct.mk (D.B' I) (⋀[D.B I]^(a + 1) Ω[D.B I⁄k])
          (D.M I)).flip m).toAddMonoidHom
      have hcast : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (z : ⋀[D.B' I]^n₁ Ω[D.B' I⁄k]),
          (hn ▸ (z ⊗ₜ[D.B' I] m) : (⋀[D.B' I]^n₂ Ω[D.B' I⁄k]) ⊗[D.B' I] D.M I) =
            (hn ▸ z) ⊗ₜ[D.B' I] m := by
        rintro _ _ rfl _; rfl
      rw [hcast (a + 1 + r) (a + (r + 1)) (by omega) ω]
      have h0 := congrArg φ (D.psiForm_cocycle I (a + 1) r σ ω)
      simp only [map_add, map_zero, map_zsmul, map_sum] at h0
      exact h0
    | add x y hx hy =>
      have hcast : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂)
          (u v : (⋀[D.B' I]^n₁ Ω[D.B' I⁄k]) ⊗[D.B' I] D.M I),
          (hn ▸ (u + v) : (⋀[D.B' I]^n₂ Ω[D.B' I⁄k]) ⊗[D.B' I] D.M I) =
            (hn ▸ u) + (hn ▸ v) := by
        rintro _ _ rfl _ _; rfl
      rw [hcast (a + 1 + r) (a + (r + 1)) (by omega) x y]
      simp only [map_add, smul_add, Finset.sum_add_distrib]
      calc _ = (((D.dBLin I a).rTensor (D.M I))
              (D.psiFormTensor I a (r + 1) σ ((by omega : a + 1 + r = a + (r + 1)) ▸ x)) +
            (-1 : ℤ) ^ (a + 1) • ∑ i : Fin (r + 2), (-1 : ℤ) ^ i.1 •
              D.psiFormTensor I (a + 1) r (σ ∘ i.succAbove) x) +
          (((D.dBLin I a).rTensor (D.M I))
              (D.psiFormTensor I a (r + 1) σ ((by omega : a + 1 + r = a + (r + 1)) ▸ y)) +
            (-1 : ℤ) ^ (a + 1) • ∑ i : Fin (r + 2), (-1 : ℤ) ^ i.1 •
              D.psiFormTensor I (a + 1) r (σ ∘ i.succAbove) y) := by abel
        _ = 0 := by rw [hx, hy, add_zero]

lemma psiFormTensor_cocycle_zero (I : Idx N) (r : ℕ)
    (σ : Fin (r + 2) → {u : Fin N // u ∈ I.1})
    (x : (⋀[D.B' I]^(0 + r) Ω[D.B' I⁄k]) ⊗[D.B' I] D.M I) :
    (-1 : ℤ) ^ 0 • ∑ i : Fin (r + 2), (-1 : ℤ) ^ i.1 •
      D.psiFormTensor I 0 r (σ ∘ i.succAbove) x = 0 := by
  have h := D.psiFormTensor_cocycle I 0 r σ x
  rw [zero_add] at h
  exact h

lemma psiFormTensor_cocycle_succ (I : Idx N) (a r : ℕ)
    (σ : Fin (r + 2) → {u : Fin N // u ∈ I.1})
    (x : (⋀[D.B' I]^(a + 1 + r) Ω[D.B' I⁄k]) ⊗[D.B' I] D.M I) :
    ((D.dBLin I a).rTensor (D.M I))
        (D.psiFormTensor I a (r + 1) σ ((by omega : a + 1 + r = a + (r + 1)) ▸ x)) +
      (-1 : ℤ) ^ (a + 1) • ∑ i : Fin (r + 2), (-1 : ℤ) ^ i.1 •
        D.psiFormTensor I (a + 1) r (σ ∘ i.succAbove) x = 0 :=
  D.psiFormTensor_cocycle I (a + 1) r σ x

/-! ### 3. Double Complexes `K`, `L` and Filtered Quasi-Isomorphism `Ψ` -/

/-- Abstract Čech `d² = 0` for any functorial family of additive restriction maps on `Idx N`. -/
lemma cech_d_comp_d {F : Idx N → Type u} [∀ I, AddCommGroup (F I)]
    (res : ∀ {I J : Idx N}, I.1 ⊆ J.1 → F I →+ F J)
    (hcomp : ∀ {I J K : Idx N} (hIJ : I.1 ⊆ J.1) (hJK : J.1 ⊆ K.1) x,
      res (hIJ.trans hJK) x = res hJK (res hIJ x))
    (b : ℕ) (x : ∀ τ : Fin (b + 1) ↪o Fin N, F (supp τ)) (τ : Fin (b + 3) ↪o Fin N) :
    ∑ i : Fin (b + 3), (-1 : ℤ) ^ i.1 •
      res (supp_face_subset τ i)
        (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
          res (supp_face_subset (face τ i) j) (x (face (face τ i) j))) = 0 := by
  simp only [map_sum, map_zsmul, Finset.smul_sum, smul_smul, ← Finset.sum_product']
  let term : Fin (b + 3) × Fin (b + 2) → F (supp τ) := fun ij ↦
    ((-1 : ℤ) ^ ij.1.1 * (-1 : ℤ) ^ ij.2.1) •
      res ((supp_face_subset (face τ ij.1) ij.2).trans (supp_face_subset τ ij.1))
        (x (face (face τ ij.1) ij.2))
  have hrew : ∀ ij : Fin (b + 3) × Fin (b + 2),
      ((-1 : ℤ) ^ ij.1.1 * (-1 : ℤ) ^ ij.2.1) •
        res (supp_face_subset τ ij.1)
          (res (supp_face_subset (face τ ij.1) ij.2) (x (face (face τ ij.1) ij.2))) =
        term ij := fun ij ↦ by
    rw [← hcomp]
  simp_rw [hrew]
  rw [Finset.univ_product_univ]
  let S : Finset (Fin (b + 3) × Fin (b + 2)) := Finset.univ.filter fun ij ↦ ij.1.1 ≤ ij.2.1
  let T : Finset (Fin (b + 3) × Fin (b + 2)) := Finset.univ.filter fun ij ↦ ¬ ij.1.1 ≤ ij.2.1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ij : Fin (b + 3) × Fin (b + 2) ↦ ij.1.1 ≤ ij.2.1) term]
  change (∑ ij ∈ S, term ij) + (∑ ij ∈ T, term ij) = 0
  have hbij : ∑ ij ∈ S, term ij = ∑ ij ∈ T, -term ij := by
    refine Finset.sum_bij (fun ij h ↦ (ij.2.succ, ⟨ij.1.1, by
        have := (Finset.mem_filter.mp h).2; omega⟩))
      (fun ij h ↦ by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
        have := (Finset.mem_filter.mp h).2; omega)
      (fun ij₁ h₁ ij₂ h₂ heq ↦ by
        simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_succ] at heq
        exact Prod.ext (Fin.ext heq.2) (Fin.ext (by omega)))
      (fun ij h ↦ by
        have hlt : ij.2.1 < ij.1.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp h).2
        refine ⟨(⟨ij.2.1, by omega⟩, ⟨ij.1.1 - 1, by omega⟩), ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl))
      (fun ij h ↦ by
        have hle : ij.1.1 ≤ ij.2.1 := (Finset.mem_filter.mp h).2
        let i' : Fin (b + 2) := ⟨ij.1.1, by omega⟩
        have hsimplicial : face (face τ ij.1) ij.2 = face (face τ ij.2.succ) i' := by
          ext t
          dsimp [face, faceEmb, OrderEmbedding.ofStrictMono, i']
          congr 2
          change ij.1.succAbove (ij.2.succAbove t) = ij.2.succ.succAbove (i'.succAbove t)
          apply Fin.ext
          simp only [Fin.succAbove]
          split_ifs <;>
            simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, i'] at * <;> omega
        dsimp only [term]
        have hsign : (-1 : ℤ) ^ ij.1.1 * (-1 : ℤ) ^ ij.2.1 =
            -((-1 : ℤ) ^ ij.2.succ.1 * (-1 : ℤ) ^ i'.1) := by
          simp only [Fin.val_succ, i', pow_succ]; ring
        rw [hsign, neg_zsmul]
        congr 2
        have htrans : ∀ (τ₁ τ₂ : Fin (b + 1) ↪o Fin N) (heq : τ₁ = τ₂)
            (hs₁ : (supp τ₁).1 ⊆ (supp τ).1) (hs₂ : (supp τ₂).1 ⊆ (supp τ).1),
            res hs₁ (x τ₁) = res hs₂ (x τ₂) := by
          rintro _ _ rfl _ _; rfl
        exact htrans _ _ hsimplicial _ _)
  rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]

/-- The twisted double complex `K` with `dH = 0` and `dV = δ_Čech`. -/
noncomputable def K : DoubleComplex.{u} where
  X a b := ∀ τ : Fin (b + 1) ↪o Fin N,
    (⋀[D.B' (supp τ)]^a Ω[D.B' (supp τ)⁄k]) ⊗[D.B' (supp τ)] D.M (supp τ)
  instAddCommGroup _ _ := Pi.addCommGroup
  dH _ _ := 0
  dV a b :=
    { toFun := fun x τ ↦ ∑ i : Fin (b + 2), (-1 : ℤ) ^ i.1 •
        D.resK (supp_face_subset τ i) a (x (face τ i))
      map_zero' := by funext τ; simp
      map_add' := fun x y ↦ by funext τ; simp [map_add, smul_add, Finset.sum_add_distrib] }
  dH_dH _ _ _ := rfl
  dV_dV a b x := funext fun τ ↦
    cech_d_comp_d (fun h ↦ D.resK h a) (fun h₁ h₂ ↦ D.resK_comp h₁ h₂ a) b x τ
  dV_dH _ _ _ := by funext τ; simp

/-- The untwisted Čech–de Rham double complex `L` with `dH = d_B ⊗ id` and `dV = δ_Čech`. -/
noncomputable def L : DoubleComplex.{u} where
  X a b := ∀ τ : Fin (b + 1) ↪o Fin N,
    (⋀[D.B (supp τ)]^a Ω[D.B (supp τ)⁄k]) ⊗[D.B' (supp τ)] D.M (supp τ)
  instAddCommGroup _ _ := Pi.addCommGroup
  dH a b :=
    { toFun := fun y τ ↦ ((D.dBLin (supp τ) a).rTensor (D.M (supp τ))) (y τ)
      map_zero' := by funext τ; simp
      map_add' := fun x y ↦ by funext τ; simp }
  dV a b :=
    { toFun := fun y τ ↦ ∑ i : Fin (b + 2), (-1 : ℤ) ^ i.1 •
        D.resL (supp_face_subset τ i) a (y (face τ i))
      map_zero' := by funext τ; simp
      map_add' := fun x y ↦ by funext τ; simp [map_add, smul_add, Finset.sum_add_distrib] }
  dH_dH a b y := funext fun τ ↦ by
    change ((D.dBLin (supp τ) (a + 1)).rTensor _) (((D.dBLin (supp τ) a).rTensor _) (y τ)) = 0
    induction (y τ) with
    | tmul ω m =>
      change deRhamDiff k (D.B (supp τ)) (a + 1) (deRhamDiff k (D.B (supp τ)) a ω) ⊗ₜ _ = 0
      rw [deRhamDiff_comp_deRhamDiff, TensorProduct.zero_tmul]
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
  dV_dV a b y := funext fun τ ↦
    cech_d_comp_d (fun h ↦ D.resL h a) (fun h₁ h₂ ↦ D.resL_comp h₁ h₂ a) b y τ
  dV_dH a b y := funext fun τ ↦ by
    change ∑ i : Fin (b + 2), (-1 : ℤ) ^ i.1 •
        D.resL (supp_face_subset τ i) (a + 1)
          (((D.dBLin (supp (face τ i)) a).rTensor _) (y (face τ i))) =
      ((D.dBLin (supp τ) a).rTensor _)
        (∑ i : Fin (b + 2), (-1 : ℤ) ^ i.1 •
          D.resL (supp_face_subset τ i) a (y (face τ i)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, D.resL_dBLin]

/-- Underlying function of `psiTotalApp m`. -/
noncomputable def psiTotalFun (m : ℕ) (x : D.K.TotX m) : D.L.TotX m :=
  fun a' b' hab' τ ↦ ∑ r : Fin (b' + 1),
    D.psiFormTensor (supp τ) a' r.1 (frontVert r τ)
      (D.resK (backEmb_supp_le r τ) (a' + r.1)
        (x (a' + r.1) (b' - r.1) (by omega) (backEmb r τ)))

/-- Degree-`m` component of the global Deligne–Illusie morphism `Ψ : K.tot ⟶ L.tot`. -/
noncomputable def psiTotalApp (m : ℕ) : D.K.TotX m →+ D.L.TotX m where
  toFun := D.psiTotalFun m
  map_zero' := funext fun a' ↦ funext fun b' ↦ funext fun hab' ↦ funext fun τ ↦ by
    rw [DoubleComplex.totX_zero_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [DoubleComplex.totX_zero_apply]
    exact (congrArg (D.psiFormTensor (supp τ) a' r.1 (frontVert r τ))
      (map_zero (D.resK (backEmb_supp_le r τ) (a' + r.1)))).trans (map_zero _)
  map_add' x y := funext fun a' ↦ funext fun b' ↦ funext fun hab' ↦ funext fun τ ↦ by
    rw [DoubleComplex.totX_add_apply]
    refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans Finset.sum_add_distrib
    rw [DoubleComplex.totX_add_apply]
    exact (congrArg (D.psiFormTensor (supp τ) a' r.1 (frontVert r τ))
      (map_add (D.resK (backEmb_supp_le r τ) (a' + r.1)) _ _)).trans (map_add _ _ _)

/-- Transport helper for `resK` along equalities of simplices. -/
private lemma resK_simplex_congr {N' b₁ b₂ : ℕ} (F : ∀ a b, a + b = N' →
    ∀ τ : Fin (b + 1) ↪o Fin N,
      (⋀[D.B' (supp τ)]^a Ω[D.B' (supp τ)⁄k]) ⊗[D.B' (supp τ)] D.M (supp τ))
    {I : Idx N} {a : ℕ} (hb : b₁ = b₂) (h1 : a + b₁ = N') (h2 : a + b₂ = N')
    (τ₁ : Fin (b₁ + 1) ↪o Fin N) (τ₂ : Fin (b₂ + 1) ↪o Fin N)
    (hτ : ∀ j : Fin (b₁ + 1), τ₁ j = τ₂ ⟨j.1, by omega⟩)
    (hs₁ : (supp τ₁).1 ⊆ I.1) (hs₂ : (supp τ₂).1 ⊆ I.1) :
    D.resK hs₁ a (F a b₁ h1 τ₁) = D.resK hs₂ a (F a b₂ h2 τ₂) := by
  subst hb
  have heq : τ₁ = τ₂ := by ext j; exact congrArg Fin.val (hτ j)
  subst heq
  rfl

/-- Commutation `L.tot.d m (Ψ m x) = Ψ (m + 1) (K.tot.d m x)` for `b' = 0`. -/
private lemma psiTotalApp_comm_zero (m : ℕ) (x : D.K.TotX m) (a' : ℕ) (hab' : a' + 0 = m + 1)
    (τ : Fin 1 ↪o Fin N) :
    D.L.tot.d m (D.psiTotalApp m x) a' 0 hab' τ =
      D.psiTotalApp (m + 1) (D.K.tot.d m x) a' 0 hab' τ := by
  have ha : a' = m + 1 := by omega
  subst ha
  change D.L.totDApp m (D.psiTotalApp m x) (m + 1) 0 hab' τ = _
  rw [DoubleComplex.totDApp_zero_right]
  change ((D.dBLin (supp τ) m).rTensor _)
      (∑ r : Fin 1, D.psiFormTensor (supp τ) m r.1 (frontVert r τ)
        (D.resK (backEmb_supp_le r τ) (m + r.1)
          (x (m + r.1) (0 - r.1) (by omega) (backEmb r τ)))) =
    ∑ r : Fin 1, D.psiFormTensor (supp τ) (m + 1) r.1 (frontVert r τ)
      (D.resK (backEmb_supp_le r τ) (m + 1 + r.1)
        (D.K.totDApp m x (m + 1 + r.1) (0 - r.1) (by omega) (backEmb r τ)))
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Fin.val_zero, Nat.sub_zero, Nat.add_zero]
  have hf0 : frontVert (0 : Fin 1) τ =
      fun _ ↦ ⟨τ 0, Finset.mem_image_of_mem τ (Finset.mem_univ _)⟩ := by
    funext j; apply Subtype.ext; simp [frontVert, Fin.eq_zero j]
  have hL0 : ((D.dBLin (supp τ) m).rTensor _)
      (D.psiFormTensor (supp τ) m 0 (frontVert 0 τ)
        (D.resK (backEmb_supp_le 0 τ) m (x m 0 rfl (backEmb 0 τ)))) = 0 := by
    rw [hf0]
    exact D.dBLin_psiFormTensor_zero (supp τ) m
      ⟨τ 0, Finset.mem_image_of_mem τ (Finset.mem_univ _)⟩ _
  have hR0 : D.K.totDApp m x (m + 1) 0 rfl (backEmb 0 τ) = 0 := by
    rw [DoubleComplex.totDApp_zero_right]; rfl
  rw [hL0, hR0, map_zero, map_zero]

/-- Helper summand for the `i`-th face contribution in `psiTotalApp_comm_succ`. -/
private noncomputable def faceTerm (m : ℕ) (x : D.K.TotX m) (a' b : ℕ)
    (hab' : a' + (b + 1) = m + 1) (τ : Fin (b + 2) ↪o Fin N)
    (r : Fin (b + 1)) (i : Fin (b + 2)) :
    (⋀[D.B (supp τ)]^a' Ω[D.B (supp τ)⁄k]) ⊗[D.B' (supp τ)] D.M (supp τ) :=
  (-1 : ℤ) ^ (a' + i.1) •
    D.psiFormTensor (supp τ) a' r.1
      (fun t ↦ ⟨(frontVert r (face τ i) t).1,
        supp_face_subset τ i (frontVert r (face τ i) t).2⟩)
      (D.resK ((backEmb_supp_le r (face τ i)).trans (supp_face_subset τ i))
        (a' + r.1) (x (a' + r.1) (b - r.1) (by omega) (backEmb r (face τ i))))

/-- Helper value `resK (x (a' + r) (b - r) (backEmbSucc r τ))` in `psiTotalApp_comm_succ`. -/
private noncomputable def backSuccVal (m : ℕ) (x : D.K.TotX m) (a' b : ℕ)
    (hab' : a' + (b + 1) = m + 1) (τ : Fin (b + 2) ↪o Fin N) (r : Fin (b + 1)) :
    (⋀[D.B' (supp τ)]^(a' + r.1) Ω[D.B' (supp τ)⁄k]) ⊗[D.B' (supp τ)] D.M (supp τ) :=
  D.resK (backEmbSucc_supp_le r τ) (a' + r.1)
    (x (a' + r.1) (b - r.1) (by omega) (backEmbSucc r τ))

/-- Step 1 of `psiTotalApp_comm_succ`: expand `L.tot.d (Ψ x)` into horizontal and vertical sums. -/
private lemma psiTotalApp_comm_succ_LHS (m : ℕ) (x : D.K.TotX m) (a' b : ℕ)
    (hab' : a' + (b + 1) = m + 1) (τ : Fin (b + 2) ↪o Fin N) :
    D.L.tot.d m (D.psiTotalApp m x) a' (b + 1) hab' τ =
      (match a' with
        | 0 => (0 : (⋀[D.B (supp τ)]^0 Ω[D.B (supp τ)⁄k]) ⊗[D.B' (supp τ)] D.M (supp τ))
        | a + 1 => ∑ r : Fin (b + 1),
            ((D.dBLin (supp τ) a).rTensor (D.M (supp τ)))
              (D.psiFormTensor (supp τ) a (r.1 + 1) (frontVert r.succ τ)
                ((by omega : a + 1 + r.1 = a + (r.1 + 1)) ▸
                  D.backSuccVal m x (a + 1) b (by omega) τ r))) +
      ∑ r : Fin (b + 1), ∑ i : Fin (b + 2), D.faceTerm m x a' b hab' τ r i := by
  let I := supp τ
  change D.L.totDApp m (D.psiTotalApp m x) a' (b + 1) hab' τ = _
  have hV : (-1 : ℤ) ^ a' • D.L.dV a' b (D.psiTotalApp m x a' b (by omega)) τ =
      ∑ r : Fin (b + 1), ∑ i : Fin (b + 2), D.faceTerm m x a' b hab' τ r i := by
    change (-1 : ℤ) ^ a' • ∑ i : Fin (b + 2), (-1 : ℤ) ^ i.1 •
        D.resL (supp_face_subset τ i) a'
          (∑ r : Fin (b + 1), D.psiFormTensor (supp (face τ i)) a' r.1
            (frontVert r (face τ i))
            (D.resK (backEmb_supp_le r (face τ i)) (a' + r.1)
              (x (a' + r.1) (b - r.1) (by omega) (backEmb r (face τ i))))) = _
    simp only [map_sum, Finset.smul_sum, smul_smul, ← pow_add]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [D.resL_psiFormTensor, ← D.resK_comp]
    rfl
  cases a' with
  | zero =>
    rw [DoubleComplex.totDApp_zero_left, zero_add]
    simpa using hV
  | succ a =>
    rw [DoubleComplex.totDApp_succ_succ]
    refine congrArg₂ Add.add ?_ hV
    let H : Fin (b + 2) → (⋀[D.B I]^(a + 1) Ω[D.B I⁄k]) ⊗[D.B' I] D.M I := fun s ↦
      ((D.dBLin I a).rTensor (D.M I))
        (D.psiFormTensor I a s.1 (frontVert s τ)
          (D.resK (backEmb_supp_le s τ) (a + s.1)
            (x (a + s.1) (b + 1 - s.1) (by omega) (backEmb s τ))))
    change ((D.dBLin I a).rTensor (D.M I)) (∑ s : Fin (b + 2), _) = _
    rw [map_sum]
    change ∑ s : Fin (b + 2), H s = _
    rw [Fin.sum_univ_succ]
    have hf0 : frontVert (0 : Fin (b + 2)) τ =
        fun _ ↦ ⟨τ 0, Finset.mem_image_of_mem τ (Finset.mem_univ _)⟩ := by
      funext j; apply Subtype.ext; simp [frontVert, Fin.eq_zero j]
    have hs0 : H 0 = 0 := by
      dsimp only [H]
      rw [hf0]
      exact D.dBLin_psiFormTensor_zero I a
        ⟨τ 0, Finset.mem_image_of_mem τ (Finset.mem_univ _)⟩ _
    have hrest : (∑ r : Fin (b + 1), H r.succ) =
        ∑ r : Fin (b + 1), ((D.dBLin I a).rTensor (D.M I))
          (D.psiFormTensor I a (r.1 + 1) (frontVert r.succ τ)
            ((by omega : a + 1 + r.1 = a + (r.1 + 1)) ▸
              D.backSuccVal m x (a + 1) b (by omega) τ r)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [H, backSuccVal]
      apply congrArg ((D.dBLin I a).rTensor (D.M I))
      apply congrArg (D.psiFormTensor I a (r.1 + 1) (frontVert r.succ τ))
      have hgen : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (h1 : n₁ + (b - r.1) = m)
          (h2 : n₂ + (b - r.1) = m),
          (hn ▸ D.resK (backEmbSucc_supp_le r τ) n₁ (x n₁ (b - r.1) h1 (backEmbSucc r τ)) :
            (⋀[D.B' I]^n₂ Ω[D.B' I⁄k]) ⊗[D.B' I] D.M I) =
            D.resK (backEmbSucc_supp_le r τ) n₂ (x n₂ (b - r.1) h2 (backEmbSucc r τ)) := by
        rintro _ _ rfl _ _; rfl
      rw [hgen (a + 1 + r.1) (a + (r.1 + 1)) (by omega) (by omega) (by omega)]
      have hr : r.succ.1 = r.1 + 1 := Fin.val_succ r
      refine D.resK_simplex_congr x (Nat.succ_sub_succ_eq_sub b r.1) (by omega) (by omega)
        (backEmb r.succ τ) (backEmbSucc r τ) (fun j ↦ ?_) _ _
      change τ ⟨r.succ.1 + j.1, by omega⟩ = τ ⟨r.1 + 1 + j.1, by omega⟩
      exact congrArg τ (Fin.ext rfl)
    exact (congrArg (· + _) hs0).trans ((zero_add _).trans hrest)

/-- Transport a simplex along an equality of dimensions. -/
private def castSimplex {n₁ n₂ : ℕ} (h : n₁ = n₂) (τ : Fin (n₁ + 1) ↪o Fin N) :
    Fin (n₂ + 1) ↪o Fin N :=
  h ▸ τ

private lemma supp_castSimplex {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (τ : Fin (n₁ + 1) ↪o Fin N) :
    supp (castSimplex h τ) = supp τ := by
  subst h; rfl

private lemma int_pow_smul_smul {G : Type*} [AddCommGroup G] (a b : ℕ) (g : G) :
    (-1 : ℤ) ^ a • (-1 : ℤ) ^ b • g = (-1 : ℤ) ^ (a + b) • g := by
  rw [← mul_zsmul, ← pow_add]

private lemma neg_int_pow_smul {G : Type*} [AddCommGroup G] (a b : ℕ) (g : G) :
    -((-1 : ℤ) ^ (a + b) • g) = (-1 : ℤ) ^ a • (-1 : ℤ) ^ (b + 1) • g := by
  rw [int_pow_smul_smul, ← neg_zsmul]
  congr 1
  rw [← add_assoc, pow_succ]
  ring

private lemma zero_add_sub_sum {ι G : Type*} [AddCommGroup G] (s : Finset ι)
    (B C : ι → G) :
    (0 + ∑ r ∈ s, B r) - ∑ r ∈ s, C r = ∑ r ∈ s, (B r - C r) := by
  rw [zero_add, ← Finset.sum_sub_distrib]

private lemma supp_castSimplex_subset {I : Idx N} {c₀ c : ℕ} (he : c₀ = c + 1)
    (τ₀ : Fin (c₀ + 1) ↪o Fin N) (hs : (supp τ₀).1 ⊆ I.1) :
    (supp (castSimplex he τ₀)).1 ⊆ I.1 := by
  rw [supp_castSimplex]; exact hs

private lemma resK_totDApp_cast {I : Idx N} (m : ℕ) (x : D.K.TotX m) (k c₀ c : ℕ)
    (he : c₀ = c + 1) (hc : k + c₀ = m + 1)
    (τ₀ : Fin (c₀ + 1) ↪o Fin N) (hs₀ : (supp τ₀).1 ⊆ I.1) :
    D.resK hs₀ k (D.K.totDApp m x k c₀ hc τ₀) =
      (-1 : ℤ) ^ k • ∑ j : Fin (c + 2), (-1 : ℤ) ^ j.1 •
        D.resK ((supp_face_subset (castSimplex he τ₀) j).trans
          (supp_castSimplex_subset he τ₀ hs₀)) k
          (x k c (by omega) (face (castSimplex he τ₀) j)) := by
  subst he
  have hKtot : D.K.totDApp m x k (c + 1) hc τ₀ =
      (-1 : ℤ) ^ k • ∑ j : Fin (c + 2), (-1 : ℤ) ^ j.1 •
        D.resK (supp_face_subset τ₀ j) k (x k c (by omega) (face τ₀ j)) := by
    cases k with
    | zero =>
      rw [DoubleComplex.totDApp_zero_left]
      simp only [pow_zero, one_zsmul]
      rfl
    | succ a'' =>
      rw [DoubleComplex.totDApp_succ_succ]
      change D.K.dH a'' (c + 1) (x a'' (c + 1) (by omega)) τ₀ +
          (-1 : ℤ) ^ (a'' + 1) • D.K.dV (a'' + 1) c (x (a'' + 1) c (by omega)) τ₀ = _
      have hz : D.K.dH a'' (c + 1) (x a'' (c + 1) (by omega)) τ₀ = 0 := rfl
      rw [hz, zero_add]
      rfl
  rw [hKtot, map_zsmul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine (map_zsmul (D.resK hs₀ k) ((-1 : ℤ) ^ j.1) _).trans ?_
  exact congrArg ((-1 : ℤ) ^ j.1 • ·)
    (D.resK_comp (supp_face_subset τ₀ j) hs₀ k (x k c (by omega) (face τ₀ j))).symm

private lemma face_castSimplex_backEmb {b : ℕ} (τ : Fin (b + 2) ↪o Fin N) (r : Fin (b + 1))
    (j : Fin (b - r.1 + 2)) (t : Fin (b - r.1 + 1)) :
    face (castSimplex (show b + 1 - r.1 = (b - r.1) + 1 by omega)
      (backEmb r.castSucc τ)) j t =
      τ ⟨r.1 + (j.succAbove t).1, by omega⟩ := by
  have hgen : ∀ (c₀ c : ℕ) (he : c₀ = c + 1) (hbd : c₀ ≤ b + 1 - r.1)
      (τ₀ : Fin (c₀ + 1) ↪o Fin N)
      (hval : ∀ s : Fin (c₀ + 1), τ₀ s = τ ⟨r.1 + s.1, by omega⟩)
      (j : Fin (c + 2)) (t : Fin (c + 1)),
      face (castSimplex he τ₀) j t = τ ⟨r.1 + (j.succAbove t).1, by omega⟩ := by
    intro c₀ c he hbd τ₀ hval j t; subst he; exact hval (j.succAbove t)
  exact hgen (b + 1 - r.1) (b - r.1) (by omega) le_rfl (backEmb r.castSucc τ) (fun _ ↦ rfl) j t

private lemma psiTotalApp_comm_succ_RHS_jTerm (m : ℕ) (x : D.K.TotX m) (a' b : ℕ)
    (hab' : a' + (b + 1) = m + 1) (τ : Fin (b + 2) ↪o Fin N) (r : Fin (b + 1))
    (j : Fin (b - r.1 + 1)) :
    let hsub : b + 1 - r.1 = (b - r.1) + 1 := by omega
    let τc := castSimplex hsub (backEmb r.castSucc τ)
    let hsc : (supp τc).1 ⊆ (supp τ).1 :=
      supp_castSimplex_subset hsub (backEmb r.castSucc τ) (backEmb_supp_le r.castSucc τ)
    (-1 : ℤ) ^ (a' + r.1) • D.psiFormTensor (supp τ) a' r.1 (frontVert r.castSucc τ)
      ((-1 : ℤ) ^ j.succ.1 • D.resK ((supp_face_subset τc j.succ).trans hsc) (a' + r.1)
        (x (a' + r.1) (b - r.1) (by omega) (face τc j.succ))) =
      D.faceTerm m x a' b hab' τ r ⟨r.1 + (j.1 + 1), by omega⟩ := by
  intro hsub τc hsc
  let I := supp τ
  let i0 : Fin (b + 2) := ⟨r.1 + (j.1 + 1), by omega⟩
  have hexp : a' + r.1 + j.succ.1 = a' + i0.1 := by simp only [Fin.val_succ, i0]; omega
  have hsmul : (-1 : ℤ) ^ (a' + r.1) •
        D.psiFormTensor I a' r.1 (frontVert r.castSucc τ)
          ((-1 : ℤ) ^ j.succ.1 •
            D.resK ((supp_face_subset τc j.succ).trans hsc) (a' + r.1)
              (x (a' + r.1) (b - r.1) (by omega) (face τc j.succ))) =
      (-1 : ℤ) ^ (a' + i0.1) •
        D.psiFormTensor I a' r.1 (frontVert r.castSucc τ)
          (D.resK ((supp_face_subset τc j.succ).trans hsc) (a' + r.1)
            (x (a' + r.1) (b - r.1) (by omega) (face τc j.succ))) := by
    refine (congrArg _ (map_zsmul _ _ _)).trans ?_
    refine (int_pow_smul_smul (a' + r.1) j.succ.1 _).trans ?_
    exact congrArg (fun n ↦ (-1 : ℤ) ^ n • _) hexp
  refine hsmul.trans (congrArg ((-1 : ℤ) ^ (a' + i0.1) • ·) ?_)
  have hfront : frontVert r.castSucc τ =
      (fun t ↦ ⟨(frontVert r (face τ i0) t).1,
        supp_face_subset τ i0 (frontVert r (face τ i0) t).2⟩) := by
    funext t
    apply Subtype.ext
    have ht : t.1 ≤ r.1 := Nat.lt_succ_iff.mp t.2
    change τ ⟨t.1, by omega⟩ = τ (i0.succAbove ⟨t.1, by omega⟩)
    apply congrArg τ
    apply Fin.ext
    dsimp only
    have hlt : (⟨t.1, by omega⟩ : Fin (b + 1)).castSucc < i0 :=
      Fin.lt_def.mpr (by dsimp [i0]; omega)
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    rfl
  have hback : D.resK ((supp_face_subset τc j.succ).trans hsc) (a' + r.1)
        (x (a' + r.1) (b - r.1) (by omega) (face τc j.succ)) =
      D.resK ((backEmb_supp_le r (face τ i0)).trans (supp_face_subset τ i0)) (a' + r.1)
        (x (a' + r.1) (b - r.1) (by omega) (backEmb r (face τ i0))) := by
    refine D.resK_simplex_congr x rfl (by omega) (by omega) _
      (backEmb r (face τ i0)) (fun t ↦ ?_) _ _
    rw [face_castSimplex_backEmb τ r j.succ t]
    change τ ⟨r.1 + (j.succ.succAbove t).1, by omega⟩ =
      τ (i0.succAbove ⟨r.1 + t.1, by omega⟩)
    apply congrArg τ
    apply Fin.ext
    dsimp only
    by_cases ht : t.1 < j.1 + 1
    · have h1 : t.castSucc < j.succ := Fin.lt_def.mpr (by simpa using ht)
      have h2 : (⟨r.1 + t.1, by omega⟩ : Fin (b + 1)).castSucc < i0 :=
        Fin.lt_def.mpr (by dsimp [i0]; omega)
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
      rfl
    · have h1 : j.succ ≤ t.castSucc := Fin.le_def.mpr (by dsimp; omega)
      have h2 : i0 ≤ (⟨r.1 + t.1, by omega⟩ : Fin (b + 1)).castSucc :=
        Fin.le_def.mpr (by dsimp [i0]; omega)
      rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
      dsimp; omega
  exact congrArg₂ (fun σ z ↦ D.psiFormTensor I a' r.1 σ z) hfront hback

/-- Single-`r` term of `psiTotalApp_comm_succ_RHS`. -/
private lemma psiTotalApp_comm_succ_RHS_term (m : ℕ) (x : D.K.TotX m) (a' b : ℕ)
    (hab' : a' + (b + 1) = m + 1) (τ : Fin (b + 2) ↪o Fin N) (r : Fin (b + 1)) :
    D.psiFormTensor (supp τ) a' r.1 (frontVert r.castSucc τ)
      (D.resK (backEmb_supp_le r.castSucc τ) (a' + r.1)
        (D.K.totDApp m x (a' + r.1) (b + 1 - r.1) (by omega) (backEmb r.castSucc τ))) =
      (-1 : ℤ) ^ (a' + r.1) •
        D.psiFormTensor (supp τ) a' r.1 (frontVert r.castSucc τ)
          (D.backSuccVal m x a' b hab' τ r) +
      ∑ j : Fin (b - r.1 + 1), D.faceTerm m x a' b hab' τ r ⟨r.1 + (j.1 + 1), by omega⟩ := by
  let I := supp τ
  have hsub : b + 1 - r.1 = (b - r.1) + 1 := by omega
  let τc : Fin ((b - r.1) + 2) ↪o Fin N := castSimplex hsub (backEmb r.castSucc τ)
  have hsc : (supp τc).1 ⊆ I.1 :=
    supp_castSimplex_subset hsub (backEmb r.castSucc τ) (backEmb_supp_le r.castSucc τ)
  rw [D.resK_totDApp_cast m x (a' + r.1) (b + 1 - r.1) (b - r.1) hsub _
      (backEmb r.castSucc τ) (backEmb_supp_le r.castSucc τ),
    map_zsmul, map_sum, Finset.smul_sum]
  let J : Fin (b - r.1 + 2) → (⋀[D.B I]^a' Ω[D.B I⁄k]) ⊗[D.B' I] D.M I := fun j ↦
    (-1 : ℤ) ^ (a' + r.1) • D.psiFormTensor I a' r.1 (frontVert r.castSucc τ)
      ((-1 : ℤ) ^ j.1 • D.resK ((supp_face_subset τc j).trans hsc) (a' + r.1)
        (x (a' + r.1) (b - r.1) (by omega) (face τc j)))
  change ∑ j : Fin (b - r.1 + 2), J j = _
  rw [Fin.sum_univ_succ]
  have hJ0 : J 0 = (-1 : ℤ) ^ (a' + r.1) •
      D.psiFormTensor I a' r.1 (frontVert r.castSucc τ)
        (D.backSuccVal m x a' b hab' τ r) := by
    dsimp only [J, backSuccVal]
    apply congrArg ((-1 : ℤ) ^ (a' + r.1) • ·)
    apply congrArg (D.psiFormTensor I a' r.1 (frontVert r.castSucc τ))
    have h0 : (-1 : ℤ) ^ (0 : Fin (b - r.1 + 2)).1 = 1 := pow_zero (-1 : ℤ)
    refine (congrArg (· • _) h0).trans ((one_zsmul _).trans ?_)
    refine D.resK_simplex_congr x rfl (by omega) (by omega) _ (backEmbSucc r τ)
      (fun t ↦ ?_) _ _
    rw [face_castSimplex_backEmb τ r 0 t]
    change τ ⟨r.1 + (Fin.succAbove 0 t).1, by omega⟩ = τ ⟨r.1 + 1 + t.1, by omega⟩
    apply congrArg τ
    apply Fin.ext
    dsimp only
    rw [Fin.succAbove_zero]
    dsimp; omega
  have hJrest : (∑ j : Fin (b - r.1 + 1), J j.succ) =
      ∑ j : Fin (b - r.1 + 1),
        D.faceTerm m x a' b hab' τ r ⟨r.1 + (j.1 + 1), by omega⟩ :=
    Finset.sum_congr rfl fun j _ ↦ D.psiTotalApp_comm_succ_RHS_jTerm m x a' b hab' τ r j
  exact congrArg₂ Add.add hJ0 hJrest

/-- Step 2 of `psiTotalApp_comm_succ`: expand `Ψ (K.tot.d x)`. -/
private lemma psiTotalApp_comm_succ_RHS (m : ℕ) (x : D.K.TotX m) (a' b : ℕ)
    (hab' : a' + (b + 1) = m + 1) (τ : Fin (b + 2) ↪o Fin N) :
    D.psiTotalApp (m + 1) (D.K.tot.d m x) a' (b + 1) hab' τ =
      ∑ r : Fin (b + 1),
        ((-1 : ℤ) ^ (a' + r.1) •
          D.psiFormTensor (supp τ) a' r.1 (frontVert r.castSucc τ)
            (D.backSuccVal m x a' b hab' τ r) +
         ∑ j : Fin (b - r.1 + 1),
           D.faceTerm m x a' b hab' τ r ⟨r.1 + (j.1 + 1), by omega⟩) := by
  let I := supp τ
  let S : Fin (b + 2) → (⋀[D.B I]^a' Ω[D.B I⁄k]) ⊗[D.B' I] D.M I := fun s ↦
    D.psiFormTensor I a' s.1 (frontVert s τ)
      (D.resK (backEmb_supp_le s τ) (a' + s.1)
        (D.K.totDApp m x (a' + s.1) (b + 1 - s.1) (by omega) (backEmb s τ)))
  change ∑ s : Fin (b + 2), S s = _
  rw [Fin.sum_univ_castSucc]
  have hlast : S (Fin.last (b + 1)) = 0 := by
    dsimp only [S]
    have hzero : ∀ (c₁ c₂ : ℕ) (hc : c₁ + c₂ = m + 1) (hc2 : c₂ = 0)
        (τ₀ : Fin (c₂ + 1) ↪o Fin N), D.K.totDApp m x c₁ c₂ hc τ₀ = 0 := by
      intro c₁ c₂ hc hc2 τ₀
      subst hc2
      have hc1 : c₁ = m + 1 := by omega
      subst hc1
      rw [DoubleComplex.totDApp_zero_right]; rfl
    have hsub0 : b + 1 - (Fin.last (b + 1)).1 = 0 := by simp
    rw [hzero _ _ _ hsub0 _, map_zero, map_zero]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun r _ ↦ D.psiTotalApp_comm_succ_RHS_term m x a' b hab' τ r

private lemma psiTotalApp_comm_succ_split_iTerm (m : ℕ) (x : D.K.TotX m) (a' b : ℕ)
    (hab' : a' + (b + 1) = m + 1) (τ : Fin (b + 2) ↪o Fin N) (r : Fin (b + 1))
    (i : Fin (r.1 + 1)) :
    D.faceTerm m x a' b hab' τ r (Fin.castLE (by omega) i) =
      (-1 : ℤ) ^ a' • (-1 : ℤ) ^ i.castSucc.1 •
        D.psiFormTensor (supp τ) a' r.1 ((frontVert r.succ τ) ∘ i.castSucc.succAbove)
          (D.backSuccVal m x a' b hab' τ r) := by
  let i0 : Fin (b + 2) := Fin.castLE (by omega) i
  change (-1 : ℤ) ^ (a' + i0.1) •
      D.psiFormTensor (supp τ) a' r.1
        (fun t ↦ ⟨(frontVert r (face τ i0) t).1,
          supp_face_subset τ i0 (frontVert r (face τ i0) t).2⟩)
        (D.resK ((backEmb_supp_le r (face τ i0)).trans (supp_face_subset τ i0)) (a' + r.1)
          (x (a' + r.1) (b - r.1) (by omega) (backEmb r (face τ i0)))) = _
  rw [int_pow_smul_smul]
  apply congrArg ((-1 : ℤ) ^ (a' + i.1) • ·)
  have hfront : (fun t ↦ ⟨(frontVert r (face τ i0) t).1,
        supp_face_subset τ i0 (frontVert r (face τ i0) t).2⟩) =
      (frontVert r.succ τ) ∘ i.castSucc.succAbove := by
    funext t
    apply Subtype.ext
    change τ (i0.succAbove ⟨t.1, by omega⟩) = τ ⟨(i.castSucc.succAbove t).1, by omega⟩
    apply congrArg τ
    apply Fin.ext
    dsimp only
    by_cases ht : t.1 < i.1
    · have h1 : (⟨t.1, by omega⟩ : Fin (b + 1)).castSucc < i0 :=
        Fin.lt_def.mpr (by simpa [i0] using ht)
      have h2 : t.castSucc < i.castSucc := Fin.lt_def.mpr (by simpa using ht)
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
      rfl
    · have h1 : i0 ≤ (⟨t.1, by omega⟩ : Fin (b + 1)).castSucc :=
        Fin.le_def.mpr (by dsimp [i0]; omega)
      have h2 : i.castSucc ≤ t.castSucc := Fin.le_def.mpr (by dsimp; omega)
      rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
      rfl
  have hback : D.resK ((backEmb_supp_le r (face τ i0)).trans (supp_face_subset τ i0)) (a' + r.1)
        (x (a' + r.1) (b - r.1) (by omega) (backEmb r (face τ i0))) =
      D.backSuccVal m x a' b hab' τ r := by
    refine D.resK_simplex_congr x rfl (by omega) (by omega) _ (backEmbSucc r τ)
      (fun t ↦ ?_) _ _
    change τ (i0.succAbove ⟨r.1 + t.1, by omega⟩) = τ ⟨r.1 + 1 + t.1, by omega⟩
    apply congrArg τ
    apply Fin.ext
    have hle : i0 ≤ (⟨r.1 + t.1, by omega⟩ : Fin (b + 1)).castSucc :=
      Fin.le_def.mpr (by dsimp [i0]; omega)
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    dsimp; omega
  exact congrArg₂ (fun σ z ↦ D.psiFormTensor (supp τ) a' r.1 σ z) hfront hback

/-- Step 3 of `psiTotalApp_comm_succ`: cancel the tail of `faceTerm` and regroup into the
alternating sum over `Fin (r.1 + 2)`. -/
private lemma psiTotalApp_comm_succ_split (m : ℕ) (x : D.K.TotX m) (a' b : ℕ)
    (hab' : a' + (b + 1) = m + 1) (τ : Fin (b + 2) ↪o Fin N) (r : Fin (b + 1)) :
    (∑ i : Fin (b + 2), D.faceTerm m x a' b hab' τ r i) -
      ((-1 : ℤ) ^ (a' + r.1) •
        D.psiFormTensor (supp τ) a' r.1 (frontVert r.castSucc τ)
          (D.backSuccVal m x a' b hab' τ r) +
       ∑ j : Fin (b - r.1 + 1), D.faceTerm m x a' b hab' τ r ⟨r.1 + (j.1 + 1), by omega⟩) =
      (-1 : ℤ) ^ a' • ∑ i : Fin (r.1 + 2), (-1 : ℤ) ^ i.1 •
        D.psiFormTensor (supp τ) a' r.1 ((frontVert r.succ τ) ∘ i.succAbove)
          (D.backSuccVal m x a' b hab' τ r) := by
  let G : Fin (b + 2) → _ := D.faceTerm m x a' b hab' τ r
  let e : Fin ((r.1 + 1) + (b - r.1 + 1)) ≃ Fin (b + 2) := finCongr (by omega)
  have hpart : ∑ i : Fin (b + 2), G i =
      (∑ i : Fin (r.1 + 1), G (Fin.castLE (by omega) i)) +
      (∑ j : Fin (b - r.1 + 1), G ⟨r.1 + (j.1 + 1), by omega⟩) := by
    rw [← Equiv.sum_comp e G, Fin.sum_univ_add]
    have h1 : (∑ i : Fin (r.1 + 1), G (e (Fin.castAdd (b - r.1 + 1) i))) =
        ∑ i : Fin (r.1 + 1), G (Fin.castLE (by omega) i) :=
      Finset.sum_congr rfl fun i _ ↦ congrArg G (Fin.ext rfl)
    have h2 : (∑ j : Fin (b - r.1 + 1), G (e (Fin.natAdd (r.1 + 1) j))) =
        ∑ j : Fin (b - r.1 + 1), G ⟨r.1 + (j.1 + 1), by omega⟩ :=
      Finset.sum_congr rfl fun j _ ↦ congrArg G (Fin.ext (by dsimp [e]; omega))
    exact congrArg₂ Add.add h1 h2
  change (∑ i : Fin (b + 2), G i) -
    (_ + ∑ j : Fin (b - r.1 + 1), G ⟨r.1 + (j.1 + 1), by omega⟩) = _
  rw [hpart, add_sub_add_right_eq_sub, Finset.smul_sum, Fin.sum_univ_castSucc (n := r.1 + 1),
    sub_eq_add_neg]
  have hL : (∑ i : Fin (r.1 + 1), G (Fin.castLE (by omega) i)) =
      ∑ i : Fin (r.1 + 1), (-1 : ℤ) ^ a' • (-1 : ℤ) ^ i.castSucc.1 •
        D.psiFormTensor (supp τ) a' r.1 ((frontVert r.succ τ) ∘ i.castSucc.succAbove)
          (D.backSuccVal m x a' b hab' τ r) :=
    Finset.sum_congr rfl fun i _ ↦ D.psiTotalApp_comm_succ_split_iTerm m x a' b hab' τ r i
  have hR : -((-1 : ℤ) ^ (a' + r.1) •
        D.psiFormTensor (supp τ) a' r.1 (frontVert r.castSucc τ)
          (D.backSuccVal m x a' b hab' τ r)) =
      (-1 : ℤ) ^ a' • (-1 : ℤ) ^ (Fin.last (r.1 + 1)).1 •
        D.psiFormTensor (supp τ) a' r.1 ((frontVert r.succ τ) ∘ (Fin.last (r.1 + 1)).succAbove)
          (D.backSuccVal m x a' b hab' τ r) := by
    have hfr : frontVert r.castSucc τ =
        (frontVert r.succ τ) ∘ (Fin.last (r.1 + 1)).succAbove := by
      funext t; apply Subtype.ext; simp [frontVert, Fin.succAbove_last]
    exact (neg_int_pow_smul a' r.1 _).trans
      (congrArg (fun f ↦ (-1 : ℤ) ^ a' • (-1 : ℤ) ^ (Fin.last (r.1 + 1)).1 •
        D.psiFormTensor (supp τ) a' r.1 f (D.backSuccVal m x a' b hab' τ r)) hfr)
  exact congrArg₂ Add.add hL hR

private lemma sum_add_sum_sub_sum {ι G : Type*} [AddCommGroup G] (s : Finset ι)
    (A B C : ι → G) :
    (∑ r ∈ s, A r) + (∑ r ∈ s, B r) - ∑ r ∈ s, C r =
      ∑ r ∈ s, (A r + (B r - C r)) := by
  rw [add_sub_assoc, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

/-- Commutation `L.tot.d m (Ψ m x) = Ψ (m + 1) (K.tot.d m x)` for `b' = b + 1`. -/
private lemma psiTotalApp_comm_succ (m : ℕ) (x : D.K.TotX m) (a' b : ℕ)
    (hab' : a' + (b + 1) = m + 1) (τ : Fin (b + 2) ↪o Fin N) :
    D.L.tot.d m (D.psiTotalApp m x) a' (b + 1) hab' τ =
      D.psiTotalApp (m + 1) (D.K.tot.d m x) a' (b + 1) hab' τ := by
  rw [D.psiTotalApp_comm_succ_LHS m x a' b hab' τ,
    D.psiTotalApp_comm_succ_RHS m x a' b hab' τ]
  apply sub_eq_zero.mp
  cases a' with
  | zero =>
    refine (zero_add_sub_sum Finset.univ _ _).trans (Finset.sum_eq_zero fun r _ ↦ ?_)
    exact (D.psiTotalApp_comm_succ_split m x 0 b hab' τ r).trans
      (D.psiFormTensor_cocycle_zero (supp τ) r.1 (frontVert r.succ τ)
        (D.backSuccVal m x 0 b hab' τ r))
  | succ a =>
    refine (sum_add_sum_sub_sum Finset.univ _ _ _).trans (Finset.sum_eq_zero fun r _ ↦ ?_)
    exact (congrArg (_ + ·) (D.psiTotalApp_comm_succ_split m x (a + 1) b hab' τ r)).trans
      (D.psiFormTensor_cocycle_succ (supp τ) a r.1 (frontVert r.succ τ)
        (D.backSuccVal m x (a + 1) b hab' τ r))

/-- The global Deligne–Illusie total cochain morphism `Ψ : K.tot ⟶ L.tot`. -/
noncomputable def psiTotal : CochainHom D.K.tot D.L.tot where
  f := D.psiTotalApp
  comm m x := funext fun a' ↦ funext fun b' ↦ funext fun hab' ↦ funext fun τ ↦ by
    cases b' with
    | zero => exact D.psiTotalApp_comm_zero m x a' hab' τ
    | succ b => exact D.psiTotalApp_comm_succ m x a' b hab' τ

/-- `psiTotal` preserves the decreasing vertical filtration `F^{q₀}` (`b ≥ q₀`). -/
lemma psiTotal_preserves_filt (q₀ m : ℕ) (x : D.K.TotX m)
    (hx : ∀ a b h, b < q₀ → x a b h = 0) :
    ∀ a' b' hab', b' < q₀ → D.psiTotal.f m x a' b' hab' = 0 := by
  intro a' b' hab' hb'
  funext τ
  change ∑ r : Fin (b' + 1), D.psiFormTensor (supp τ) a' r.1 (frontVert r τ)
      (D.resK (backEmb_supp_le r τ) (a' + r.1)
        (x (a' + r.1) (b' - r.1) (by omega) (backEmb r τ))) = 0
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hzero : x (a' + r.1) (b' - r.1) (by omega) (backEmb r τ) = 0 := by
    rw [hx (a' + r.1) (b' - r.1) (by omega) (by omega)]; rfl
  rw [hzero, map_zero, map_zero]

/-- **Main Theorem of `CechCartier`**: the Deligne–Illusie morphism `Ψ : K.tot ⟶ L.tot` is a
quasi-isomorphism. -/
theorem isQuasiIso_psiTotal : D.psiTotal.IsQuasiIso := by
  have hKN : ∀ a b, N ≤ b → Subsingleton (D.K.X a b) := fun a b hb ↦
    ⟨fun f g ↦ funext fun τ ↦ by
      have hcard := Fintype.card_le_of_injective τ τ.injective
      simp only [Fintype.card_fin] at hcard
      omega⟩
  have hLN : ∀ a b, N ≤ b → Subsingleton (D.L.X a b) := fun a b hb ↦
    ⟨fun f g ↦ funext fun τ ↦ by
      have hcard := Fintype.card_le_of_injective τ τ.injective
      simp only [Fintype.card_fin] at hcard
      omega⟩
  refine DoubleComplex.isQuasiIso_of_rowGraded_isQuasiIso hKN hLN D.psiTotal
    D.psiTotal_preserves_filt fun q₀ _ ↦ ?_
  let rowH := DoubleComplex.rowGradedHom D.psiTotal D.psiTotal_preserves_filt q₀
  have hrow_eval : ∀ (a : ℕ) (z : D.K.X a q₀) (τ : Fin (q₀ + 1) ↪o Fin N),
      rowH.f a z τ =
        ((exteriorWedgeMap (D.φ (supp τ)
            ⟨τ 0, Finset.mem_image_of_mem τ (Finset.mem_univ _)⟩) a).rTensor
          (D.M (supp τ))) (z τ) := by
    intro a z τ
    let u0 : {u : Fin N // u ∈ (supp τ).1} :=
      ⟨τ 0, Finset.mem_image_of_mem τ (Finset.mem_univ 0)⟩
    change ∑ r : Fin (q₀ + 1), D.psiFormTensor (supp τ) a r.1 (frontVert r τ)
        (D.resK (backEmb_supp_le r τ) (a + r.1)
          (D.K.totSingle a q₀ z (a + r.1) (q₀ - r.1) (by omega) (backEmb r τ))) = _
    rw [Finset.sum_eq_single (0 : Fin (q₀ + 1))]
    · have hsing : D.K.totSingle a q₀ z (a + (0 : Fin (q₀ + 1)).1)
          (q₀ - (0 : Fin (q₀ + 1)).1) (by omega) = z :=
        D.K.totSingle_apply_self a q₀ z
      rw [hsing]
      have hback : backEmb (0 : Fin (q₀ + 1)) τ = τ := by
        ext j
        change (τ ⟨0 + j.1, _⟩).1 = (τ j).1
        congr 2; apply Fin.ext; simp
      have hres : D.resK (backEmb_supp_le (0 : Fin (q₀ + 1)) τ) a
          (z (backEmb (0 : Fin (q₀ + 1)) τ)) = z τ := by
        have htrans : ∀ (τ₁ : Fin (q₀ + 1) ↪o Fin N) (he : τ₁ = τ)
            (hs : (supp τ₁).1 ⊆ (supp τ).1), D.resK hs a (z τ₁) = z τ := by
          intro τ₁ he hs
          subst he
          exact D.resK_id (supp τ₁) a (z τ₁)
        exact htrans _ hback _
      have hfront : frontVert (0 : Fin (q₀ + 1)) τ = fun _ ↦ u0 := by
        funext j; apply Subtype.ext; simp [frontVert, u0, Fin.eq_zero j]
      change D.psiFormTensor (supp τ) a 0 (frontVert 0 τ)
        (D.resK (backEmb_supp_le 0 τ) a (z (backEmb 0 τ))) = _
      rw [hres, hfront]
      change ((D.psiForm (supp τ) a 0 (fun _ ↦ u0)).rTensor (D.M (supp τ))) (z τ) = _
      rw [D.psiForm_zero_eq_exteriorWedgeMap (supp τ) a u0]
    · intro r _ hr
      have hr0 : r.1 ≠ 0 := fun h ↦ hr (Fin.ext h)
      have hzero : D.K.totSingle a q₀ z (a + r.1) (q₀ - r.1) (by omega) (backEmb r τ) = 0 := by
        rw [D.K.totSingle_apply_ne a q₀ z (by omega) (Or.inl (by omega))]; rfl
      rw [hzero, map_zero, map_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hfiber : ∀ τ : Fin (q₀ + 1) ↪o Fin N,
      let I := supp τ
      let u : {u : Fin N // u ∈ I.1} := ⟨τ 0, Finset.mem_image_of_mem τ (Finset.mem_univ _)⟩
      let Cτ : CochainComplex0.{u} :=
        { X := fun a ↦ (⋀[D.B' I]^a Ω[D.B' I⁄k]) ⊗[D.B' I] D.M I
          d := fun _ ↦ 0
          d_comp_d := fun _ _ ↦ rfl }
      let Dτ : CochainComplex0.{u} :=
        { X := fun a ↦ (⋀[D.B I]^a Ω[D.B I⁄k]) ⊗[D.B' I] D.M I
          d := fun a ↦ ((D.dBLin I a).rTensor (D.M I)).toAddMonoidHom
          d_comp_d := fun a y ↦ by
            change ((D.dBLin I (a + 1)).rTensor _) (((D.dBLin I a).rTensor _) y) = 0
            induction y with
            | tmul ω m =>
              change deRhamDiff k (D.B I) (a + 1) (deRhamDiff k (D.B I) a ω) ⊗ₜ _ = 0
              rw [deRhamDiff_comp_deRhamDiff, TensorProduct.zero_tmul]
            | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero] }
      let Φτ : CochainHom Cτ Dτ :=
        { f := fun a ↦ ((exteriorWedgeMap (D.φ I u) a).rTensor (D.M I)).toAddMonoidHom
          comm := fun a y ↦ by
            change ((D.dBLin I a).rTensor _) (((exteriorWedgeMap (D.φ I u) a).rTensor _) y) = 0
            rw [← D.psiForm_zero_eq_exteriorWedgeMap I a u]
            exact D.dBLin_psiFormTensor_zero I a u y }
      Φτ.IsQuasiIso := fun τ ↦
    isQuasiIso_exteriorWedgeMap_rTensor D.hk (D.w (supp τ)) (D.hw (supp τ))
      (D.hF (supp τ)) (D.η (supp τ)) (D.hη (supp τ))
      (D.φ (supp τ) ⟨τ 0, Finset.mem_image_of_mem τ (Finset.mem_univ _)⟩)
      (D.hφ_d (supp τ) _) (D.hφ_coord (supp τ) _) (D.M (supp τ))
  intro a
  constructor
  · intro x hx hrowx
    cases a with
    | zero =>
      funext τ
      have hτ := (hfiber τ 0).inj (x τ) rfl (by
        have h0 := congrFun hrowx τ
        rw [hrow_eval 0 x τ] at h0
        exact h0)
      exact hτ
    | succ a' =>
      have hex : ∀ τ : Fin (q₀ + 1) ↪o Fin N,
          ∃ w : (⋀[D.B' (supp τ)]^a' Ω[D.B' (supp τ)⁄k]) ⊗[D.B' (supp τ)] D.M (supp τ),
            (0 : _) = x τ := fun τ ↦ by
        obtain ⟨u, hu⟩ := hrowx
        exact (hfiber τ (a' + 1)).inj (x τ) rfl ⟨u τ, by
          have h0 := congrFun hu τ
          rw [hrow_eval (a' + 1) x τ] at h0
          exact h0⟩
      refine ⟨0, funext fun τ ↦ ?_⟩
      obtain ⟨_, hw⟩ := hex τ
      exact hw
  · intro y hy
    cases a with
    | zero =>
      have hsurj : ∀ τ : Fin (q₀ + 1) ↪o Fin N,
          ∃ xτ : (⋀[D.B' (supp τ)]^0 Ω[D.B' (supp τ)⁄k]) ⊗[D.B' (supp τ)]
            D.M (supp τ),
            y τ - ((exteriorWedgeMap (D.φ (supp τ)
              ⟨τ 0, Finset.mem_image_of_mem τ (Finset.mem_univ _)⟩) 0).rTensor _)
              xτ = 0 := by
        intro τ
        obtain ⟨xτ, _, hdiff⟩ := (hfiber τ 0).surj (y τ) (congrFun hy τ)
        exact ⟨xτ, hdiff⟩
      choose x hx using hsurj
      refine ⟨x, rfl, funext fun τ ↦ ?_⟩
      change y τ - rowH.f 0 x τ = 0
      rw [hrow_eval 0 x τ]
      exact hx τ
    | succ a' =>
      have hsurj : ∀ τ : Fin (q₀ + 1) ↪o Fin N,
          ∃ xτ : (⋀[D.B' (supp τ)]^(a' + 1) Ω[D.B' (supp τ)⁄k]) ⊗[D.B' (supp τ)]
            D.M (supp τ),
            ∃ uτ, ((D.dBLin (supp τ) a').rTensor _) uτ =
              y τ - ((exteriorWedgeMap (D.φ (supp τ)
                ⟨τ 0, Finset.mem_image_of_mem τ (Finset.mem_univ _)⟩) (a' + 1)).rTensor _)
                xτ := by
        intro τ
        obtain ⟨xτ, _, hdiff⟩ := (hfiber τ (a' + 1)).surj (y τ) (congrFun hy τ)
        exact ⟨xτ, hdiff⟩
      choose x hx using hsurj
      choose u hu using hx
      refine ⟨x, rfl, ⟨u, funext fun τ ↦ ?_⟩⟩
      change ((D.dBLin (supp τ) a').rTensor _) (u τ) = y τ - rowH.f (a' + 1) x τ
      rw [hrow_eval (a' + 1) x τ]
      exact hu τ

/-- **Column Acyclicity Transfer**: if every column `L.colComplex a` is acyclic in degree `b` for
all `a + b = m`, then every column `K.colComplex a` is acyclic in degree `b` for all `a + b = m`.
-/
theorem acyclicAt_K_col_of_L_cols (m : ℕ)
    (hL : ∀ a b, a + b = m → (D.L.colComplex a).AcyclicAt b) :
    ∀ a b, a + b = m → (D.K.colComplex a).AcyclicAt b := by
  have hLtot : D.L.tot.AcyclicAt m := DoubleComplex.acyclicAt_tot_of_columns D.L m hL
  have hKtot : D.K.tot.AcyclicAt m :=
    CochainHom.acyclicAt_of_isQuasiIsoAt D.psiTotal (D.isQuasiIso_psiTotal m) hLtot
  intro a b hab
  exact DoubleComplex.acyclicAt_col_of_dH_zero D.K (fun _ _ _ ↦ rfl) a b (hab ▸ hKtot)

end CechCartierAtlas

end CechCartier

end AlgebraicGeometry.NoriConnectivityLefschetz
