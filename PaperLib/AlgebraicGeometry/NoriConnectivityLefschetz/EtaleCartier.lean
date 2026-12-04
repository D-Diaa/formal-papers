/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.DoubleComplex
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.PolyCartier
public import PaperLib.RingTheory.Frobenius.Perfect.Etale
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Etale.Kaehler
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Tactic.Ring

/-!
# Étale Transfer of the Split Cartier Homotopy Equivalence

This module transfers the polynomial split Cartier homotopy equivalence along any étale
coordinate map `η : MvPolynomial (Fin d) k →ₐ[k] B` over a perfect field `k` of characteristic
`p`, and proves via basis telescoping that any `B'`-linear `φ : Ω[B'⁄k] →ₗ[B'] Ω[B⁄k]`
with `d ∘ φ = 0` and `φ(dt'_j) = t_j^{p-1} dt_j + d u_j` induces a quasi-isomorphism
`(Ω^•_{B'/k} ⊗_{B'} M, 0) ⟶ (Ω^•_{B/k} ⊗_{B'} M, d_B ⊗ id)` for any `B'`-module `M`.
-/

@[expose] public section

open scoped BigOperators TensorProduct

namespace AlgebraicGeometry.NoriConnectivityLefschetz

universe u

/-! ### 3. Split Homotopy Quasi-Isomorphism and Étale Transfer -/

section EtaleCartier

/-- A split chain homotopy equivalence from a zero-differential cochain complex is a
quasi-isomorphism in every degree. -/
theorem CochainHom.isQuasiIso_of_zero_split {C D : CochainComplex0.{u}}
    (hCd : ∀ n (x : C.X n), C.d n x = 0)
    (φ : CochainHom C D)
    (g : ∀ n, D.X n →+ C.X n)
    (h : ∀ n, D.X (n + 1) →+ D.X n)
    (hg_d : ∀ n (x : D.X n), g (n + 1) (D.d n x) = 0)
    (hg_φ : ∀ n (x : C.X n), g n (φ.f n x) = x)
    (hh0 : ∀ x : D.X 0, φ.f 0 (g 0 x) + h 0 (D.d 0 x) = x)
    (hh : ∀ n (x : D.X (n + 1)),
      φ.f (n + 1) (g (n + 1) x) + D.d n (h n x) + h (n + 1) (D.d (n + 1) x) = x) :
    φ.IsQuasiIso := by
  intro n
  refine ⟨?_, ?_⟩
  · intro x _ hcob
    cases n with
    | zero =>
      change x = 0
      change φ.f 0 x = 0 at hcob
      rw [← hg_φ 0 x, hcob, map_zero]
    | succ n =>
      obtain ⟨y, hy⟩ := hcob
      refine ⟨0, ?_⟩
      rw [hCd n 0]
      symm
      rw [← hg_φ (n + 1) x, ← hy, hg_d n y]
  · intro y hy
    refine ⟨g n y, hCd n (g n y), ?_⟩
    cases n with
    | zero =>
      change y - φ.f 0 (g 0 y) = 0
      have h0 := hh0 y
      rw [hy, map_zero, add_zero] at h0
      rw [h0, sub_self]
    | succ n =>
      refine ⟨h n y, ?_⟩
      have h1 := hh n y
      rw [hy, map_zero, add_zero] at h1
      exact eq_sub_of_add_eq' h1

/-- `B'`-linear exterior power map `⋀[B']^a Ω[B'⁄k] →ₗ[B'] ⋀[B]^a Ω[B⁄k]` induced by a
`B'`-linear map `φ : Ω[B'⁄k] →ₗ[B'] Ω[B⁄k]` (where `B'` acts on `B` and `⋀^a Ω[B⁄k]`
via `Algebra B' B`). -/
noncomputable def exteriorWedgeMap {k B' B : Type u} [CommRing k] [CommRing B'] [CommRing B]
    [Algebra k B'] [Algebra k B] [Algebra B' B] [IsScalarTower k B' B]
    (φ : Ω[B'⁄k] →ₗ[B'] Ω[B⁄k]) (a : ℕ) :
    ⋀[B']^a Ω[B'⁄k] →ₗ[B'] ⋀[B]^a Ω[B⁄k] :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v ↦ exteriorPower.ιMulti B a (φ ∘ v)
      map_update_add' := fun v i x y ↦ by
        have hcomp : φ ∘ Function.update v i (x + y) =
            Function.update (φ ∘ v) i (φ x + φ y) := by
          funext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        rw [hcomp, AlternatingMap.map_update_add]
        have h1 : φ ∘ Function.update v i x = Function.update (φ ∘ v) i (φ x) := by
          funext j; by_cases hji : j = i <;> simp [hji]
        have h2 : φ ∘ Function.update v i y = Function.update (φ ∘ v) i (φ y) := by
          funext j; by_cases hji : j = i <;> simp [hji]
        rw [h1, h2]
      map_update_smul' := fun v i r x ↦ by
        have hcomp : φ ∘ Function.update v i (r • x) =
            Function.update (φ ∘ v) i (algebraMap B' B r • φ x) := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [algebraMap_smul]
          · simp [hji]
        rw [hcomp, AlternatingMap.map_update_smul, algebraMap_smul]
        have h1 : φ ∘ Function.update v i x = Function.update (φ ∘ v) i (φ x) := by
          funext j; by_cases hji : j = i <;> simp [hji]
        rw [h1, RingHom.id_apply]
      map_eq_zero_of_eq' := fun v i j hv hij ↦
        AlternatingMap.map_eq_zero_of_eq _ _ (by simp [hv]) hij }

@[simp]
lemma exteriorWedgeMap_ιMulti {k B' B : Type u} [CommRing k] [CommRing B'] [CommRing B]
    [Algebra k B'] [Algebra k B] [Algebra B' B] [IsScalarTower k B' B]
    (φ : Ω[B'⁄k] →ₗ[B'] Ω[B⁄k]) (a : ℕ) (v : Fin a → Ω[B'⁄k]) :
    exteriorWedgeMap φ a (exteriorPower.ιMulti B' a v) = exteriorPower.ιMulti B a (φ ∘ v) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v

lemma exteriorWedgeMap_zero {k B' B : Type u} [CommRing k] [CommRing B'] [CommRing B]
    [Algebra k B'] [Algebra k B] [Algebra B' B] [IsScalarTower k B' B]
    (φ : Ω[B'⁄k] →ₗ[B'] Ω[B⁄k]) (b' : B') :
    exteriorWedgeMap φ 0 ((exteriorPower.zeroEquiv B' Ω[B'⁄k]).symm b') =
      (exteriorPower.zeroEquiv B Ω[B⁄k]).symm (algebraMap B' B b') := by
  have h0 : (exteriorPower.zeroEquiv B' Ω[B'⁄k]).symm b' =
      b' • exteriorPower.ιMulti B' 0 Fin.elim0 := by
    apply (exteriorPower.zeroEquiv B' Ω[B'⁄k]).injective
    simp [exteriorPower.zeroEquiv_ιMulti]
  rw [h0, map_smul, exteriorWedgeMap_ιMulti]
  apply (exteriorPower.zeroEquiv B Ω[B⁄k]).injective
  rw [← algebraMap_smul B b', map_smul, exteriorPower.zeroEquiv_ιMulti,
    LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- Telescoping difference of products in `ExteriorAlgebra B Ω[B⁄k]`:
if `w j = v j + D u j` with `d(ι (v j)) = 0` and `d(ι (w j)) = 0`, then
`∏ ι(w j) - ∏ ι(v j)` is an explicit `deRhamDiff` image of an `(a)`-form. -/
lemma exterior_telescope_exact {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]
    {a : ℕ} (v w : Fin (a + 1) → Ω[B⁄k]) (u : Fin (a + 1) → B)
    (hdiff : ∀ j, w j = v j + KaehlerDifferential.D k B (u j))
    (hdv : ∀ j, deRhamAlgDiff k B (ExteriorAlgebra.ι B (v j)) = 0) :
    ∃ ξ : ⋀[B]^a Ω[B⁄k],
      exteriorPower.ιMulti B (a + 1) w - exteriorPower.ιMulti B (a + 1) v =
        deRhamDiff k B a ξ := by
  have hdw : ∀ j, deRhamAlgDiff k B (ExteriorAlgebra.ι B (w j)) = 0 := by
    intro j; rw [hdiff j, map_add, map_add, hdv j, deRhamAlgDiff_ι_D, add_zero]
  have hind : ∀ (n : ℕ) (v' w' : Fin n → Ω[B⁄k]) (u' : Fin n → B),
      (∀ j, w' j = v' j + KaehlerDifferential.D k B (u' j)) →
      (∀ j, deRhamAlgDiff k B (ExteriorAlgebra.ι B (v' j)) = 0) →
      (∀ j, deRhamAlgDiff k B (ExteriorAlgebra.ι B (w' j)) = 0) →
      match n with
      | 0 => ExteriorAlgebra.ιMulti B 0 w' - ExteriorAlgebra.ιMulti B 0 v' = 0
      | m + 1 => ∃ ξ : ⋀[B]^m Ω[B⁄k],
          ExteriorAlgebra.ιMulti B (m + 1) w' - ExteriorAlgebra.ιMulti B (m + 1) v' =
            deRhamAlgDiff k B ξ.1 := by
    intro n
    induction n with
    | zero =>
      intro v' w' _ _ _ _
      simp [ExteriorAlgebra.ιMulti_zero_apply]
    | succ m ih =>
      intro v' w' u' hdiff' hdv' hdw'
      dsimp only
      have hsplit : ExteriorAlgebra.ιMulti B (m + 1) w' - ExteriorAlgebra.ιMulti B (m + 1) v' =
          ExteriorAlgebra.ι B (KaehlerDifferential.D k B (u' 0)) *
            ExteriorAlgebra.ιMulti B m (Matrix.vecTail v') +
          ExteriorAlgebra.ι B (w' 0) *
            (ExteriorAlgebra.ιMulti B m (Matrix.vecTail w') -
              ExteriorAlgebra.ιMulti B m (Matrix.vecTail v')) := by
        rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply, hdiff' 0,
          map_add]
        simp only [add_mul, mul_sub]
        abel
      have htail_d : deRhamAlgDiff k B
          (ExteriorAlgebra.ιMulti B m (Matrix.vecTail v')) = 0 := by
        have hgen : ∀ (r : ℕ) (z : Fin r → Ω[B⁄k]),
            (∀ j, deRhamAlgDiff k B (ExteriorAlgebra.ι B (z j)) = 0) →
            deRhamAlgDiff k B (ExteriorAlgebra.ιMulti B r z) = 0 := by
          intro r
          induction r with
          | zero =>
            intro z _
            rw [ExteriorAlgebra.ιMulti_zero_apply, ← map_one (algebraMap B _),
              deRhamAlgDiff_algebraMap, Derivation.map_one_eq_zero, map_zero]
          | succ r ihr =>
            intro z hz
            rw [ExteriorAlgebra.ιMulti_succ_apply, deRhamAlgDiff_mul, hz 0, zero_mul, zero_add,
              ihr (Matrix.vecTail z) (fun j ↦ hz j.succ), mul_zero]
        exact hgen m (Matrix.vecTail v') (fun j ↦ hdv' j.succ)
      let ξ₁ : ⋀[B]^m Ω[B⁄k] := u' 0 • exteriorPower.ιMulti B m (Matrix.vecTail v')
      have hξ₁ : deRhamAlgDiff k B ξ₁.1 =
          ExteriorAlgebra.ι B (KaehlerDifferential.D k B (u' 0)) *
            ExteriorAlgebra.ιMulti B m (Matrix.vecTail v') := by
        simp only [ξ₁, SetLike.val_smul, exteriorPower.ιMulti_apply_coe, deRhamAlgDiff_smul,
          htail_d, smul_zero, add_zero]
      cases m with
      | zero =>
        have htail0 := ih (Matrix.vecTail v') (Matrix.vecTail w') (Matrix.vecTail u')
          (fun j ↦ hdiff' j.succ) (fun j ↦ hdv' j.succ) (fun j ↦ hdw' j.succ)
        refine ⟨ξ₁, ?_⟩
        rw [hsplit, htail0, mul_zero, add_zero, hξ₁]
      | succ m' =>
        obtain ⟨ξ₂, hξ₂⟩ := ih (Matrix.vecTail v') (Matrix.vecTail w') (Matrix.vecTail u')
          (fun j ↦ hdiff' j.succ) (fun j ↦ hdv' j.succ) (fun j ↦ hdw' j.succ)
        let ξ₂' : ⋀[B]^(m' + 1) Ω[B⁄k] :=
          ⟨-(ExteriorAlgebra.ι B (w' 0) * ξ₂.1), Submodule.neg_mem _ (by
            have h1 : ExteriorAlgebra.ι B (w' 0) ∈ ⋀[B]^1 Ω[B⁄k] := by
              simp [ExteriorAlgebra.exteriorPower]
            have h2 := mul_mem_exteriorPower k B h1 ξ₂.2
            have h3 : 1 + m' = m' + 1 := by omega
            simpa [h3] using h2)⟩
        have hξ₂' : deRhamAlgDiff k B ξ₂'.1 =
            ExteriorAlgebra.ι B (w' 0) *
              (ExteriorAlgebra.ιMulti B (m' + 1) (Matrix.vecTail w') -
                ExteriorAlgebra.ιMulti B (m' + 1) (Matrix.vecTail v')) := by
          simp only [ξ₂', map_neg, deRhamAlgDiff_mul, hdw' 0, zero_mul, zero_add,
            exteriorParity_ι, neg_mul, neg_neg, hξ₂]
        refine ⟨ξ₁ + ξ₂', ?_⟩
        rw [hsplit, Submodule.coe_add, map_add, hξ₁, hξ₂']
  obtain ⟨ξ, hξ⟩ := hind (a + 1) v w u hdiff hdv hdw
  exact ⟨ξ, Subtype.ext (by simpa [exteriorPower.ιMulti_apply_coe] using hξ)⟩

section PerfectEtaleTransfer

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [ExpChar k p] (hk : (p : k) = 0)
  [PerfectRing k p] {d : ℕ}
variable {B B' : Type u} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
  [Algebra B' B] [IsScalarTower k B' B]

/-- Given a twisted ring isomorphism `w : B ≃+* B'` (`w(c • b) = c^p • w(b)`), relative
Frobenius `algebraMap B' B (w b) = b ^ p`, and étale coordinates `η : Poly k d →ₐ[k] B`,
build the twisted étale coordinates `η' : PolyTwist k d p →ₐ[k] B'`,
and the split chain homotopy quasi-isomorphism for any Frobenius-lift Cartier map `φ` tensored
with any `B'`-module `M`. -/
noncomputable def twistedEtaleCoords
    (w : B ≃+* B')
    (hw : ∀ c : k, w (algebraMap k B c) = algebraMap k B' (c ^ p))
    (η : Poly k d →ₐ[k] B) :
    PolyTwist k d p →ₐ[k] B' where
  toRingHom :=
    w.toRingHom.comp
      (η.toRingHom.comp
        ((MvPolynomial.mapEquiv (Fin d) (frobeniusEquiv k p).symm).toRingHom.comp
          (toPolyTwist k d p).symm.toRingHom))
  commutes' c := by
    change w (η (MvPolynomial.map ((frobeniusEquiv k p).symm : k →+* k) (MvPolynomial.C c))) =
      algebraMap k B' c
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, hw]
    have hpow : (((frobeniusEquiv k p).symm : k →+* k) c) ^ p = c := by
      change (frobeniusEquiv k p) ((frobeniusEquiv k p).symm c) = c
      exact (frobeniusEquiv k p).apply_symm_apply c
    rw [hpow]

omit hp [Algebra B' B] [IsScalarTower k B' B] in
lemma twistedEtaleCoords_X
    (w : B ≃+* B')
    (hw : ∀ c : k, w (algebraMap k B c) = algebraMap k B' (c ^ p))
    (η : Poly k d →ₐ[k] B) (j : Fin d) :
    twistedEtaleCoords w hw η (toPolyTwist k d p (MvPolynomial.X j)) =
      w (η (MvPolynomial.X j)) := by
  change w (η (MvPolynomial.map ((frobeniusEquiv k p).symm : k →+* k) (MvPolynomial.X j))) = _
  rw [MvPolynomial.map_X]

omit hp in
lemma twistedEtaleCoords_comm
    (w : B ≃+* B')
    (hw : ∀ c : k, w (algebraMap k B c) = algebraMap k B' (c ^ p))
    (hF : ∀ b : B, algebraMap B' B (w b) = b ^ p)
    (η : Poly k d →ₐ[k] B) (f : PolyTwist k d p) :
    algebraMap B' B (twistedEtaleCoords w hw η f) =
      η (algebraMap (PolyTwist k d p) (Poly k d) f) := by
  have h1 : (IsScalarTower.toAlgHom k B' B).comp (twistedEtaleCoords w hw η) =
      η.comp ((MvPolynomial.expand p).comp (toPolyTwist k d p).symm.toAlgHom) := by
    apply AlgHom.ext
    intro g
    obtain ⟨g, rfl⟩ := (toPolyTwist k d p).surjective g
    induction g using MvPolynomial.induction_on with
    | C c =>
      simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AlgEquiv.coe_toAlgHom,
        AlgEquiv.symm_apply_apply, MvPolynomial.expand_C]
      change algebraMap B' B (twistedEtaleCoords w hw η (algebraMap k (PolyTwist k d p) c)) =
        η (algebraMap k (Poly k d) c)
      rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
    | add g₁ g₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X g i hg =>
      simp only [map_mul, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at hg ⊢
      rw [hg, twistedEtaleCoords_X, hF]
      simp [MvPolynomial.expand_X]
  exact AlgHom.congr_fun h1 f

omit hp [Algebra B' B] [IsScalarTower k B' B] in
lemma twistedEtaleCoords_etale
    (w : B ≃+* B')
    (hw : ∀ c : k, w (algebraMap k B c) = algebraMap k B' (c ^ p))
    (η : Poly k d →ₐ[k] B) (hη : η.toRingHom.Etale) :
    (twistedEtaleCoords w hw η).toRingHom.Etale := by
  have h1 : ((MvPolynomial.mapEquiv (Fin d) (frobeniusEquiv k p).symm).toRingHom.comp
      (toPolyTwist k d p).symm.toRingHom).Etale :=
    RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.of_bijective (f := (toPolyTwist k d p).symm.toRingHom)
        (toPolyTwist k d p).symm.bijective)
      (RingHom.Etale.of_bijective
        (f := (MvPolynomial.mapEquiv (Fin d) (frobeniusEquiv k p).symm).toRingHom)
        (MvPolynomial.mapEquiv (Fin d) (frobeniusEquiv k p).symm).bijective)
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.stableUnderComposition _ _ h1 hη)
    (RingHom.Etale.of_bijective (f := w.toRingHom) w.bijective)

end PerfectEtaleTransfer

/-- Additive swap equivalence `A ⊗[R] B ≃+ B' ⊗[S] A` induced by ring isomorphisms
`e : R ≃+* S` and `w : B ≃+* B'`. -/
noncomputable def tensorTwistEquiv {R S A B B' : Type u}
    [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing B']
    [Algebra R A] [Algebra S A] [Algebra R B] [Algebra S B']
    (e : R ≃+* S) (w : B ≃+* B')
    (hA : ∀ r : R, algebraMap S A (e r) = algebraMap R A r)
    (hB : ∀ (r : R) (b : B), w (r • b) = e r • w b) :
    A ⊗[R] B ≃+ B' ⊗[S] A := by
  let _ : Module R (B' ⊗[S] A) := Module.compHom _ e.toRingHom
  let _ : SMulCommClass R R (B' ⊗[S] A) :=
    ⟨fun r₁ r₂ x ↦ by
      change e r₁ • (e r₂ • x) = e r₂ • (e r₁ • x)
      rw [smul_comm]⟩
  let Φ_bil : A →ₗ[R] B →ₗ[R] B' ⊗[S] A :=
    { toFun := fun q ↦
        { toFun := fun b ↦ w b ⊗ₜ[S] q
          map_add' := fun b₁ b₂ ↦ by rw [map_add, TensorProduct.add_tmul]
          map_smul' := fun r b ↦ by
            change w (r • b) ⊗ₜ[S] q = e r • (w b ⊗ₜ[S] q)
            rw [hB r b, TensorProduct.smul_tmul'] }
      map_add' := fun q₁ q₂ ↦ by ext b; simp [TensorProduct.tmul_add]
      map_smul' := fun r q ↦ by
        ext b
        change w b ⊗ₜ[S] (r • q) = e r • (w b ⊗ₜ[S] q)
        rw [← TensorProduct.tmul_smul]
        congr 1
        rw [Algebra.smul_def, Algebra.smul_def, hA r] }
  let Φ := TensorProduct.lift Φ_bil
  let _ : SMulCommClass R S A :=
    ⟨fun r s a ↦ by simp only [Algebra.smul_def]; ring⟩
  let Ψ_bil : B' →ₗ[S] A →ₗ[S] A ⊗[R] B :=
    { toFun := fun b' ↦
        { toFun := fun q ↦ q ⊗ₜ[R] w.symm b'
          map_add' := fun q₁ q₂ ↦ TensorProduct.add_tmul _ _ _
          map_smul' := fun s q ↦ by
            simp only [RingHom.id_apply]
            exact (TensorProduct.smul_tmul' s q (w.symm b')).symm }
      map_add' := fun b₁ b₂ ↦ by ext q; simp [TensorProduct.tmul_add]
      map_smul' := fun s b' ↦ by
        ext q
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        have hsb : w.symm (s • b') = e.symm s • w.symm b' := by
          apply w.injective
          rw [RingEquiv.apply_symm_apply, hB, RingEquiv.apply_symm_apply,
            RingEquiv.apply_symm_apply]
        rw [hsb, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
        congr 1
        rw [Algebra.smul_def, Algebra.smul_def, ← hA (e.symm s), RingEquiv.apply_symm_apply] }
  let Ψ := TensorProduct.lift Ψ_bil
  exact
    { toFun := Φ
      invFun := Ψ
      map_add' := map_add Φ
      left_inv := fun x ↦ by
        induction x with
        | tmul q b =>
          change q ⊗ₜ[R] w.symm (w b) = q ⊗ₜ[R] b
          rw [RingEquiv.symm_apply_apply]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      right_inv := fun x ↦ by
        induction x with
        | tmul b' q =>
          change w (w.symm b') ⊗ₜ[S] q = b' ⊗ₜ[S] q
          rw [RingEquiv.apply_symm_apply]
        | add x y hx hy => rw [map_add, map_add, hx, hy] }

/-- Base-change equivalence `(B' ⊗[P'] M) ≃ₗ[B'] (B ⊗[P] M)` induced by a ring equivalence
`eRing : B' ⊗[P'] P ≃ₐ[B'] B`. -/
private noncomputable def baseChangeEquivOfTensorEquiv {P' P B' B M : Type u}
    [CommRing P'] [CommRing P] [CommRing B'] [CommRing B]
    [Algebra P' P] [Algebra P' B'] [Algebra P' B] [Algebra B' B] [Algebra P B]
    [IsScalarTower P' B' B] [IsScalarTower P' P B]
    [AddCommGroup M] [Module P M] [Module P' M]
    (hAlgSmul : ∀ (p' : P') (m : M), algebraMap P' P p' • m = p' • m)
    (eRing : B' ⊗[P'] P ≃ₐ[B'] B)
    (heRing : ∀ (b' : B') (q : P),
      eRing (b' ⊗ₜ[P'] q) = algebraMap B' B b' * algebraMap P B q) :
    (B' ⊗[P'] M) ≃ₗ[B'] (B ⊗[P] M) := by
  have hsmul_comm : ∀ (q : P) (p' : P') (m : M), q • (p' • m) = p' • (q • m) := by
    intro q p' m
    rw [← hAlgSmul p' m, ← hAlgSmul p' (q • m), ← mul_smul, mul_comm q, mul_smul]
  have hsmul_assoc : ∀ (p' : P') (q : P) (m : M), (p' • q) • m = p' • (q • m) := by
    intro p' q m
    rw [Algebra.smul_def, mul_smul, hAlgSmul]
  have heRing_mul_q : ∀ (z : B' ⊗[P'] P) (q : P),
      eRing (z * ((1 : B') ⊗ₜ[P'] q)) = eRing z * algebraMap P B q := fun z q ↦ by
    rw [map_mul, heRing 1 q, map_one, one_mul]
  have heRing_symm_smul_q : ∀ (q : P) (b : B),
      eRing.symm (q • b) = eRing.symm b * ((1 : B') ⊗ₜ[P'] q) := fun q b ↦ by
    apply eRing.injective
    rw [AlgEquiv.apply_symm_apply, heRing_mul_q, AlgEquiv.apply_symm_apply, Algebra.smul_def,
      mul_comm]
  let fwd_bil : B' →ₗ[P'] M →ₗ[P'] (B ⊗[P] M) :=
    { toFun := fun b' ↦
        { toFun := fun m ↦ algebraMap B' B b' ⊗ₜ[P] m
          map_add' := fun m₁ m₂ ↦ TensorProduct.tmul_add _ _ _
          map_smul' := fun p' m ↦ by
            simp only [RingHom.id_apply]
            rw [← hAlgSmul p' m, ← TensorProduct.smul_tmul,
              TensorProduct.smul_tmul', Algebra.smul_def, Algebra.smul_def,
              ← IsScalarTower.algebraMap_apply P' P B] }
      map_add' := fun b₁ b₂ ↦ by ext m; simp [map_add, TensorProduct.add_tmul]
      map_smul' := fun p' b' ↦ by
        ext m
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [Algebra.smul_def, map_mul, TensorProduct.smul_tmul', Algebra.smul_def,
          ← IsScalarTower.algebraMap_apply P' B' B] }
  let fwd0 := TensorProduct.lift fwd_bil
  let bwdPair : (B' ⊗[P'] P) →ₗ[P'] M →ₗ[P'] (B' ⊗[P'] M) :=
    TensorProduct.lift
      { toFun := fun b' ↦
          { toFun := fun q ↦
              { toFun := fun m ↦ b' ⊗ₜ[P'] (q • m)
                map_add' := fun m₁ m₂ ↦ by rw [smul_add, TensorProduct.tmul_add]
                map_smul' := fun p' m ↦ by
                  simp only [RingHom.id_apply]
                  rw [hsmul_comm q p' m, TensorProduct.tmul_smul] }
            map_add' := fun q₁ q₂ ↦ by ext m; simp [add_smul, TensorProduct.tmul_add]
            map_smul' := fun p' q ↦ by
              ext m
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
              rw [hsmul_assoc p' q m, TensorProduct.tmul_smul] }
        map_add' := fun b₁ b₂ ↦ by ext q m; simp [TensorProduct.add_tmul]
        map_smul' := fun p' b' ↦ by
          ext q m
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          rw [TensorProduct.smul_tmul'] }
  have hbwdPair_mul_q : ∀ (z : B' ⊗[P'] P) (q : P) (m : M),
      bwdPair (z * ((1 : B') ⊗ₜ[P'] q)) m = bwdPair z (q • m) := fun z q m ↦ by
    induction z with
    | tmul b' r =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      change b' ⊗ₜ[P'] ((r * q) • m) = b' ⊗ₜ[P'] (r • (q • m))
      rw [mul_smul]
    | add z₁ z₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
  let mulRight (q : P) : M →ₗ[P'] M :=
    { toFun := (q • ·)
      map_add' := smul_add q
      map_smul' := fun p' m ↦ hsmul_comm q p' m }
  let actP (q : P) : (B' ⊗[P'] M) →ₗ[P'] (B' ⊗[P'] M) :=
    TensorProduct.map LinearMap.id (mulRight q)
  let _ : Module P (B' ⊗[P'] M) :=
    { smul := fun q x ↦ actP q x
      one_smul := fun x ↦ by
        induction x with
        | tmul b' m =>
          change b' ⊗ₜ[P'] ((1 : P) • m) = b' ⊗ₜ[P'] m
          rw [one_smul]
        | add x y hx hy =>
          change actP 1 (x + y) = x + y
          rw [map_add]; exact congrArg₂ (· + ·) hx hy
      mul_smul := fun q₁ q₂ x ↦ by
        induction x with
        | tmul b' m =>
          change b' ⊗ₜ[P'] ((q₁ * q₂) • m) = b' ⊗ₜ[P'] (q₁ • (q₂ • m))
          rw [mul_smul]
        | add x y hx hy =>
          change actP (q₁ * q₂) (x + y) = actP q₁ (actP q₂ (x + y))
          rw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) hx hy
      smul_zero := fun _ ↦ map_zero _
      smul_add := fun _ _ _ ↦ map_add _ _ _
      add_smul := fun q₁ q₂ x ↦ by
        induction x with
        | tmul b' m =>
          change b' ⊗ₜ[P'] ((q₁ + q₂) • m) =
            b' ⊗ₜ[P'] (q₁ • m) + b' ⊗ₜ[P'] (q₂ • m)
          rw [add_smul, TensorProduct.tmul_add]
        | add x y hx hy =>
          change actP (q₁ + q₂) (x + y) = actP q₁ (x + y) + actP q₂ (x + y)
          rw [map_add, map_add, map_add]
          rw [show actP (q₁ + q₂) x = actP q₁ x + actP q₂ x from hx,
            show actP (q₁ + q₂) y = actP q₁ y + actP q₂ y from hy]
          abel
      zero_smul := fun x ↦ by
        induction x with
        | tmul b' m =>
          change b' ⊗ₜ[P'] ((0 : P) • m) = 0
          rw [zero_smul, TensorProduct.tmul_zero]
        | add x y hx hy =>
          change actP 0 (x + y) = 0
          rw [map_add, show actP 0 x = 0 from hx, show actP 0 y = 0 from hy, add_zero] }
  let _ : SMulCommClass P P (B' ⊗[P'] M) :=
    ⟨fun q₁ q₂ x ↦ by
      induction x with
      | tmul b' m =>
        change b' ⊗ₜ[P'] (q₁ • (q₂ • m)) = b' ⊗ₜ[P'] (q₂ • (q₁ • m))
        rw [smul_comm]
      | add x y hx hy =>
        simp only [smul_add, hx, hy]⟩
  have hbwd_smul : ∀ (z : B' ⊗[P'] P) (q : P) (m : M),
      bwdPair z (q • m) = q • bwdPair z m := fun z q m ↦ by
    induction z with
    | tmul b' r =>
      change b' ⊗ₜ[P'] (r • (q • m)) = b' ⊗ₜ[P'] (q • (r • m))
      rw [smul_comm]
    | add z₁ z₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_apply, LinearMap.add_apply, smul_add, h₁, h₂]
  let bwd_bil : B →ₗ[P] M →ₗ[P] (B' ⊗[P'] M) :=
    { toFun := fun b ↦
        { toFun := fun m ↦ bwdPair (eRing.symm b) m
          map_add' := fun m₁ m₂ ↦ map_add _ _ _
          map_smul' := fun q m ↦ hbwd_smul (eRing.symm b) q m }
      map_add' := fun b₁ b₂ ↦ by ext m; simp [map_add]
      map_smul' := fun q b ↦ by
        ext m
        change bwdPair (eRing.symm (q • b)) m = q • bwdPair (eRing.symm b) m
        rw [heRing_symm_smul_q, hbwdPair_mul_q, hbwd_smul] }
  let bwd0 := TensorProduct.lift bwd_bil
  exact
    { toFun := fwd0
      invFun := bwd0
      map_add' := map_add fwd0
      map_smul' := fun b' z ↦ by
        induction z with
        | tmul c' m =>
          change algebraMap B' B (b' * c') ⊗ₜ[P] m = b' • (algebraMap B' B c' ⊗ₜ[P] m)
          rw [map_mul, TensorProduct.smul_tmul', Algebra.smul_def]
        | add x y hx hy =>
          simp only [RingHom.id_apply] at hx hy ⊢
          rw [smul_add, map_add, map_add, smul_add, hx, hy]
      left_inv := fun z ↦ by
        induction z with
        | tmul b' m =>
          have h1 : eRing.symm (algebraMap B' B b') = b' ⊗ₜ[P'] (1 : P) := by
            apply eRing.injective
            rw [AlgEquiv.apply_symm_apply, heRing b' 1, map_one, mul_one]
          change bwdPair (eRing.symm (algebraMap B' B b')) m = b' ⊗ₜ[P'] m
          rw [h1]
          change b' ⊗ₜ[P'] ((1 : P) • m) = b' ⊗ₜ[P'] m
          rw [one_smul]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      right_inv := fun z ↦ by
        induction z with
        | tmul b m =>
          change fwd0 (bwdPair (eRing.symm b) m) = b ⊗ₜ[P] m
          have hgen : ∀ u : B' ⊗[P'] P, fwd0 (bwdPair u m) = eRing u ⊗ₜ[P] m := fun u ↦ by
            induction u with
            | tmul c' q =>
              change algebraMap B' B c' ⊗ₜ[P] (q • m) = eRing (c' ⊗ₜ[P'] q) ⊗ₜ[P] m
              rw [heRing, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
            | add u₁ u₂ h₁ h₂ =>
              rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, map_add,
                TensorProduct.add_tmul]
          rw [hgen, AlgEquiv.apply_symm_apply]
        | add x y hx hy => rw [map_add, map_add, hx, hy] }

private lemma baseChangeEquivOfTensorEquiv_tmul {P' P B' B M : Type u}
    [CommRing P'] [CommRing P] [CommRing B'] [CommRing B]
    [Algebra P' P] [Algebra P' B'] [Algebra P' B] [Algebra B' B] [Algebra P B]
    [IsScalarTower P' B' B] [IsScalarTower P' P B]
    [AddCommGroup M] [Module P M] [Module P' M]
    (hAlgSmul : ∀ (p' : P') (m : M), algebraMap P' P p' • m = p' • m)
    (eRing : B' ⊗[P'] P ≃ₐ[B'] B)
    (heRing : ∀ (b' : B') (q : P),
      eRing (b' ⊗ₜ[P'] q) = algebraMap B' B b' * algebraMap P B q)
    (b' : B') (m : M) :
    baseChangeEquivOfTensorEquiv hAlgSmul eRing heRing (b' ⊗ₜ[P'] m) =
      algebraMap B' B b' ⊗ₜ[P] m := rfl

section PerfectEtaleTransfer

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [ExpChar k p] (hk : (p : k) = 0)
  [PerfectRing k p] {d : ℕ}
variable {B B' : Type u} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
  [Algebra B' B] [IsScalarTower k B' B]

/-- `B' ⊗[PolyTwist k d p] Poly k d ≃ₐ[B'] B` for étale `η : Poly k d →ₐ[k] B`, by
transporting `PaperLib.relativeFrobeniusAlgEquiv`. -/
noncomputable def etaleFrobeniusTensorEquiv
    (w : B ≃+* B')
    (hw : ∀ c : k, w (algebraMap k B c) = algebraMap k B' (c ^ p))
    (hF : ∀ b : B, algebraMap B' B (w b) = b ^ p)
    (η : Poly k d →ₐ[k] B) (hη : η.toRingHom.Etale) :
    let _ : Algebra (PolyTwist k d p) B' := (twistedEtaleCoords w hw η).toRingHom.toAlgebra
    B' ⊗[PolyTwist k d p] Poly k d ≃ₐ[B'] B := by
  let _ : Algebra (PolyTwist k d p) B' := (twistedEtaleCoords w hw η).toRingHom.toAlgebra
  let _ : Algebra (Poly k d) B := η.toRingHom.toAlgebra
  let _ : Algebra (PolyTwist k d p) B :=
    (η.toRingHom.comp (algebraMap (PolyTwist k d p) (Poly k d))).toAlgebra
  have hP : (p : Poly k d) = 0 := by rw [← map_natCast (algebraMap k (Poly k d)), hk, map_zero]
  have hEtPB : Algebra.Etale (Poly k d) B := RingHom.etale_algebraMap.mp hη
  have hTowerP' : IsScalarTower (PolyTwist k d p) B' B :=
    IsScalarTower.of_algebraMap_eq fun f ↦ (twistedEtaleCoords_comm w hw hF η f).symm
  have hTowerP : IsScalarTower (PolyTwist k d p) (Poly k d) B :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let μ : B' ⊗[PolyTwist k d p] Poly k d →ₐ[B'] B :=
    { toRingHom := (Algebra.TensorProduct.lift
        (IsScalarTower.toAlgHom (PolyTwist k d p) B' B)
        (IsScalarTower.toAlgHom (PolyTwist k d p) (Poly k d) B)
        (fun _ _ ↦ Commute.all _ _)).toRingHom
      commutes' := fun b' ↦ by
        rw [AlgHom.toRingHom_eq_coe]
        change Algebra.TensorProduct.lift
            (IsScalarTower.toAlgHom (PolyTwist k d p) B' B)
            (IsScalarTower.toAlgHom (PolyTwist k d p) (Poly k d) B)
            (fun _ _ ↦ Commute.all _ _) (b' ⊗ₜ[PolyTwist k d p] (1 : Poly k d)) =
          algebraMap B' B b'
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        rfl }
  have hμ_tmul : ∀ (b' : B') (q : Poly k d), μ (b' ⊗ₜ[PolyTwist k d p] q) =
      algebraMap B' B b' * η q := fun b' q ↦ rfl
  let R₀ := PaperLib.FrobeniusBase (Poly k d) p hP
  let ePR : R₀ ≃+* PolyTwist k d p :=
    (PaperLib.toFrobeniusBase (Poly k d) p hP).symm.trans
      ((MvPolynomial.mapEquiv (Fin d) (frobeniusEquiv k p)).trans
        (toPolyTwist k d p).toRingEquiv)
  have hePR_apply : ∀ g : Poly k d,
      ePR (PaperLib.toFrobeniusBase (Poly k d) p hP g) =
        toPolyTwist k d p (MvPolynomial.map (frobeniusEquiv k p) g) := fun g ↦ by
    simp [ePR]
  have hePR_P : ∀ r : R₀,
      algebraMap (PolyTwist k d p) (Poly k d) (ePR r) = algebraMap R₀ (Poly k d) r := by
    intro r
    obtain ⟨g, rfl⟩ := (PaperLib.toFrobeniusBase (Poly k d) p hP).surjective r
    rw [PaperLib.algebraMap_frobeniusBase_self, RingEquiv.symm_apply_apply, hePR_apply]
    change MvPolynomial.expand p
      ((toPolyTwist k d p).symm (toPolyTwist k d p (MvPolynomial.map (frobeniusEquiv k p) g))) =
      g ^ p
    rw [AlgEquiv.symm_apply_apply]
    induction g using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.map_C, MvPolynomial.expand_C, ← map_pow]
      rfl
    | add g₁ g₂ h₁ h₂ =>
      have hchar : CharP (Poly k d) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hP
      rw [map_add, map_add, h₁, h₂, add_pow_char]
    | mul_X g i hg =>
      rw [map_mul, map_mul, hg, MvPolynomial.map_X, MvPolynomial.expand_X, mul_pow]
  let B₀ := PaperLib.FrobeniusTwistFactor (Poly k d) B
  let eTw : B ≃+* B₀ := PaperLib.toFrobeniusTwistFactor (Poly k d) B
  let w₀ : B₀ ≃+* B' := eTw.symm.trans w
  have hePR_B : ∀ (r : R₀) (b₀ : B₀),
      w₀ (r • b₀) = ePR r • w₀ b₀ := by
    intro r b₀
    obtain ⟨g, rfl⟩ := (PaperLib.toFrobeniusBase (Poly k d) p hP).surjective r
    obtain ⟨b, rfl⟩ := eTw.surjective b₀
    change w (eTw.symm (PaperLib.toFrobeniusBase (Poly k d) p hP g • eTw b)) =
      ePR (PaperLib.toFrobeniusBase (Poly k d) p hP g) • w (eTw.symm (eTw b))
    rw [PaperLib.toFrobeniusBase_smul_frobeniusTwistFactor, eTw.symm_apply_apply,
      eTw.symm_apply_apply, Algebra.smul_def, map_mul, Algebra.smul_def, hePR_apply]
    congr 1
    change w (η g) = w (η (MvPolynomial.map ((frobeniusEquiv k p).symm : k →+* k)
      ((toPolyTwist k d p).symm (toPolyTwist k d p (MvPolynomial.map (frobeniusEquiv k p) g)))))
    rw [AlgEquiv.symm_apply_apply]
    congr 2
    rw [MvPolynomial.map_map]
    convert (MvPolynomial.map_id g).symm
    ext c
    simp
  let eSwap : Poly k d ⊗[R₀] B₀ ≃+ B' ⊗[PolyTwist k d p] Poly k d :=
    tensorTwistEquiv ePR w₀ hePR_P hePR_B
  have hcomp : ∀ x : Poly k d ⊗[R₀] B₀,
      μ (eSwap x) = PaperLib.relativeFrobeniusAlgEquiv (Poly k d) B p hP x := by
    intro x
    induction x with
    | tmul q b₀ =>
      obtain ⟨b, rfl⟩ := eTw.surjective b₀
      change μ (w (eTw.symm (eTw b)) ⊗ₜ[PolyTwist k d p] q) = _
      rw [eTw.symm_apply_apply, hμ_tmul, hF b, PaperLib.relativeFrobeniusAlgEquiv_tmul, mul_comm]
      rfl
    | add x y hx hy => simp [hx, hy]
  refine AlgEquiv.ofBijective μ ⟨?_, ?_⟩
  · intro x y hxy
    have h1 : μ (eSwap (eSwap.symm x)) = μ (eSwap (eSwap.symm y)) := by
      rw [eSwap.apply_symm_apply, eSwap.apply_symm_apply, hxy]
    rw [hcomp, hcomp] at h1
    have h2 := (PaperLib.relativeFrobeniusAlgEquiv (Poly k d) B p hP).injective h1
    rw [← eSwap.apply_symm_apply x, ← eSwap.apply_symm_apply y, h2]
  · intro b
    obtain ⟨z, hz⟩ := (PaperLib.relativeFrobeniusAlgEquiv (Poly k d) B p hP).surjective b
    exact ⟨eSwap z, (hcomp z).trans hz⟩

end PerfectEtaleTransfer

/-- Abstract base-change transfer of a split chain homotopy equivalence along module
equivalences `eS` and `eT`. -/
private lemma baseChange_homotopy_transfer {P' B' : Type u} [CommRing P'] [CommRing B']
    [Algebra P' B']
    {MS MT NS NT : ℕ → Type u}
    [∀ a, AddCommGroup (MS a)] [∀ a, Module P' (MS a)]
    [∀ a, AddCommGroup (MT a)] [∀ a, Module P' (MT a)]
    [∀ a, AddCommGroup (NS a)] [∀ a, Module B' (NS a)]
    [∀ a, AddCommGroup (NT a)] [∀ a, Module B' (NT a)]
    (eS : ∀ a, (B' ⊗[P'] MS a) ≃ₗ[B'] NS a)
    (eT : ∀ a, (B' ⊗[P'] MT a) ≃ₗ[B'] NT a)
    (dP : ∀ a, MT a →ₗ[P'] MT (a + 1))
    (dB : ∀ a, NT a →ₗ[B'] NT (a + 1))
    (hdiff : ∀ a, (dB a).comp (eT a).toLinearMap =
      (eT (a + 1)).toLinearMap.comp ((dP a).baseChange B'))
    (C : ∀ a, MS a →ₗ[P'] MT a)
    (π : ∀ a, MT a →ₗ[P'] MS a)
    (H : ∀ a, MT (a + 1) →ₗ[P'] MT a)
    (hπC : ∀ a, (π a).comp (C a) = LinearMap.id)
    (hπd : ∀ a, (π (a + 1)).comp (dP a) = 0)
    (hh0 : (C 0).comp (π 0) + (H 0).comp (dP 0) = LinearMap.id)
    (hhS : ∀ a, (C (a + 1)).comp (π (a + 1)) + (dP a).comp (H a) +
      (H (a + 1)).comp (dP (a + 1)) = LinearMap.id) :
    let CB : ∀ a, NS a →ₗ[B'] NT a := fun a ↦
      ((eT a).toLinearMap.comp ((C a).baseChange B')).comp (eS a).symm.toLinearMap
    let πB : ∀ a, NT a →ₗ[B'] NS a := fun a ↦
      ((eS a).toLinearMap.comp ((π a).baseChange B')).comp (eT a).symm.toLinearMap
    let HB : ∀ a, NT (a + 1) →ₗ[B'] NT a := fun a ↦
      ((eT a).toLinearMap.comp ((H a).baseChange B')).comp (eT (a + 1)).symm.toLinearMap
    (∀ a, (πB a).comp (CB a) = LinearMap.id) ∧
    (∀ a, (πB (a + 1)).comp (dB a) = 0) ∧
    ((CB 0).comp (πB 0) + (HB 0).comp (dB 0) = LinearMap.id) ∧
    (∀ a, (CB (a + 1)).comp (πB (a + 1)) + (dB a).comp (HB a) +
      (HB (a + 1)).comp (dB (a + 1)) = LinearMap.id) := by
  intro CB πB HB
  have htarget' : ∀ a, (eT (a + 1)).symm.toLinearMap.comp (dB a) =
      ((dP a).baseChange B').comp (eT a).symm.toLinearMap := fun a ↦
    LinearMap.ext fun y ↦ by
      have := LinearMap.congr_fun (hdiff a) ((eT a).symm y)
      simpa using congrArg (eT (a + 1)).symm this
  refine ⟨fun a ↦ LinearMap.ext fun x ↦ ?_, fun a ↦ LinearMap.ext fun y ↦ ?_,
    LinearMap.ext fun y ↦ ?_, fun a ↦ LinearMap.ext fun y ↦ ?_⟩
  · simp only [CB, πB, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
      LinearEquiv.symm_apply_apply]
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hπC a, LinearMap.baseChange_id,
      LinearMap.id_apply, LinearEquiv.apply_symm_apply]
  · simp only [πB, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply]
    have h1 := LinearMap.congr_fun (htarget' a) y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
    rw [h1, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hπd a,
      LinearMap.baseChange_zero, LinearMap.zero_apply, map_zero]
  · simp only [CB, πB, HB, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    have h1 := LinearMap.congr_fun (htarget' 0) y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
    rw [h1, ← map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, ← LinearMap.add_apply,
      ← LinearMap.baseChange_add, hh0, LinearMap.baseChange_id,
      LinearMap.id_apply, LinearEquiv.apply_symm_apply]
  · simp only [CB, πB, HB, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    have h1 := LinearMap.congr_fun (htarget' (a + 1)) y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
    have h2 := LinearMap.congr_fun (hdiff a) ((H a).baseChange B' ((eT (a + 1)).symm y))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h2
    rw [h1, h2, ← map_add, ← map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp, ← LinearMap.add_apply, ← LinearMap.add_apply,
      ← LinearMap.baseChange_add, ← LinearMap.baseChange_add, hhS a,
      LinearMap.baseChange_id, LinearMap.id_apply, LinearEquiv.apply_symm_apply]

private lemma polyCartier_zero_ιMulti (k : Type u) [Field k] (d p : ℕ) :
    polyCartier k d p 0 (exteriorPower.ιMulti (PolyTwist k d p) 0 Fin.elim0) =
      exteriorPower.ιMulti (Poly k d) 0 Fin.elim0 := by
  have h0 : exteriorPower.ιMulti (PolyTwist k d p) 0 Fin.elim0 =
      polyTwistExtBasis k d p 0 ⟨∅, Set.powersetCard.mem_iff.mpr rfl⟩ := by
    simp only [polyTwistExtBasis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    exact congrArg (exteriorPower.ιMulti (PolyTwist k d p) 0) (Subsingleton.elim _ _)
  rw [h0, polyCartier_extBasis]
  exact congrArg (exteriorPower.ιMulti (Poly k d) 0) (Subsingleton.elim _ _)

private noncomputable def etaleSourceEquiv {k : Type u} [Field k] {d p : ℕ}
    {B' : Type u} [CommRing B'] [Algebra k B']
    [Algebra (PolyTwist k d p) B'] [IsScalarTower k (PolyTwist k d p) B']
    [Algebra.Etale (PolyTwist k d p) B'] (a : ℕ) :
    (B' ⊗[PolyTwist k d p] ⋀[PolyTwist k d p]^a Ω[PolyTwist k d p⁄k]) ≃ₗ[B']
      ⋀[B']^a Ω[B'⁄k] :=
  (TauCeti.exteriorPower.equivBaseChange B' a).symm.trans
    ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (PolyTwist k d p) B').exteriorPower
      a)

private noncomputable def etaleTargetEquiv {k : Type u} [Field k] {d p : ℕ}
    {B B' : Type u} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
    [Algebra B' B] [IsScalarTower k B' B]
    [Algebra (PolyTwist k d p) B'] [Algebra (Poly k d) B] [Algebra (PolyTwist k d p) B]
    [IsScalarTower k (Poly k d) B] [IsScalarTower (PolyTwist k d p) B' B]
    [IsScalarTower (PolyTwist k d p) (Poly k d) B] [Algebra.Etale (Poly k d) B]
    (eRing : B' ⊗[PolyTwist k d p] Poly k d ≃ₐ[B'] B)
    (heRing : ∀ (b' : B') (q : Poly k d),
      eRing (b' ⊗ₜ[PolyTwist k d p] q) = algebraMap B' B b' * algebraMap (Poly k d) B q)
    (a : ℕ) :
    (B' ⊗[PolyTwist k d p] ⋀[Poly k d]^a Ω[Poly k d⁄k]) ≃ₗ[B'] ⋀[B]^a Ω[B⁄k] :=
  let eMid : (B' ⊗[PolyTwist k d p] ⋀[Poly k d]^a Ω[Poly k d⁄k]) ≃ₗ[B']
      (B ⊗[Poly k d] ⋀[Poly k d]^a Ω[Poly k d⁄k]) :=
    baseChangeEquivOfTensorEquiv (fun _ _ ↦ rfl) eRing heRing
  let step3 : (B ⊗[Poly k d] ⋀[Poly k d]^a Ω[Poly k d⁄k]) ≃ₗ[B'] ⋀[B]^a Ω[B⁄k] :=
    ((TauCeti.exteriorPower.equivBaseChange B a).symm.trans
      ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Poly k d) B).exteriorPower
        a)).restrictScalars B'
  eMid.trans step3

private lemma etaleTargetEquiv_tmul {k : Type u} [Field k] {d p : ℕ}
    {B B' : Type u} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
    [Algebra B' B] [IsScalarTower k B' B]
    [Algebra (PolyTwist k d p) B'] [Algebra (Poly k d) B] [Algebra (PolyTwist k d p) B]
    [IsScalarTower k (Poly k d) B] [IsScalarTower (PolyTwist k d p) B' B]
    [IsScalarTower (PolyTwist k d p) (Poly k d) B] [Algebra.Etale (Poly k d) B]
    (eRing : B' ⊗[PolyTwist k d p] Poly k d ≃ₐ[B'] B)
    (heRing : ∀ (b' : B') (q : Poly k d),
      eRing (b' ⊗ₜ[PolyTwist k d p] q) = algebraMap B' B b' * algebraMap (Poly k d) B q)
    (a : ℕ) (b' : B') (ω : ⋀[Poly k d]^a Ω[Poly k d⁄k]) :
    etaleTargetEquiv eRing heRing a (b' ⊗ₜ[PolyTwist k d p] ω) =
      b' • exteriorFormMap k (Poly k d) (C := B) a ω := by
  have hstep : ∀ y : ⋀[Poly k d]^a Ω[Poly k d⁄k],
      etaleTargetEquiv eRing heRing a (b' ⊗ₜ[PolyTwist k d p] y) =
        ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Poly k d) B).exteriorPower a)
          ((TauCeti.exteriorPower.equivBaseChange B a).symm
            (algebraMap B' B b' ⊗ₜ[Poly k d] y)) := fun y ↦ by
    simp only [etaleTargetEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
    rfl
  have hω : ω ∈
      Submodule.span (Poly k d) (Set.range (exteriorPower.ιMulti (Poly k d) a)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hω using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    rw [hstep, TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, map_smul,
      LinearEquiv.exteriorPower_apply_ιMulti, exteriorFormMap_ιMulti, algebraMap_smul]
    congr 2
    funext i
    simp [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul]
  | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, smul_zero]
  | add y z _ _ hy hz =>
    rw [TensorProduct.tmul_add, map_add, hy, hz, map_add, smul_add]
  | smul q y _ hy =>
    rw [hstep, ← TensorProduct.smul_tmul, ← algebraMap_smul B q, ← TensorProduct.smul_tmul',
      map_smul, map_smul, ← hstep y, hy, map_smul, ← algebraMap_smul B b',
      ← algebraMap_smul B b', ← algebraMap_smul B q, smul_comm (algebraMap (Poly k d) B q)]

private lemma etale_compare_zero {k : Type u} [Field k] {d p : ℕ}
    {B B' : Type u} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
    [Algebra B' B] [IsScalarTower k B' B]
    [Algebra (PolyTwist k d p) B'] [Algebra (Poly k d) B] [Algebra (PolyTwist k d p) B]
    [IsScalarTower k (PolyTwist k d p) B'] [IsScalarTower k (Poly k d) B]
    [IsScalarTower (PolyTwist k d p) B' B] [IsScalarTower (PolyTwist k d p) (Poly k d) B]
    [Algebra.Etale (PolyTwist k d p) B'] [Algebra.Etale (Poly k d) B]
    (eRing : B' ⊗[PolyTwist k d p] Poly k d ≃ₐ[B'] B)
    (heRing : ∀ (b' : B') (q : Poly k d),
      eRing (b' ⊗ₜ[PolyTwist k d p] q) = algebraMap B' B b' * algebraMap (Poly k d) B q)
    (φ : Ω[B'⁄k] →ₗ[B'] Ω[B⁄k]) :
    exteriorWedgeMap φ 0 =
      ((etaleTargetEquiv eRing heRing 0).toLinearMap.comp
        ((polyCartier k d p 0).baseChange B')).comp
          (etaleSourceEquiv (k := k) (d := d) (p := p) (B' := B') 0).symm.toLinearMap := by
  apply LinearMap.ext_on (exteriorPower.ιMulti_span B' 0 Ω[B'⁄k])
  rintro _ ⟨v, rfl⟩
  have hv : exteriorPower.ιMulti B' 0 v = (exteriorPower.zeroEquiv B' Ω[B'⁄k]).symm 1 := by
    apply (exteriorPower.zeroEquiv B' Ω[B'⁄k]).injective
    simp [exteriorPower.zeroEquiv_ιMulti]
  rw [hv, exteriorWedgeMap_zero, map_one]
  have hs0 : (etaleSourceEquiv (k := k) (d := d) (p := p) (B' := B') 0).symm
      ((exteriorPower.zeroEquiv B' Ω[B'⁄k]).symm 1) =
      (1 : B') ⊗ₜ[PolyTwist k d p] exteriorPower.ιMulti (PolyTwist k d p) 0 Fin.elim0 := by
    apply (etaleSourceEquiv (k := k) (d := d) (p := p) (B' := B') 0).injective
    rw [LinearEquiv.apply_symm_apply]
    simp only [etaleSourceEquiv, LinearEquiv.trans_apply,
      TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, one_smul,
      LinearEquiv.exteriorPower_apply_ιMulti]
    apply (exteriorPower.zeroEquiv B' Ω[B'⁄k]).injective
    simp [exteriorPower.zeroEquiv_ιMulti]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hs0, LinearMap.baseChange_tmul,
    polyCartier_zero_ιMulti, etaleTargetEquiv_tmul, one_smul, exteriorFormMap_ιMulti]
  apply (exteriorPower.zeroEquiv B Ω[B⁄k]).injective
  simp [exteriorPower.zeroEquiv_ιMulti]

private lemma etale_compare_succ {k : Type u} [Field k] {d p : ℕ}
    {B B' : Type u} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
    [Algebra B' B] [IsScalarTower k B' B]
    [Algebra (PolyTwist k d p) B'] [Algebra (Poly k d) B] [Algebra (PolyTwist k d p) B]
    [IsScalarTower k (PolyTwist k d p) B'] [IsScalarTower k (Poly k d) B]
    [IsScalarTower (PolyTwist k d p) B' B] [IsScalarTower (PolyTwist k d p) (Poly k d) B]
    [Algebra.Etale (PolyTwist k d p) B'] [Algebra.Etale (Poly k d) B]
    (eRing : B' ⊗[PolyTwist k d p] Poly k d ≃ₐ[B'] B)
    (heRing : ∀ (b' : B') (q : Poly k d),
      eRing (b' ⊗ₜ[PolyTwist k d p] q) = algebraMap B' B b' * algebraMap (Poly k d) B q)
    (dB_lin : ∀ a, ⋀[B]^a Ω[B⁄k] →ₗ[B'] ⋀[B]^(a + 1) Ω[B⁄k])
    (hdB_lin : ∀ a x, dB_lin a x = deRhamDiff k B a x)
    (φ : Ω[B'⁄k] →ₗ[B'] Ω[B⁄k])
    (hφ_coord : ∀ j : Fin d, ∃ u : B,
      φ (KaehlerDifferential.D k B'
        (algebraMap (PolyTwist k d p) B' (toPolyTwist k d p (MvPolynomial.X j)))) =
        (algebraMap (Poly k d) B (MvPolynomial.X j)) ^ (p - 1) •
          KaehlerDifferential.D k B (algebraMap (Poly k d) B (MvPolynomial.X j)) +
          KaehlerDifferential.D k B u)
    (a : ℕ) :
    ∃ K : ⋀[B']^(a + 1) Ω[B'⁄k] →ₗ[B'] ⋀[B]^a Ω[B⁄k],
      exteriorWedgeMap φ (a + 1) =
        ((etaleTargetEquiv eRing heRing (a + 1)).toLinearMap.comp
          ((polyCartier k d p (a + 1)).baseChange B')).comp
            (etaleSourceEquiv (k := k) (d := d) (p := p) (B' := B') (a + 1)).symm.toLinearMap +
          (dB_lin a).comp K := by
  let eS := etaleSourceEquiv (k := k) (d := d) (p := p) (B' := B')
  let eT := etaleTargetEquiv eRing heRing
  let CBa : ⋀[B']^(a + 1) Ω[B'⁄k] →ₗ[B'] ⋀[B]^(a + 1) Ω[B⁄k] :=
    ((eT (a + 1)).toLinearMap.comp ((polyCartier k d p (a + 1)).baseChange B')).comp
      (eS (a + 1)).symm.toLinearMap
  let basB' : Module.Basis (Set.powersetCard (Fin d) (a + 1)) B' (⋀[B']^(a + 1) Ω[B'⁄k]) :=
    ((polyTwistExtBasis k d p (a + 1)).baseChange B').map (eS (a + 1))
  have hbas_eval : ∀ s : Set.powersetCard (Fin d) (a + 1),
      basB' s = exteriorPower.ιMulti B' (a + 1) (fun j ↦
        KaehlerDifferential.D k B'
          (algebraMap (PolyTwist k d p) B' (toPolyTwist k d p
            (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm s j))))) := by
    intro s
    simp only [basB', Module.Basis.map_apply, Module.Basis.baseChange_apply, eS, etaleSourceEquiv,
      LinearEquiv.trans_apply, polyTwistExtBasis_apply, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti,
      one_smul, LinearEquiv.exteriorPower_apply_ιMulti]
    congr 1
    funext j
    simp only [Function.comp_apply, polyTwistKaehlerBasis_apply,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  have hCB_eval : ∀ s : Set.powersetCard (Fin d) (a + 1),
      CBa (basB' s) = exteriorPower.ιMulti B (a + 1) (fun j ↦
        (algebraMap (Poly k d) B
          (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm s j))) ^ (p - 1) •
          KaehlerDifferential.D k B
            (algebraMap (Poly k d) B
              (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm s j)))) := by
    intro s
    have hsrc : (eS (a + 1)).symm (basB' s) =
        (1 : B') ⊗ₜ[PolyTwist k d p] polyTwistExtBasis k d p (a + 1) s := by
      simp [basB']
    simp only [CBa, LinearMap.comp_apply, LinearEquiv.coe_coe, hsrc, LinearMap.baseChange_tmul,
      polyCartier_extBasis, eT, etaleTargetEquiv_tmul, one_smul, exteriorFormMap_ιMulti]
    congr 1
    funext j
    change KaehlerDifferential.map k k (Poly k d) B
        ((MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm s j) : Poly k d) ^ (p - 1) •
          KaehlerDifferential.D k (Poly k d)
            (MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm s j))) = _
    rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul B, map_pow]
  choose u hu using hφ_coord
  have hex : ∀ s : Set.powersetCard (Fin d) (a + 1), ∃ ξ : ⋀[B]^a Ω[B⁄k],
      exteriorWedgeMap φ (a + 1) (basB' s) - CBa (basB' s) = dB_lin a ξ := by
    intro s
    rw [hCB_eval s, hbas_eval s, exteriorWedgeMap_ιMulti]
    let idx := Set.powersetCard.ofFinEmbEquiv.symm s
    obtain ⟨ξ, hξ⟩ := exterior_telescope_exact
      (fun j ↦ (algebraMap (Poly k d) B (MvPolynomial.X (idx j))) ^ (p - 1) •
        KaehlerDifferential.D k B (algebraMap (Poly k d) B (MvPolynomial.X (idx j))))
      (fun j ↦ φ (KaehlerDifferential.D k B'
        (algebraMap (PolyTwist k d p) B' (toPolyTwist k d p (MvPolynomial.X (idx j))))))
      (fun j ↦ u (idx j))
      (fun j ↦ hu (idx j))
      (fun j ↦ by
        rw [map_smul, deRhamAlgDiff_smul, deRhamAlgDiff_ι_D, smul_zero, add_zero,
          Derivation.leibniz_pow, map_nsmul, map_smul, smul_mul_assoc, smul_mul_assoc,
          ExteriorAlgebra.ι_sq_zero, smul_zero, nsmul_zero])
    exact ⟨ξ, hξ.trans (hdB_lin a ξ).symm⟩
  choose ξ hξ using hex
  let K : ⋀[B']^(a + 1) Ω[B'⁄k] →ₗ[B'] ⋀[B]^a Ω[B⁄k] := basB'.constr B' ξ
  refine ⟨K, basB'.ext fun s ↦ ?_⟩
  simp only [LinearMap.add_apply, LinearMap.comp_apply, K, Module.Basis.constr_basis]
  exact eq_add_of_sub_eq' (hξ s)

private lemma etale_split_homotopy_of_algebras {k : Type u} [Field k] {d p : ℕ} [Fact p.Prime]
    (hk : (p : k) = 0)
    {B B' : Type u} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
    [Algebra B' B] [IsScalarTower k B' B]
    [Algebra (PolyTwist k d p) B'] [Algebra (Poly k d) B] [Algebra (PolyTwist k d p) B]
    [IsScalarTower k (PolyTwist k d p) B'] [IsScalarTower k (Poly k d) B]
    [IsScalarTower (PolyTwist k d p) B' B] [IsScalarTower (PolyTwist k d p) (Poly k d) B]
    [Algebra.Etale (PolyTwist k d p) B'] [Algebra.Etale (Poly k d) B]
    (eRing : B' ⊗[PolyTwist k d p] Poly k d ≃ₐ[B'] B)
    (heRing : ∀ (b' : B') (q : Poly k d),
      eRing (b' ⊗ₜ[PolyTwist k d p] q) = algebraMap B' B b' * algebraMap (Poly k d) B q)
    (hD_Frel : ∀ b' : B', KaehlerDifferential.D k B (algebraMap B' B b') = 0)
    (dB_lin : ∀ a, ⋀[B]^a Ω[B⁄k] →ₗ[B'] ⋀[B]^(a + 1) Ω[B⁄k])
    (hdB_lin : ∀ a x, dB_lin a x = deRhamDiff k B a x)
    (φ : Ω[B'⁄k] →ₗ[B'] Ω[B⁄k])
    (hφ_coord : ∀ j : Fin d, ∃ u : B,
      φ (KaehlerDifferential.D k B'
        (algebraMap (PolyTwist k d p) B' (toPolyTwist k d p (MvPolynomial.X j)))) =
        (algebraMap (Poly k d) B (MvPolynomial.X j)) ^ (p - 1) •
          KaehlerDifferential.D k B (algebraMap (Poly k d) B (MvPolynomial.X j)) +
          KaehlerDifferential.D k B u) :
    ∃ (πB : ∀ a, ⋀[B]^a Ω[B⁄k] →ₗ[B'] ⋀[B']^a Ω[B'⁄k])
      (HB' : ∀ a, ⋀[B]^(a + 1) Ω[B⁄k] →ₗ[B'] ⋀[B]^a Ω[B⁄k]),
      (∀ a, (πB (a + 1)).comp (dB_lin a) = 0) ∧
      (∀ a, (πB a).comp (exteriorWedgeMap φ a) = LinearMap.id) ∧
      ((exteriorWedgeMap φ 0).comp (πB 0) + (HB' 0).comp (dB_lin 0) = LinearMap.id) ∧
      (∀ a, (exteriorWedgeMap φ (a + 1)).comp (πB (a + 1)) + (dB_lin a).comp (HB' a) +
        (HB' (a + 1)).comp (dB_lin (a + 1)) = LinearMap.id) := by
  let eS := etaleSourceEquiv (k := k) (d := d) (p := p) (B' := B')
  let eT := etaleTargetEquiv eRing heRing
  have heT_diff : ∀ a,
      (dB_lin a).comp (eT a).toLinearMap =
        (eT (a + 1)).toLinearMap.comp ((polyDeRhamDiff k d p hk a).baseChange B') := by
    intro a
    refine LinearMap.ext fun z ↦ ?_
    induction z with
    | tmul b' ω =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul, eT,
        etaleTargetEquiv_tmul, hdB_lin]
      change deRhamDiff k B a
          (algebraMap B' B b' • exteriorFormMap k (Poly k d) (C := B) a ω) =
        algebraMap B' B b' •
          exteriorFormMap k (Poly k d) (C := B) (a + 1) (deRhamDiff k (Poly k d) a ω)
      rw [deRhamDiff_smul_of_D_eq_zero k B a (hD_Frel b'), exteriorFormMap_deRhamDiff]
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨hπB_CB, hπB_dB, hhom0, hhomS⟩ :=
    baseChange_homotopy_transfer eS eT (polyDeRhamDiff k d p hk) dB_lin heT_diff
      (polyCartier k d p) (polyCartierProj k d p) (polyCartierHomotopy k d p hk)
      (fun a ↦ LinearMap.ext (polyCartierProj_comp_polyCartier k d p a))
      (fun a ↦ LinearMap.ext (polyCartierProj_comp_polyDeRhamDiff k d p hk a))
      (LinearMap.ext (polyCartier_homotopy_zero' k d p hk))
      (fun a ↦ LinearMap.ext (polyCartier_homotopy_succ' k d p hk a))
  let CB : ∀ a, ⋀[B']^a Ω[B'⁄k] →ₗ[B'] ⋀[B]^a Ω[B⁄k] := fun a ↦
    ((eT a).toLinearMap.comp ((polyCartier k d p a).baseChange B')).comp (eS a).symm.toLinearMap
  let πB : ∀ a, ⋀[B]^a Ω[B⁄k] →ₗ[B'] ⋀[B']^a Ω[B'⁄k] := fun a ↦
    ((eS a).toLinearMap.comp ((polyCartierProj k d p a).baseChange B')).comp
      (eT a).symm.toLinearMap
  let HB : ∀ a, ⋀[B]^(a + 1) Ω[B⁄k] →ₗ[B'] ⋀[B]^a Ω[B⁄k] := fun a ↦
    ((eT a).toLinearMap.comp ((polyCartierHomotopy k d p hk a).baseChange B')).comp
      (eT (a + 1)).symm.toLinearMap
  change ∀ a, (πB a).comp (CB a) = LinearMap.id at hπB_CB
  change ∀ a, (πB (a + 1)).comp (dB_lin a) = 0 at hπB_dB
  change (CB 0).comp (πB 0) + (HB 0).comp (dB_lin 0) = LinearMap.id at hhom0
  change ∀ a, (CB (a + 1)).comp (πB (a + 1)) + (dB_lin a).comp (HB a) +
    (HB (a + 1)).comp (dB_lin (a + 1)) = LinearMap.id at hhomS
  have hdiff0 : exteriorWedgeMap φ 0 = CB 0 := etale_compare_zero eRing heRing φ
  have hdiffS : ∀ a : ℕ, ∃ K : ⋀[B']^(a + 1) Ω[B'⁄k] →ₗ[B'] ⋀[B]^a Ω[B⁄k],
      exteriorWedgeMap φ (a + 1) = CB (a + 1) + (dB_lin a).comp K :=
    fun a ↦ etale_compare_succ eRing heRing dB_lin hdB_lin φ hφ_coord a
  choose K hK using hdiffS
  let HB' : ∀ a, ⋀[B]^(a + 1) Ω[B⁄k] →ₗ[B'] ⋀[B]^a Ω[B⁄k] := fun a ↦
    HB a - (K a).comp (πB (a + 1))
  refine ⟨πB, HB', hπB_dB, ?_, ?_, ?_⟩
  · intro a
    cases a with
    | zero => rw [hdiff0]; exact hπB_CB 0
    | succ a =>
      rw [hK a, LinearMap.comp_add, hπB_CB (a + 1), ← LinearMap.comp_assoc, hπB_dB a,
        LinearMap.zero_comp, add_zero]
  · rw [hdiff0]
    simp only [HB', LinearMap.sub_comp, LinearMap.comp_assoc, hπB_dB 0, LinearMap.comp_zero,
      sub_zero]
    exact hhom0
  · intro a
    rw [hK a]
    simp only [HB', LinearMap.add_comp, LinearMap.comp_sub, LinearMap.sub_comp,
      LinearMap.comp_assoc, hπB_dB (a + 1), LinearMap.comp_zero, sub_zero]
    have hcancel : (CB (a + 1)).comp (πB (a + 1)) +
        (dB_lin a).comp ((K a).comp (πB (a + 1))) +
        ((dB_lin a).comp (HB a) - (dB_lin a).comp ((K a).comp (πB (a + 1)))) +
        (HB (a + 1)).comp (dB_lin (a + 1)) =
        (CB (a + 1)).comp (πB (a + 1)) + (dB_lin a).comp (HB a) +
        (HB (a + 1)).comp (dB_lin (a + 1)) := by abel
    rw [hcancel]
    exact hhomS a

section PerfectEtaleTransfer

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [ExpChar k p] (hk : (p : k) = 0)
  [PerfectRing k p] {d : ℕ}
variable {B B' : Type u} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
  [Algebra B' B] [IsScalarTower k B' B]

/-- **Affine Cartier split homotopy equivalence after étale transfer and arbitrary module twist**:
if `η : Poly k d →ₐ[k] B` is étale over a perfect field `k` of char `p`, `w : B ≃+* B'`
gives the Frobenius twist (`algebraMap B' B (w b) = b^p`), and `φ : Ω[B'⁄k] →ₗ Ω[B⁄k]`
satisfies `d ∘ φ = 0` and `φ(d(η'(X_j))) = (η(X_j))^{p-1} d(η(X_j)) + d(u_j)`, then
for every `B'`-module `M`, the induced cochain morphism
`(Ω^•_{B'/k} ⊗_{B'} M, 0) ⟶ (Ω^•_{B/k} ⊗_{B'} M, d_B ⊗ id)` is a quasi-isomorphism. -/
theorem isQuasiIso_exteriorWedgeMap_rTensor
    (w : B ≃+* B')
    (hw : ∀ c : k, w (algebraMap k B c) = algebraMap k B' (c ^ p))
    (hF : ∀ b : B, algebraMap B' B (w b) = b ^ p)
    (η : Poly k d →ₐ[k] B) (hη : η.toRingHom.Etale)
    (φ : Ω[B'⁄k] →ₗ[B'] Ω[B⁄k])
    (hφ_d : ∀ ω : Ω[B'⁄k],
      deRhamAlgDiff k B (ExteriorAlgebra.ι B (φ ω)) = 0)
    (hφ_coord : ∀ j : Fin d, ∃ u : B,
      φ (KaehlerDifferential.D k B'
        (twistedEtaleCoords w hw η (toPolyTwist k d p (MvPolynomial.X j)))) =
        (η (MvPolynomial.X j)) ^ (p - 1) • KaehlerDifferential.D k B (η (MvPolynomial.X j)) +
          KaehlerDifferential.D k B u)
    (M : Type u) [AddCommGroup M] [Module B' M] :
    have hD_Frel : ∀ b' : B', KaehlerDifferential.D k B (algebraMap B' B b') = 0 := by
      intro b'
      obtain ⟨b, rfl⟩ := w.surjective b'
      rw [hF b, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul B,
        ← map_natCast (algebraMap k B), hk, map_zero, zero_smul]
    let dB_lin : ∀ a, ⋀[B]^a Ω[B⁄k] →ₗ[B'] ⋀[B]^(a + 1) Ω[B⁄k] := fun a ↦
      { toFun := deRhamDiff k B a
        map_add' := (deRhamDiff k B a).map_add'
        map_smul' := fun b' x ↦ by
          change deRhamDiff k B a (algebraMap B' B b' • x) =
            algebraMap B' B b' • deRhamDiff k B a x
          exact deRhamDiff_smul_of_D_eq_zero k B a (hD_Frel b') x }
    let C : CochainComplex0.{u} :=
      { X := fun a ↦ (⋀[B']^a Ω[B'⁄k]) ⊗[B'] M
        d := fun _ ↦ 0
        d_comp_d := fun _ _ ↦ rfl }
    let D : CochainComplex0.{u} :=
      { X := fun a ↦ (⋀[B]^a Ω[B⁄k]) ⊗[B'] M
        d := fun a ↦ ((dB_lin a).rTensor M).toAddMonoidHom
        d_comp_d := fun a x ↦ by
          change ((dB_lin (a + 1)).rTensor M) (((dB_lin a).rTensor M) x) = 0
          induction x using TensorProduct.inductionOn with
          | tmul ω m =>
            change deRhamDiff k B (a + 1) (deRhamDiff k B a ω) ⊗ₜ[B'] m = 0
            rw [deRhamDiff_comp_deRhamDiff, TensorProduct.zero_tmul]
          | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero] }
    let Φ : CochainHom C D :=
      { f := fun a ↦ ((exteriorWedgeMap φ a).rTensor M).toAddMonoidHom
        comm := fun a x ↦ by
          change ((dB_lin a).rTensor M) (((exteriorWedgeMap φ a).rTensor M) x) = 0
          induction x using TensorProduct.inductionOn with
          | tmul ω m =>
            change deRhamDiff k B a (exteriorWedgeMap φ a ω) ⊗ₜ[B'] m = 0
            have hzero : deRhamDiff k B a (exteriorWedgeMap φ a ω) = 0 := by
              have hω : ω ∈ Submodule.span B' (Set.range (exteriorPower.ιMulti B' a)) := by
                rw [exteriorPower.ιMulti_span]; trivial
              induction hω using Submodule.span_induction with
              | mem y hy =>
                obtain ⟨v, rfl⟩ := hy
                rw [exteriorWedgeMap_ιMulti]
                apply Subtype.ext
                rw [coe_deRhamDiff, Submodule.coe_zero, exteriorPower.ιMulti_apply_coe]
                have hgen : ∀ (r : ℕ) (z : Fin r → Ω[B'⁄k]),
                    deRhamAlgDiff k B (ExteriorAlgebra.ιMulti B r (φ ∘ z)) = 0 := by
                  intro r
                  induction r with
                  | zero =>
                    intro z
                    rw [ExteriorAlgebra.ιMulti_zero_apply, ← map_one (algebraMap B _),
                      deRhamAlgDiff_algebraMap, Derivation.map_one_eq_zero, map_zero]
                  | succ r ihr =>
                    intro z
                    rw [ExteriorAlgebra.ιMulti_succ_apply, deRhamAlgDiff_mul,
                      Function.comp_apply, hφ_d (z 0), zero_mul, zero_add]
                    have htail : deRhamAlgDiff k B
                        (ExteriorAlgebra.ιMulti B r (Matrix.vecTail (φ ∘ z))) = 0 :=
                      ihr (Matrix.vecTail z)
                    rw [htail, mul_zero]
                exact hgen a v
              | zero => simp
              | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, add_zero]
              | smul b' y _ hy =>
                rw [map_smul, ← algebraMap_smul B b',
                  deRhamDiff_smul_of_D_eq_zero k B a (hD_Frel b'), hy, smul_zero]
            rw [hzero, TensorProduct.zero_tmul]
          | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero] }
    Φ.IsQuasiIso := by
  intro hD_Frel dB_lin C D Φ
  let η' : PolyTwist k d p →ₐ[k] B' := twistedEtaleCoords w hw η
  let _ : Algebra (PolyTwist k d p) B' := η'.toRingHom.toAlgebra
  let _ : Algebra (Poly k d) B := η.toRingHom.toAlgebra
  let _ : Algebra (PolyTwist k d p) B :=
    (η.toRingHom.comp (algebraMap (PolyTwist k d p) (Poly k d))).toAlgebra
  have _ : IsScalarTower k (PolyTwist k d p) B' :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (η'.commutes c).symm
  have _ : IsScalarTower k (Poly k d) B :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (η.commutes c).symm
  have _ : IsScalarTower (PolyTwist k d p) B' B :=
    IsScalarTower.of_algebraMap_eq fun f ↦ (twistedEtaleCoords_comm w hw hF η f).symm
  have _ : IsScalarTower (PolyTwist k d p) (Poly k d) B :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.Etale (PolyTwist k d p) B' :=
    RingHom.etale_algebraMap.mp (twistedEtaleCoords_etale w hw η hη)
  have _ : Algebra.Etale (Poly k d) B := RingHom.etale_algebraMap.mp hη
  let eRing : B' ⊗[PolyTwist k d p] Poly k d ≃ₐ[B'] B :=
    etaleFrobeniusTensorEquiv hk w hw hF η hη
  obtain ⟨πB, HB', hπB_dB, hπB_φ, hhom0', hhomS'⟩ :=
    etale_split_homotopy_of_algebras hk eRing (fun _ _ ↦ rfl) hD_Frel dB_lin
      (fun _ _ ↦ rfl) φ hφ_coord
  refine CochainHom.isQuasiIso_of_zero_split (fun _ _ ↦ rfl) Φ
    (fun a ↦ ((πB a).rTensor M).toAddMonoidHom)
    (fun a ↦ ((HB' a).rTensor M).toAddMonoidHom)
    (fun a x ↦ by
      change (((πB (a + 1)).rTensor M).comp ((dB_lin a).rTensor M)) x = 0
      rw [← LinearMap.rTensor_comp, hπB_dB a, LinearMap.rTensor_zero, LinearMap.zero_apply])
    (fun a x ↦ by
      change (((πB a).rTensor M).comp ((exteriorWedgeMap φ a).rTensor M)) x = x
      rw [← LinearMap.rTensor_comp, hπB_φ a, LinearMap.rTensor_id, LinearMap.id_apply])
    (fun x ↦ by
      change (((exteriorWedgeMap φ 0).rTensor M).comp ((πB 0).rTensor M) +
        ((HB' 0).rTensor M).comp ((dB_lin 0).rTensor M)) x = x
      rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, ← LinearMap.rTensor_add,
        hhom0', LinearMap.rTensor_id, LinearMap.id_apply])
    (fun a x ↦ by
      change (((exteriorWedgeMap φ (a + 1)).rTensor M).comp ((πB (a + 1)).rTensor M) +
        ((dB_lin a).rTensor M).comp ((HB' a).rTensor M) +
        ((HB' (a + 1)).rTensor M).comp ((dB_lin (a + 1)).rTensor M)) x = x
      rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp,
        ← LinearMap.rTensor_add, ← LinearMap.rTensor_add, hhomS' a,
        LinearMap.rTensor_id, LinearMap.id_apply])

end PerfectEtaleTransfer

/-- If `η : Poly k d →ₐ[k] B` is étale, then `⋀[B]^a Ω[B⁄k]` vanishes for all `a > d`. -/
lemma subsingleton_exteriorPower_of_etale_of_lt {k B : Type u} [Field k] [CommRing B]
    [Algebra k B] {d a : ℕ} (η : Poly k d →ₐ[k] B) (hη : η.toRingHom.Etale) (hda : d < a) :
    Subsingleton (⋀[B]^a Ω[B⁄k]) := by
  let _ : Algebra (Poly k d) B := η.toRingHom.toAlgebra
  have _ : IsScalarTower k (Poly k d) B :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (η.commutes c).symm
  have _ : Algebra.Etale (Poly k d) B := RingHom.etale_algebraMap.mp hη
  let e : (B ⊗[Poly k d] ⋀[Poly k d]^a Ω[Poly k d⁄k]) ≃ₗ[B] ⋀[B]^a Ω[B⁄k] :=
    (TauCeti.exteriorPower.equivBaseChange B a).symm.trans
      ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Poly k d) B).exteriorPower a)
  let bas : Module.Basis (Set.powersetCard (Fin d) a) B (⋀[B]^a Ω[B⁄k]) :=
    ((polyExtBasis k d a).baseChange B).map e
  have hemp : IsEmpty (Set.powersetCard (Fin d) a) :=
    ⟨fun s ↦ by
      have hcard : s.1.card ≤ d := by simpa using s.1.card_le_univ
      have heq : s.1.card = a := Set.powersetCard.mem_iff.mp s.2
      omega⟩
  exact bas.equivFun.toEquiv.subsingleton

end EtaleCartier

end AlgebraicGeometry.NoriConnectivityLefschetz
