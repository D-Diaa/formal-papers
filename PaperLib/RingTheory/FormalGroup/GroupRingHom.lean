/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.FormalGroup.GroupRing.HopfAlgebra
public import PaperLib.RingTheory.FormalGroup.Verschiebung
public import Mathlib.RingTheory.Bialgebra.Primitive
public import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra

import TauCeti.Algebra.Bialgebra.Primitive
import TauCeti.Algebra.Coalgebra.BaseChange
import TauCeti.Algebra.HopfAlgebra.Basic

/-!
# Cartier Bialgebra Equivalence, Primitives, and Group Ring Specializations

For an arbitrary commutative ring `R` and arbitrary (not necessarily commutative) one-dimensional
formal group laws `F`, `G`, `H` over `R`, this module establishes Cartier's unconditional full and
faithful bialgebra equivalence `Hom_R(F, G) ≃ (R[F] →ₐc[R] R[G])`, scalar extension
`S ⊗[R] R[F] ≃ₐc[S] S[σ_* F]`, the rank-one primitive submodule `Prim_R(R[F]) ≃ₗ[R] R` with tangent
and characteristic-`p` Frobenius–Verschiebung actions, and explicit formulas for `R[𝔾ₐ]`, `R[𝔾ₘ]`,
and `Sym_R(R) ≃ₐc[R] R[F]` over `ℚ`-algebras.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.FormalGroup.GroupRing.mapLinearMap`, `PaperLib.FormalGroup.GroupRing.map`,
  `PaperLib.FormalGroup.GroupRing.congr`: pushforward `R`-linear map, `R`-bialgebra homomorphism,
  and `R`-bialgebra isomorphism induced by formal group homomorphisms and isomorphisms.
- `PaperLib.FormalGroup.GroupRing.homOfBialgHom`, `PaperLib.FormalGroup.GroupRing.cartierEquiv`:
  Cartier's explicit inverse `f_Φ(X) = ∑_{k ≥ 0} ⟨Φ(β_k), X⟩ X^k` and equivalence
  `TauCeti.FormalGroupHom F G ≃ (F.GroupRing →ₐc[R] G.GroupRing)`.
- `PaperLib.FormalGroup.GroupRing.baseChangeBialgEquiv`: `S`-bialgebra isomorphism
  `S ⊗[R] F.GroupRing ≃ₐc[S] (F.map (algebraMap R S)).GroupRing`.
- `PaperLib.FormalGroup.GroupRing.primitiveSubmodule`,
  `PaperLib.FormalGroup.GroupRing.primitiveLinearEquiv`,
  `PaperLib.FormalGroup.GroupRing.primitiveMap`: primitive submodule `Prim_R(R[F])`, canonical
  rank-one isomorphism `R ≃ₗ[R] primitiveSubmodule F`, and induced tangent map.
- `PaperLib.FormalGroup.GroupRing.symmetricAlgebraTo𝔾ₐBialgHom`,
  `PaperLib.FormalGroup.GroupRing.symmetricAlgebraTo𝔾ₐBialgEquiv`,
  `PaperLib.FormalGroup.GroupRing.symmetricAlgebraBialgEquiv`: canonical bialgebra homomorphism
  and Cartier–Milnor–Moore isomorphisms `Sym_R(R) ≃ₐc[R] R[F]` over `ℚ`-algebras.

## Main results

- `PaperLib.FormalGroup.GroupRing.pairing_map`, `PaperLib.FormalGroup.GroupRing.antipode_map`,
  `PaperLib.FormalGroup.GroupRing.map_id`, `PaperLib.FormalGroup.GroupRing.map_comp`: duality
  pairing transport, antipode intertwining, and functoriality of `map`.
- `PaperLib.FormalGroup.GroupRing.homOfBialgHom_map`,
  `PaperLib.FormalGroup.GroupRing.map_homOfBialgHom`,
  `PaperLib.FormalGroup.GroupRing.pairing_X_pow_bialgHom`,
  `PaperLib.FormalGroup.GroupRing.coeff_bialgHom_basisElem`: Cartier equivalence inverse identities
  and power-series coordinate extraction.
- `PaperLib.FormalGroup.GroupRing.isPrimitiveElem_iff`,
  `PaperLib.FormalGroup.GroupRing.map_basisElem_one`,
  `PaperLib.FormalGroup.GroupRing.map_frobeniusHom_basisElem`,
  `PaperLib.FormalGroup.GroupRing.map_verschiebungHom_basisElem_one`,
  `PaperLib.FormalGroup.GroupRing.map_verschiebungHom_comp_map_frobeniusHom`: rank-one primitive
  characterization, tangent action, and characteristic-`p` Frobenius halving and Verschiebung
  action.
- `PaperLib.FormalGroup.GroupRing.basisElem_mul_basisElem_𝔾ₐ`,
  `PaperLib.FormalGroup.GroupRing.basisElem_one_pow_𝔾ₐ`,
  `PaperLib.FormalGroup.GroupRing.antipode_basisElem_𝔾ₐ`,
  `PaperLib.FormalGroup.GroupRing.not_isReduced_𝔾ₐ`,
  `PaperLib.FormalGroup.GroupRing.basisElem_mul_basisElem_𝔾ₘ`: divided-power laws and
  characteristic-`p` non-reducedness on `R[𝔾ₐ]`, and binomial products on `R[𝔾ₘ]`.

## References

* [M. Hazewinkel, *Formal Groups and Applications*][hazewinkel1978] (1978), Academic Press 78, ISBN
  0-12-335150-2, MR506881, Zbl 0454.14020.
* [M. Demazure and P. Gabriel, *Groupes algébriques. Tome I: Géométrie algébrique, généralités,
  groupes commutatifs*][MR0302656] (1970), Masson & Cie; North-Holland, MR302656.
-/

public section

open scoped TensorProduct
open FormalGroup FormalGroup.GroupRing

namespace PaperLib.FormalGroup.GroupRing

noncomputable section

section PairingHelpers

variable {R : Type*} [CommRing R]

private theorem pairing₂_eq_mul_pairing {F : FormalGroup R}
    (z : F.GroupRing ⊗[R] F.GroupRing) (a b : ℕ) :
    pairing₂ F z ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) ^ a * MvPowerSeries.X 1 ^ b) =
      LinearMap.mul' R R (TensorProduct.map
        ((pairing F).flip (PowerSeries.X ^ a)) ((pairing F).flip (PowerSeries.X ^ b)) z) := by
  rw [pairing₂_X_pow_mul]
  let b₂ := (basis F).tensorProduct (basis F)
  refine LinearMap.congr_fun (b₂.ext
    (f₁ := (Finsupp.lapply (a, b)).comp b₂.repr.toLinearMap)
    (f₂ := LinearMap.mul' R R ∘ₗ TensorProduct.map
      ((pairing F).flip (PowerSeries.X ^ a)) ((pairing F).flip (PowerSeries.X ^ b)))
    fun ⟨i, j⟩ ↦ ?_) z
  simp only [b₂, Module.Basis.tensorProduct_apply, basis_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, Finsupp.lapply_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    repr_basis_apply, TensorProduct.map_tmul, LinearMap.flip_apply, LinearMap.mul'_apply,
    pairing_X_pow, coeff_basisElem, smul_eq_mul]
  split_ifs <;> simp_all

private theorem pairing₂_sum_pow_tmul {G : FormalGroup R} {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) (i j : ℕ) (H : MvPowerSeries (Fin 2) R) :
    pairing₂ G
      ((∑ a ∈ Finset.range (i + 1), PowerSeries.coeff i (f ^ a) • basisElem G a) ⊗ₜ[R]
        (∑ b ∈ Finset.range (j + 1), PowerSeries.coeff j (f ^ b) • basisElem G b)) H =
      MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j)
        (MvPowerSeries.subst (fun s ↦ f.toMvPowerSeries s) H) := by
  rw [TensorProduct.sum_tmul]; simp_rw [TensorProduct.tmul_sum, ← Finset.sum_product']
  rw [LinearMap.map_sum₂, MvPowerSeries.coeff_subst (MvPowerSeries.HasSubst.toMvPowerSeries hf)]
  set e : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
  have hterm (d : Fin 2 →₀ ℕ) :
      MvPowerSeries.coeff e (d.prod fun s m ↦ (f.toMvPowerSeries s) ^ m) =
        PowerSeries.coeff i (f ^ d 0) * PowerSeries.coeff j (f ^ d 1) := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, ← map_pow, ← map_pow,
      MvPowerSeries.coeff_mul, Finset.sum_eq_single (Finsupp.single 0 i, Finsupp.single 1 j)]
    · simp [PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.coeff_subst_single]
    · intro pq hpq hne
      rw [Finset.mem_antidiagonal] at hpq
      simp only [PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.coeff_subst_single]
      split_ifs with h0 h1
      · refine (hne (Prod.ext ?_ ?_)).elim
        · have hq0 : pq.2 0 = 0 := by rw [h1]; simp
          exact (by simpa [e, hq0] using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) hpq : pq.1 0 = i) ▸ h0
        · have hp1 : pq.1 1 = 0 := by rw [h0]; simp
          exact (by simpa [e, hp1] using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 1) hpq : pq.2 1 = j) ▸ h1
      all_goals simp
    · exact fun h ↦ (h (Finset.mem_antidiagonal.mpr rfl)).elim
  simp_rw [hterm, smul_eq_mul]
  let emb : (ℕ × ℕ) ↪ (Fin 2 →₀ ℕ) :=
    ⟨fun mn ↦ Finsupp.single 0 mn.1 + Finsupp.single 1 mn.2, fun p q hpq ↦ Prod.ext
      (by simpa using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) hpq)
      (by simpa using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 1) hpq)⟩
  have hemb (mn : ℕ × ℕ) : emb mn = Finsupp.single (0 : Fin 2) mn.1 + Finsupp.single 1 mn.2 := rfl
  rw [finsum_eq_sum_of_support_subset _
    (s := (Finset.range (i + 1) ×ˢ Finset.range (j + 1)).map emb)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun mn _ ↦ ?_
    have h0 : (emb mn) 0 = mn.1 := by simp [hemb]
    have h1 : (emb mn) 1 = mn.2 := by simp [hemb]
    rw [h0, h1, hemb, TensorProduct.smul_tmul_smul, LinearMap.map_smul₂, pairing₂_basisElem_tmul,
      smul_eq_mul]; ring
  · intro d hd
    rw [Function.mem_support] at hd
    have hlt (s : Fin 2) (m : ℕ)
        (hzero : PowerSeries.coeff m (f ^ d s) = 0 →
          MvPowerSeries.coeff d H * (PowerSeries.coeff i (f ^ d 0) *
            PowerSeries.coeff j (f ^ d 1)) = 0) : d s < m + 1 := by
      by_contra! hle
      exact hd (hzero <| PowerSeries.coeff_of_lt_order _
        (lt_of_lt_of_le (by exact_mod_cast hle)
          (PowerSeries.le_order_pow_of_constantCoeff_eq_zero _ hf)))
    rw [Finset.coe_map, Set.mem_image]
    refine ⟨(d 0, d 1), Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (hlt 0 i fun h0 ↦ by rw [h0, zero_mul, mul_zero]),
        Finset.mem_range.mpr (hlt 1 j fun h0 ↦ by rw [h0, mul_zero, mul_zero])⟩), ?_⟩
    ext s; fin_cases s <;> simp [hemb]

end PairingHelpers

/-! ### 1. Induced Bialgebra Pushforward, Cartier Equivalence, and Base Change -/

section PushforwardAndCartier

variable {R : Type*} [CommRing R] {F G H : FormalGroup R}

/-- The `R`-linear pushforward map `φ_* : F.GroupRing →ₗ[R] G.GroupRing` induced by a formal group
homomorphism `φ : F → G`, sending `β_k` to `∑_{n = 0}^k ([X^k] φ(X)^n) • β_n`. -/
def mapLinearMap (φ : TauCeti.FormalGroupHom F G) : F.GroupRing →ₗ[R] G.GroupRing :=
  (basis F).constr R fun k ↦
    ∑ n ∈ Finset.range (k + 1), PowerSeries.coeff k (φ.toPowerSeries ^ n) • basisElem G n

/-- Definitional formula for the pushforward linear map `mapLinearMap φ`. -/
theorem mapLinearMap_def (φ : TauCeti.FormalGroupHom F G) :
    mapLinearMap φ = (basis F).constr R fun k ↦
      ∑ n ∈ Finset.range (k + 1), PowerSeries.coeff k (φ.toPowerSeries ^ n) • basisElem G n := by
  rw [mapLinearMap]

/-- Explicit basis expansion of `mapLinearMap φ (basisElem F k)`. -/
@[simp, grind =] theorem mapLinearMap_basisElem (φ : TauCeti.FormalGroupHom F G) (k : ℕ) :
    mapLinearMap φ (basisElem F k) =
      ∑ n ∈ Finset.range (k + 1), PowerSeries.coeff k (φ.toPowerSeries ^ n) • basisElem G n := by
  rw [mapLinearMap_def, ← basis_apply F k, Module.Basis.constr_basis]

private theorem pairing_mapLinearMap (φ : TauCeti.FormalGroupHom F G) (x : F.GroupRing)
    (g : PowerSeries R) :
    pairing G (mapLinearMap φ x) g = pairing F x (PowerSeries.subst φ.toPowerSeries g) := by
  refine LinearMap.congr_fun (linearMap_ext
    (φ := ((pairing G).flip g).comp (mapLinearMap φ))
    (ψ := (pairing F).flip (PowerSeries.subst φ.toPowerSeries g)) fun k ↦ ?_) x
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, mapLinearMap_basisElem,
    LinearMap.map_sum₂, pairing_basisElem]
  rw [PowerSeries.coeff_subst_eq_sum_range g φ.zero_constantCoeff k]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [LinearMap.map_smul₂, pairing_basisElem, smul_eq_mul, smul_eq_mul, mul_comm]

/-- The induced `R`-bialgebra pushforward homomorphism `φ_* : F.GroupRing →ₐc[R] G.GroupRing` of a
formal group homomorphism `φ : F → G`, sending `β_k` to `∑_{n = 0}^k ([X^k] φ(X)^n) • β_n`. -/
def map (φ : TauCeti.FormalGroupHom F G) : F.GroupRing →ₐc[R] G.GroupRing where
  toLinearMap := mapLinearMap φ
  counit_comp := by
    apply linearMap_ext; intro k
    simp only [LinearMap.comp_apply, ← pairing_one, pairing_mapLinearMap, PowerSeries.subst_one]
  map_comp_comul := by
    apply linearMap_ext; intro k; simp only [LinearMap.comp_apply]
    apply ext_pairing₂_X_pow; intro a b
    have hcomp : TensorProduct.map ((pairing G).flip (PowerSeries.X ^ a))
        ((pairing G).flip (PowerSeries.X ^ b))
        (TensorProduct.map (mapLinearMap φ) (mapLinearMap φ) (Coalgebra.comul (basisElem F k))) =
      TensorProduct.map (((pairing G).flip (PowerSeries.X ^ a)).comp (mapLinearMap φ))
        (((pairing G).flip (PowerSeries.X ^ b)).comp (mapLinearMap φ))
        (Coalgebra.comul (basisElem F k)) := by rw [← LinearMap.comp_apply, TensorProduct.map_comp]
    have hflip (n : ℕ) :
        ((pairing G).flip ((PowerSeries.X : PowerSeries R) ^ n)).comp (mapLinearMap φ) =
          (pairing F).flip
            (PowerSeries.subst φ.toPowerSeries ((PowerSeries.X : PowerSeries R) ^ n)) := by
      ext x; exact pairing_mapLinearMap φ x (PowerSeries.X ^ n)
    rw [pairing₂_eq_mul_pairing, pairing₂_eq_mul_pairing, hcomp, hflip, hflip,
      pairing_comul, pairing_comul, pairing_mapLinearMap, PowerSeries.subst_mul φ.hasSubst]
  map_one' := by
    apply ext_pairing; intro g; change pairing G (mapLinearMap φ 1) g = pairing G 1 g
    rw [one_def, one_def, pairing_mapLinearMap, pairing_basisElem, pairing_basisElem,
      PowerSeries.coeff_subst_eq_sum_range g φ.zero_constantCoeff 0, Finset.sum_range_one,
      pow_zero, PowerSeries.coeff_one, ite_eq_left rfl, smul_eq_mul, mul_one]
  map_mul' x y := by
    let L := (mulLinearMap F).compr₂ (mapLinearMap φ)
    let Rmap := (mulLinearMap G).compl₁₂ (mapLinearMap φ) (mapLinearMap φ)
    change L x y = Rmap x y
    refine LinearMap.congr_fun
      (LinearMap.congr_fun (linearMap_ext fun i ↦ linearMap_ext fun j ↦ ?_) x) y
    apply ext_pairing; intro g
    simp only [L, Rmap, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, mulLinearMap_apply]
    rw [pairing_mapLinearMap, pairing_mul, pairing_mul, pairing₂_basisElem_tmul,
      mapLinearMap_basisElem, mapLinearMap_basisElem, pairing₂_sum_pow_tmul φ.zero_constantCoeff,
      MvPowerSeries.subst_powerSeriesSubst
        (MvPowerSeries.HasSubst.toMvPowerSeries φ.zero_constantCoeff)
        (.of_constantCoeff_zero G.zero_constantCoeff),
      ← φ.hom, ← PowerSeries.subst_comp_subst_apply φ.hasSubst
        (.of_constantCoeff_zero F.zero_constantCoeff)]

/-- Evaluating `map φ` agrees with `mapLinearMap φ`. -/
theorem map_def (φ : TauCeti.FormalGroupHom F G) (x : F.GroupRing) :
    map φ x = mapLinearMap φ x := by
  dsimp only [map]; rfl

/-- The underlying `R`-linear map of `map φ` is `mapLinearMap φ`. -/
@[simp, grind =] theorem map_toLinearMap (φ : TauCeti.FormalGroupHom F G) :
    (map φ : F.GroupRing →ₗ[R] G.GroupRing) = mapLinearMap φ := by
  dsimp only [map]; rfl

/-- Explicit basis expansion of `map φ (basisElem F k)`. -/
@[grind =] theorem map_basisElem (φ : TauCeti.FormalGroupHom F G) (k : ℕ) :
    map φ (basisElem F k) =
      ∑ n ∈ Finset.range (k + 1), PowerSeries.coeff k (φ.toPowerSeries ^ n) • basisElem G n :=
  mapLinearMap_basisElem φ k

/-- Duality pairing transport along a formal group homomorphism:
`⟨φ_*(x), g⟩ = ⟨x, g(φ(X))⟩`. -/
theorem pairing_map (φ : TauCeti.FormalGroupHom F G) (x : F.GroupRing) (g : PowerSeries R) :
    pairing G (map φ x) g = pairing F x (PowerSeries.subst φ.toPowerSeries g) :=
  pairing_mapLinearMap φ x g

/-- The `n`-th coordinate of `map φ (basisElem F k)` is `[X^k](φ(X)^n)`. -/
@[simp, grind =] theorem coeff_map_basisElem (φ : TauCeti.FormalGroupHom F G) (n k : ℕ) :
    coeff G n (map φ (basisElem F k)) = PowerSeries.coeff k (φ.toPowerSeries ^ n) := by
  rw [← pairing_X_pow, pairing_map, PowerSeries.subst_pow φ.hasSubst,
    PowerSeries.subst_X φ.hasSubst, pairing_basisElem]

/-- Pushforward along a formal group homomorphism intertwines the Hopf-algebra antipodes:
`S_G(φ_*(x)) = φ_*(S_F(x))`. -/
theorem antipode_map (φ : TauCeti.FormalGroupHom F G) (x : F.GroupRing) :
    HopfAlgebra.antipode R (map φ x) = map φ (HopfAlgebra.antipode R x) :=
  (BialgHomClass.map_antipode (map φ) x).symm

/-- Pushforward preserves identity formal group homomorphisms: `(id_F)_* = id_{R[F]}`. -/
@[simp, grind =] theorem map_id (F : FormalGroup R) :
    map (TauCeti.FormalGroupHom.id F) = BialgHom.id R F.GroupRing := by
  refine BialgHom.ext fun x ↦ ext_pairing fun g ↦ ?_
  rw [pairing_map, TauCeti.FormalGroupHom.id_toPowerSeries, PowerSeries.X_subst, BialgHom.id_apply]

/-- Pushforward is covariant with respect to composition: `(ψ ∘ φ)_* = ψ_* ∘ φ_*`. -/
@[simp, grind =]
theorem map_comp (ψ : TauCeti.FormalGroupHom G H) (φ : TauCeti.FormalGroupHom F G) :
    map (ψ.comp φ) = (map ψ).comp (map φ) := by
  refine BialgHom.ext fun x ↦ ext_pairing fun g ↦ ?_
  rw [pairing_map, BialgHom.comp_apply, pairing_map, pairing_map,
    TauCeti.FormalGroupHom.comp_toPowerSeries,
    PowerSeries.subst_comp_subst_apply ψ.hasSubst φ.hasSubst]

/-- Induced `R`-bialgebra isomorphism `e_* : F.GroupRing ≃ₐc[R] G.GroupRing` associated to a formal
group isomorphism `e : F ≃ G`. -/
def congr (e : TauCeti.FormalGroupIso F G) : F.GroupRing ≃ₐc[R] G.GroupRing :=
  BialgEquiv.ofBialgHom (map e.toHom) (map e.invHom)
    (by rw [← map_comp, e.toHom_comp_invHom, map_id])
    (by rw [← map_comp, e.invHom_comp_toHom, map_id])

/-- Definitional formula for the induced bialgebra isomorphism `congr e`. -/
theorem congr_def (e : TauCeti.FormalGroupIso F G) :
    congr e = BialgEquiv.ofBialgHom (map e.toHom) (map e.invHom)
      (by rw [← map_comp, e.toHom_comp_invHom, map_id])
      (by rw [← map_comp, e.invHom_comp_toHom, map_id]) := by
  rw [congr]

/-- Evaluating `congr e` applies `map e.toHom`. -/
@[simp, grind =] theorem congr_apply (e : TauCeti.FormalGroupIso F G) (x : F.GroupRing) :
    congr e x = map e.toHom x := by
  dsimp only [congr]; rfl

/-- The underlying `R`-bialgebra homomorphism of `congr e` is `map e.toHom`. -/
@[simp, grind =] theorem congr_toBialgHom (e : TauCeti.FormalGroupIso F G) :
    (congr e : F.GroupRing →ₐc[R] G.GroupRing) = map e.toHom := BialgHom.ext fun _ ↦ rfl

/-- Evaluating `(congr e).symm` applies `map e.invHom`. -/
@[grind =] theorem congr_symm_apply (e : TauCeti.FormalGroupIso F G) (y : G.GroupRing) :
    (congr e).symm y = map e.invHom y := by rw [congr_def, BialgEquiv.ofBialgHom_symm]; rfl

/-- Taking the inverse of `congr e` commutes with formal-group isomorphism inversion. -/
@[simp, grind =]
theorem congr_symm (e : TauCeti.FormalGroupIso F G) : (congr e).symm = congr e.symm := by
  refine BialgEquiv.ext fun y ↦ ?_
  rw [congr_symm_apply, congr_apply, TauCeti.FormalGroupIso.symm_toHom]

/-- `congr` maps the reflexivity isomorphism to `BialgEquiv.refl`. -/
@[simp, grind =] theorem congr_refl (F : FormalGroup R) :
    congr (TauCeti.FormalGroupIso.refl F) = BialgEquiv.refl R F.GroupRing := by
  refine BialgEquiv.ext fun x ↦ ?_; simp [congr_apply]

/-- `congr` respects composition of formal group isomorphisms. -/
@[simp, grind =] theorem congr_trans {K : FormalGroup R} (e₁ : TauCeti.FormalGroupIso F G)
    (e₂ : TauCeti.FormalGroupIso G K) :
    congr (e₁.trans e₂) = (congr e₁).trans (congr e₂) := by
  refine BialgEquiv.ext fun x ↦ ?_
  change map (e₁.trans e₂).toHom x = map e₂.toHom (map e₁.toHom x)
  rw [TauCeti.FormalGroupIso.trans_toHom, map_comp, BialgHom.comp_apply]

private theorem pairing_X_pow_bialgHom_aux (Φ : F.GroupRing →ₐc[R] G.GroupRing) (n k : ℕ) :
    pairing G (Φ (basisElem F k)) (PowerSeries.X ^ n) =
      PowerSeries.coeff k
        ((PowerSeries.mk fun m ↦ pairing G (Φ (basisElem F m)) PowerSeries.X) ^ n) := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero, pow_zero, pairing_one, CoalgHomClass.counit_comp_apply, counit_basisElem,
      PowerSeries.coeff_one]
  | succ n ih =>
    rw [pow_succ', ← pairing_comul, ← CoalgHomClass.map_comp_comul_apply (f := Φ),
      comul_basisElem, map_sum, map_sum, map_sum, pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simp only [TensorProduct.map_tmul, BialgHom.coe_toLinearMap, LinearMap.mul'_apply,
      LinearMap.flip_apply, ih, PowerSeries.coeff_mk]

private theorem bialgHom_apply_basisElem (Φ : F.GroupRing →ₐc[R] G.GroupRing) (m : ℕ)
    (h0 : PowerSeries.constantCoeff
      (PowerSeries.mk fun k ↦ pairing G (Φ (basisElem F k)) PowerSeries.X) = 0) :
    Φ (basisElem F m) =
      ∑ a ∈ Finset.range (m + 1),
        PowerSeries.coeff m
          ((PowerSeries.mk fun k ↦ pairing G (Φ (basisElem F k)) PowerSeries.X) ^ a) •
          basisElem G a := by
  set f : PowerSeries R := PowerSeries.mk fun k ↦ pairing G (Φ (basisElem F k)) PowerSeries.X
  apply ext_coeff; intro n
  rw [← pairing_X_pow, pairing_X_pow_bialgHom_aux, map_sum]
  have hterm (a : ℕ) :
      coeff G n (PowerSeries.coeff m (f ^ a) • basisElem G a) =
        if a = n then PowerSeries.coeff m (f ^ a) else 0 := by
    rw [LinearMap.map_smul, coeff_basisElem, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp_rw [hterm]
  by_cases hnm : n ≤ m
  · rw [Finset.sum_eq_single n]
    · rw [ite_eq_left rfl]
    · intro a _ han; exact ite_eq_right han
    · exact fun hn ↦ (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hnm))).elim
  · rw [Finset.sum_eq_zero]
    · exact PowerSeries.coeff_of_lt_order _ (lt_of_lt_of_le (by exact_mod_cast not_le.mp hnm)
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero _ h0))
    · intro a ha; rw [Finset.mem_range] at ha; exact ite_eq_right (by omega)

private theorem constantCoeff_mk_pairing_X (Φ : F.GroupRing →ₐc[R] G.GroupRing) :
    PowerSeries.constantCoeff
      (PowerSeries.mk fun k ↦ pairing G (Φ (basisElem F k)) PowerSeries.X) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, ← one_def,
    map_one, one_def, pairing_X, coeff_basisElem, ite_eq_right zero_ne_one]

/-- **Cartier's inverse construction**: any `R`-bialgebra homomorphism `Φ : R[F] →ₐc[R] R[G]`
recovers a formal group homomorphism `f_Φ : F → G` with underlying centered series
`∑_{k ≥ 0} ⟨Φ(β_k), X⟩ X^k`. -/
def homOfBialgHom (Φ : F.GroupRing →ₐc[R] G.GroupRing) : TauCeti.FormalGroupHom F G where
  toPowerSeries := PowerSeries.mk fun k ↦ pairing G (Φ (basisElem F k)) PowerSeries.X
  zero_constantCoeff := constantCoeff_mk_pairing_X Φ
  hom := by
    set f : PowerSeries R := PowerSeries.mk fun k ↦ pairing G (Φ (basisElem F k)) PowerSeries.X
    have hf0 : PowerSeries.constantCoeff f = 0 := constantCoeff_mk_pairing_X Φ
    ext d
    have hd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
      ext s; fin_cases s <;> simp
    rw [hd]
    set e : Fin 2 →₀ ℕ := Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1)
    have hmul := congrArg (fun z ↦ pairing G z PowerSeries.X)
      (map_mul Φ (basisElem F (d 0)) (basisElem F (d 1)))
    rw [basisElem_mul_basisElem, map_sum, LinearMap.map_sum₂] at hmul
    -- Step 1: Identify the left-hand side with `[X^{d 0} Y^{d 1}] f(F(X, Y))`.
    have hL : (∑ n ∈ Finset.range (d 0 + d 1 + 1),
        pairing G (Φ (MvPowerSeries.coeff e (F.toPowerSeries ^ n) • basisElem F n))
          PowerSeries.X) = MvPowerSeries.coeff e (PowerSeries.subst F.toPowerSeries f) := by
      rw [PowerSeries.coeff_subst_eq_sum_range_degree F.zero_constantCoeff,
        show e.degree = d 0 + d 1 by simp [e]]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hsmul : Φ (MvPowerSeries.coeff e (F.toPowerSeries ^ n) • basisElem F n) =
          MvPowerSeries.coeff e (F.toPowerSeries ^ n) • Φ (basisElem F n) :=
        (Φ : F.GroupRing →ₗ[R] G.GroupRing).map_smul _ _
      rw [hsmul, LinearMap.map_smul₂, smul_eq_mul, smul_eq_mul, mul_comm, PowerSeries.coeff_mk]
    -- Step 2: Identify the right-hand side with `[X^{d 0} Y^{d 1}] G(f(X), f(Y))`.
    have hR : pairing G (Φ (basisElem F (d 0)) * Φ (basisElem F (d 1))) PowerSeries.X =
        MvPowerSeries.coeff e
          (MvPowerSeries.subst (fun i ↦ f.toMvPowerSeries i) G.toPowerSeries) := by
      rw [pairing_mul, bialgHom_apply_basisElem Φ (d 0) hf0, bialgHom_apply_basisElem Φ (d 1) hf0,
        pairing₂_sum_pow_tmul hf0,
        PowerSeries.subst_X (.of_constantCoeff_zero G.zero_constantCoeff)]
    exact hL.symm.trans (hmul.trans hR)

/-- Explicit power-series formula for `homOfBialgHom Φ`. -/
theorem homOfBialgHom_toPowerSeries (Φ : F.GroupRing →ₐc[R] G.GroupRing) :
    (homOfBialgHom Φ).toPowerSeries =
      PowerSeries.mk fun k ↦ pairing G (Φ (basisElem F k)) PowerSeries.X := by
  dsimp only [homOfBialgHom]

/-- The `k`-th coefficient of `homOfBialgHom Φ` is `coeff G 1 (Φ (basisElem F k))`. -/
@[simp, grind =] theorem coeff_homOfBialgHom (Φ : F.GroupRing →ₐc[R] G.GroupRing) (k : ℕ) :
    PowerSeries.coeff k (homOfBialgHom Φ).toPowerSeries = coeff G 1 (Φ (basisElem F k)) := by
  rw [homOfBialgHom_toPowerSeries, PowerSeries.coeff_mk, pairing_X]

/-- Pairing `Φ(β_k)` against `X^n` extracts `[X^k](f_Φ(X)^n)`. -/
theorem pairing_X_pow_bialgHom (Φ : F.GroupRing →ₐc[R] G.GroupRing) (n k : ℕ) :
    pairing G (Φ (basisElem F k)) (PowerSeries.X ^ n) =
      PowerSeries.coeff k ((homOfBialgHom Φ).toPowerSeries ^ n) :=
  pairing_X_pow_bialgHom_aux Φ n k

/-- Coordinate `[n](Φ(β_k))` of any `R`-bialgebra homomorphism `Φ : R[F] →ₐc[R] R[G]` equals
`[X^k](f_Φ(X)^n)`. -/
theorem coeff_bialgHom_basisElem (Φ : F.GroupRing →ₐc[R] G.GroupRing) (n k : ℕ) :
    coeff G n (Φ (basisElem F k)) =
      PowerSeries.coeff k ((homOfBialgHom Φ).toPowerSeries ^ n) := by
  rw [← pairing_X_pow, pairing_X_pow_bialgHom]

/-- `homOfBialgHom` is a left inverse to `map`. -/
@[simp, grind =]
theorem homOfBialgHom_map (φ : TauCeti.FormalGroupHom F G) : homOfBialgHom (map φ) = φ := by
  ext k; rw [coeff_homOfBialgHom, coeff_map_basisElem, pow_one]

/-- `homOfBialgHom` is a right inverse to `map`. -/
@[simp, grind =]
theorem map_homOfBialgHom (Φ : F.GroupRing →ₐc[R] G.GroupRing) : map (homOfBialgHom Φ) = Φ := by
  apply BialgHom.coe_linearMap_injective; apply linearMap_ext; intro k
  change map (homOfBialgHom Φ) (basisElem F k) = Φ (basisElem F k)
  rw [map_basisElem, bialgHom_apply_basisElem Φ k (homOfBialgHom Φ).zero_constantCoeff]; rfl

/-- **Cartier's bialgebra equivalence**: over an arbitrary commutative ring `R` and for arbitrary
one-dimensional formal group laws `F, G` over `R`, pushforward `φ ↦ φ_*` is a bijection between
formal group homomorphisms `F → G` and `R`-bialgebra homomorphisms `F.GroupRing →ₐc[R] G.GroupRing`,
with explicit inverse `homOfBialgHom`. -/
def cartierEquiv (F G : FormalGroup R) :
    TauCeti.FormalGroupHom F G ≃ (F.GroupRing →ₐc[R] G.GroupRing) where
  toFun := map
  invFun := homOfBialgHom
  left_inv := homOfBialgHom_map
  right_inv := map_homOfBialgHom

/-- Applying `cartierEquiv F G` computes the pushforward `map φ`. -/
@[simp, grind =]
theorem cartierEquiv_apply (φ : TauCeti.FormalGroupHom F G) : cartierEquiv F G φ = map φ := by
  dsimp only [cartierEquiv]; rfl

/-- Applying `(cartierEquiv F G).symm` computes `homOfBialgHom Φ`. -/
@[simp, grind =] theorem cartierEquiv_symm_apply (Φ : F.GroupRing →ₐc[R] G.GroupRing) :
    (cartierEquiv F G).symm Φ = homOfBialgHom Φ := by
  dsimp only [cartierEquiv]; rfl

end PushforwardAndCartier

section BaseChange

variable {R : Type*} [CommRing R]

private theorem baseChangeLinearEquiv_tmul_basisElem (S : Type*) [CommRing S] [Algebra R S]
    (F : FormalGroup R) (s : S) (k : ℕ) :
    (((basis F).baseChange S).equiv (basis (F.map (algebraMap R S))) (Equiv.refl ℕ))
      (s ⊗ₜ[R] basisElem F k) = s • basisElem (F.map (algebraMap R S)) k := by
  have h : s ⊗ₜ[R] basisElem F k = s • ((1 : S) ⊗ₜ[R] basis F k) := by
    rw [basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h, LinearEquiv.map_smul, ← Module.Basis.baseChange_apply, Module.Basis.equiv_apply,
    Equiv.refl_apply, basis_apply]

private def baseChangeAlgEquiv (S : Type*) [CommRing S] [Algebra R S] (F : FormalGroup R) :
    S ⊗[R] F.GroupRing ≃ₐ[S] (F.map (algebraMap R S)).GroupRing :=
  let F' := F.map (algebraMap R S)
  let eL := ((basis F).baseChange S).equiv (basis F') (Equiv.refl ℕ)
  AlgEquiv.ofLinearEquiv eL
    (by rw [Algebra.TensorProduct.one_def, one_def, baseChangeLinearEquiv_tmul_basisElem,
          one_smul, one_def])
    (fun z w ↦ by
      let L : (S ⊗[R] F.GroupRing) →ₗ[S] (S ⊗[R] F.GroupRing) →ₗ[S] F'.GroupRing :=
        LinearMap.mk₂ S (fun a b ↦ eL (a * b)) (fun _ _ _ ↦ by rw [add_mul, map_add])
          (fun _ _ _ ↦ by rw [smul_mul_assoc, eL.map_smul]) (fun _ _ _ ↦ by rw [mul_add, map_add])
          (fun _ _ _ ↦ by rw [mul_smul_comm, eL.map_smul])
      let Rmap := (mulLinearMap F').compl₁₂ eL.toLinearMap eL.toLinearMap
      change L z w = Rmap z w
      refine LinearMap.congr_fun
        (LinearMap.congr_fun (((basis F).baseChange S).ext fun i ↦
          ((basis F).baseChange S).ext fun j ↦ ?_) z) w
      simp only [L, Rmap, eL, F', Module.Basis.baseChange_apply, basis_apply,
        LinearMap.mk₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
        mulLinearMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        baseChangeLinearEquiv_tmul_basisElem, one_smul, basisElem_mul_basisElem,
        TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
        baseChangeLinearEquiv_tmul_basisElem, FormalGroup.map_toPowerSeries, ← map_pow,
        MvPowerSeries.coeff_map])

/-- **Base change of formal group rings**: for any commutative `R`-algebra `S` with structure map
`σ = algebraMap R S`, scalar extension `S ⊗[R] F.GroupRing` is canonically isomorphic as an
`S`-bialgebra to `(F.map (algebraMap R S)).GroupRing` via `s ⊗ₜ β_k ↦ s • β_k`. -/
def baseChangeBialgEquiv (S : Type*) [CommRing S] [Algebra R S] (F : FormalGroup R) :
    S ⊗[R] F.GroupRing ≃ₐc[S] (F.map (algebraMap R S)).GroupRing :=
  BialgEquiv.ofAlgEquiv (baseChangeAlgEquiv S F)
    (AlgHom.toLinearMap_injective <| ((basis F).baseChange S).ext fun k ↦ by
      rw [Module.Basis.baseChange_apply, basis_apply, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, baseChangeAlgEquiv,
        AlgEquiv.ofLinearEquiv_apply, baseChangeLinearEquiv_tmul_basisElem, one_smul,
        Bialgebra.counitAlgHom_apply, Bialgebra.counitAlgHom_apply, TensorProduct.counit_tmul,
        counit_basisElem, counit_basisElem, CommSemiring.counit_apply]
      rcases k with _ | k <;> simp)
    (AlgHom.toLinearMap_injective <| ((basis F).baseChange S).ext fun k ↦ by
      rw [Module.Basis.baseChange_apply, basis_apply, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        Bialgebra.comulAlgHom_apply, Bialgebra.comulAlgHom_apply,
        TauCeti.Coalgebra.baseChange_comul_tmul, comul_basisElem, TensorProduct.tmul_sum, map_sum,
        map_sum, baseChangeAlgEquiv, AlgEquiv.ofLinearEquiv_apply,
        baseChangeLinearEquiv_tmul_basisElem, one_smul, comul_basisElem]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, Algebra.TensorProduct.map_tmul]
      change (((basis F).baseChange S).equiv (basis (F.map (algebraMap R S))) (Equiv.refl ℕ))
          ((1 : S) ⊗ₜ[R] basisElem F ij.1) ⊗ₜ[S]
        (((basis F).baseChange S).equiv (basis (F.map (algebraMap R S))) (Equiv.refl ℕ))
          ((1 : S) ⊗ₜ[R] basisElem F ij.2) = _
      rw [baseChangeLinearEquiv_tmul_basisElem, baseChangeLinearEquiv_tmul_basisElem,
        one_smul, one_smul])

/-- `baseChangeBialgEquiv S F` maps `s ⊗ₜ β_k` to `s • β_k`. -/
@[simp, grind =] theorem baseChangeBialgEquiv_tmul_basisElem (S : Type*) [CommRing S] [Algebra R S]
    (F : FormalGroup R) (s : S) (k : ℕ) :
    baseChangeBialgEquiv S F (s ⊗ₜ[R] basisElem F k) =
      s • basisElem (F.map (algebraMap R S)) k :=
  baseChangeLinearEquiv_tmul_basisElem S F s k

/-- `baseChangeBialgEquiv S F` maps `1 ⊗ₜ β_k` to `β_k`. -/
theorem baseChangeBialgEquiv_one_tmul_basisElem (S : Type*) [CommRing S] [Algebra R S]
    (F : FormalGroup R) (k : ℕ) :
    baseChangeBialgEquiv S F ((1 : S) ⊗ₜ[R] basisElem F k) =
      basisElem (F.map (algebraMap R S)) k := by
  rw [baseChangeBialgEquiv_tmul_basisElem, one_smul]

/-- The inverse `(baseChangeBialgEquiv S F).symm` maps `β_k` to `1 ⊗ₜ β_k`. -/
@[simp, grind =] theorem baseChangeBialgEquiv_symm_basisElem (S : Type*) [CommRing S] [Algebra R S]
    (F : FormalGroup R) (k : ℕ) :
    (baseChangeBialgEquiv S F).symm (basisElem (F.map (algebraMap R S)) k) =
      (1 : S) ⊗ₜ[R] basisElem F k := by
  apply (baseChangeBialgEquiv S F).toEquiv.injective
  simp only [BialgEquiv.coe_toEquiv, BialgEquiv.apply_symm_apply,
    baseChangeBialgEquiv_one_tmul_basisElem]

end BaseChange

/-! ### 2. Primitive Elements, Tangent Action, and Frobenius–Verschiebung Duality -/

section PrimitivesAndTangent

variable {R : Type*} [CommRing R]

/-- The degree-one canonical basis element `β_1` of `F.GroupRing` is primitive. -/
theorem isPrimitiveElem_basisElem_one (F : FormalGroup R) :
    Bialgebra.IsPrimitiveElem R (basisElem F 1) := by
  rw [Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul, comul_basisElem, one_def,
    show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide, Finset.sum_pair (by decide)]

/-- Over any commutative ring `R`, an element `x ∈ F.GroupRing` is primitive if and only if
`x = [1](x) • β_1`. -/
theorem isPrimitiveElem_iff {F : FormalGroup R} {x : F.GroupRing} :
    Bialgebra.IsPrimitiveElem R x ↔ x = coeff F 1 x • basisElem F 1 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx]; exact (isPrimitiveElem_basisElem_one F).smul _⟩
  have hc0 : coeff F 0 x = 0 := by simpa only [counit_eq_coeff_zero] using hx.counit_eq_zero
  apply ext_coeff; intro k
  rcases k with _ | _ | m
  · simp [hc0]
  · simp
  · have h := congrArg (fun z ↦ pairing₂ F z
      ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) ^ 1 * MvPowerSeries.X 1 ^ (m + 1)))
      hx.comul_eq_tmul_add_tmul
    rw [pairing₂_eq_mul_pairing, pairing_comul, ← pow_add, pairing_X_pow, map_add,
      LinearMap.add_apply, pairing₂_eq_mul_pairing, pairing₂_eq_mul_pairing] at h
    simpa [one_def, add_comm 1 (m + 1), add_assoc] using h

/-- Over any nontrivial commutative ring `R`, `β_0 = 1` is not primitive in `F.GroupRing`. -/
theorem not_isPrimitiveElem_basisElem_zero [Nontrivial R] (F : FormalGroup R) :
    ¬ Bialgebra.IsPrimitiveElem R (basisElem F 0) := fun h ↦ h.ne_one (one_def F).symm

/-- Over any nontrivial commutative ring `R`, `β_2` is not primitive in `F.GroupRing`. -/
theorem not_isPrimitiveElem_basisElem_two [Nontrivial R] (F : FormalGroup R) :
    ¬ Bialgebra.IsPrimitiveElem R (basisElem F 2) := by
  rw [isPrimitiveElem_iff]; intro h; have h2 := congrArg (coeff F 2) h; simp at h2

/-- Over any nontrivial commutative ring `R`, `F.GroupRing` contains both a nonzero primitive
element (`β_1`) and non-primitive basis elements (`β_0`, `β_2`). -/
theorem exists_isPrimitiveElem_and_not_isPrimitiveElem [Nontrivial R] (F : FormalGroup R) :
    (∃ x : F.GroupRing, x ≠ 0 ∧ Bialgebra.IsPrimitiveElem R x) ∧
      (∃ y : F.GroupRing, ¬ Bialgebra.IsPrimitiveElem R y) :=
  ⟨⟨basisElem F 1, fun h ↦ one_ne_zero (α := R) (by simpa using congrArg (coeff F 1) h),
    isPrimitiveElem_basisElem_one F⟩, ⟨basisElem F 2, not_isPrimitiveElem_basisElem_two F⟩⟩

/-- The `R`-submodule `Prim_R(R[F]) = {x ∈ R[F] | Δ(x) = 1 ⊗ x + x ⊗ 1}` of primitive elements in
`F.GroupRing`. -/
def primitiveSubmodule (F : FormalGroup R) : Submodule R F.GroupRing :=
  Coalgebra.skewPrimitive R 1 1

/-- Definitional formula for `primitiveSubmodule F` as `Coalgebra.skewPrimitive R 1 1`. -/
theorem primitiveSubmodule_def (F : FormalGroup R) :
    primitiveSubmodule F = Coalgebra.skewPrimitive R 1 1 := by
  rw [primitiveSubmodule]

/-- Membership in `primitiveSubmodule F` is equivalent to `Bialgebra.IsPrimitiveElem R`. -/
@[simp, grind =] theorem mem_primitiveSubmodule_iff {F : FormalGroup R} {x : F.GroupRing} :
    x ∈ primitiveSubmodule F ↔ Bialgebra.IsPrimitiveElem R x := Iff.rfl

/-- Canonical `R`-linear isomorphism `R ≃ₗ[R] primitiveSubmodule F` sending `r` to `r • β_1` and
recovering the degree-one coordinate `[1](x)` as its inverse. -/
def primitiveLinearEquiv (F : FormalGroup R) : R ≃ₗ[R] primitiveSubmodule F where
  toFun r := ⟨r • basisElem F 1, (isPrimitiveElem_basisElem_one F).smul r⟩
  invFun x := coeff F 1 x.1
  left_inv r := by simp
  right_inv x := Subtype.ext (isPrimitiveElem_iff.mp x.2).symm
  map_add' r s := Subtype.ext (add_smul r s _)
  map_smul' r s := Subtype.ext (mul_smul r s _)

/-- Coercing `primitiveLinearEquiv F r` to `F.GroupRing` gives `r • basisElem F 1`. -/
@[simp, grind =] theorem primitiveLinearEquiv_apply (F : FormalGroup R) (r : R) :
    (primitiveLinearEquiv F r : F.GroupRing) = r • basisElem F 1 := by
  dsimp only [primitiveLinearEquiv]; rfl

/-- Applying `(primitiveLinearEquiv F).symm` extracts the degree-`1` coordinate `coeff F 1`. -/
@[simp, grind =]
theorem primitiveLinearEquiv_symm_apply (F : FormalGroup R) (x : primitiveSubmodule F) :
    (primitiveLinearEquiv F).symm x = coeff F 1 x.1 := by
  dsimp only [primitiveLinearEquiv]; rfl

/-- **Tangent compatibility**: pushforward along `φ : F → G` acts on `β_1` by multiplication by the
tangent scalar `φ'(0) = [X^1] φ(X)`. -/
@[simp, grind =] theorem map_basisElem_one {F G : FormalGroup R} (φ : TauCeti.FormalGroupHom F G) :
    map φ (basisElem F 1) = PowerSeries.coeff 1 φ.toPowerSeries • basisElem G 1 := by
  rw [map_basisElem, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    PowerSeries.coeff_one, ite_eq_right one_ne_zero, zero_smul, _root_.zero_add]

/-- Every formal group homomorphism carries primitive elements of `F.GroupRing` into primitive
elements of `G.GroupRing`. -/
theorem map_mem_primitiveSubmodule {F G : FormalGroup R} (φ : TauCeti.FormalGroupHom F G)
    {x : F.GroupRing} (hx : x ∈ primitiveSubmodule F) :
    map φ x ∈ primitiveSubmodule G := by
  rw [mem_primitiveSubmodule_iff] at hx ⊢
  have hsmul : map φ (coeff F 1 x • basisElem F 1) = coeff F 1 x • map φ (basisElem F 1) :=
    (map φ : F.GroupRing →ₗ[R] G.GroupRing).map_smul _ _
  rw [isPrimitiveElem_iff.mp hx, hsmul, map_basisElem_one, smul_smul]
  exact (isPrimitiveElem_basisElem_one G).smul _

/-- Restricted `R`-linear map `primitiveSubmodule F →ₗ[R] primitiveSubmodule G` induced by a formal
group homomorphism `φ : F → G`. -/
def primitiveMap {F G : FormalGroup R} (φ : TauCeti.FormalGroupHom F G) :
    primitiveSubmodule F →ₗ[R] primitiveSubmodule G :=
  (map φ).toLinearMap.restrict fun _ hx ↦ map_mem_primitiveSubmodule φ hx

/-- Coercing `primitiveMap φ x` to `G.GroupRing` yields `map φ x.1`. -/
@[simp, grind =]
theorem coe_primitiveMap_apply {F G : FormalGroup R} (φ : TauCeti.FormalGroupHom F G)
    (x : primitiveSubmodule F) : (primitiveMap φ x : G.GroupRing) = map φ x.1 := by
  dsimp only [primitiveMap]; rfl

/-- Under `primitiveLinearEquiv`, the action of `map φ` on `primitiveSubmodule` is scalar
multiplication by `[X^1] φ(X)`. -/
theorem primitiveLinearEquiv_symm_primitiveMap {F G : FormalGroup R}
    (φ : TauCeti.FormalGroupHom F G) (x : primitiveSubmodule F) :
    (primitiveLinearEquiv G).symm (primitiveMap φ x) =
      PowerSeries.coeff 1 φ.toPowerSeries * (primitiveLinearEquiv F).symm x := by
  simp only [primitiveLinearEquiv_symm_apply, coe_primitiveMap_apply]
  have hsmul : map φ (coeff F 1 x.1 • basisElem F 1) = coeff F 1 x.1 • map φ (basisElem F 1) :=
    (map φ : F.GroupRing →ₗ[R] G.GroupRing).map_smul _ _
  conv_lhs => rw [isPrimitiveElem_iff.mp x.2]
  rw [hsmul, map_basisElem_one, LinearMap.map_smul, LinearMap.map_smul, coeff_basisElem]
  simp [mul_comm]

section CharP

variable {p : ℕ} [Fact p.Prime] [CharP R p]

/-- **Frobenius halving**: in prime characteristic `p`, pushforward along relative Frobenius
`Φ_F : F → F^{(p)}` sends `β_k` to `β_{k / p}` when `p ∣ k`, and to `0` when `¬ p ∣ k`. -/
@[simp, grind =] theorem map_frobeniusHom_basisElem (F : FormalGroup R) (k : ℕ) :
    map (F.frobeniusHom p) (basisElem F k) =
      if p ∣ k then basisElem (F.map (frobenius R p)) (k / p) else 0 := by
  rw [map_basisElem]
  simp only [FormalGroup.frobeniusHom_toPowerSeries, ← pow_mul, PowerSeries.coeff_X_pow]
  by_cases hp : p ∣ k
  · rw [ite_eq_left hp]
    obtain ⟨m, rfl⟩ := hp
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    rw [Nat.mul_div_cancel_left m (Fact.out : p.Prime).pos, Finset.sum_eq_single m]
    · simp
    · intro n _ hnm; simp [show p * m ≠ p * n from fun h ↦ hnm ((Nat.mul_right_inj hp0).mp h.symm)]
    · refine fun hm ↦ (hm (Finset.mem_range.mpr ?_)).elim
      have hle : m ≤ p * m := Nat.le_mul_of_pos_left m (Fact.out : p.Prime).pos
      omega
  · rw [ite_eq_right hp]
    exact Finset.sum_eq_zero fun n _ ↦ by simp [show k ≠ p * n from fun h ↦ hp ⟨n, h⟩]

/-- **Verschiebung tangent action**: for a commutative formal group law `F` in prime characteristic
`p`, pushforward along Verschiebung `V_F : F^{(p)} → F` scales `β_1` by the Hasse invariant
`F.hasseInvariant p`. -/
@[simp high, grind =] theorem map_verschiebungHom_basisElem_one (F : FormalGroup R) [F.IsComm] :
    map (F.verschiebungHom p) (basisElem (F.map (frobenius R p)) 1) =
      F.hasseInvariant p • basisElem F 1 := by
  rw [map_basisElem_one, F.coeff_one_verschiebungHom]

/-- Composing pushforward along Verschiebung after pushforward along relative Frobenius equals
pushforward along multiplication by `p` on `F.GroupRing`. -/
theorem map_verschiebungHom_comp_map_frobeniusHom (F : FormalGroup R) [F.IsComm] :
    (map (F.verschiebungHom p)).comp (map (F.frobeniusHom p)) = map (F.nsmulHom p) := by
  rw [← map_comp, F.verschiebungHom_comp_frobeniusHom]

end CharP

end PrimitivesAndTangent

/-! ### 3. Additive Divided Powers, Multiplicative Binomials, and `ℚ`-Enveloping Algebras -/

section Specializations

variable {R : Type*} [CommRing R]

/-- **Divided-power multiplication on `R[𝔾ₐ]`**: `β_i * β_j = (i + j).choose i • β_{i + j}`. -/
@[simp, grind =] theorem basisElem_mul_basisElem_𝔾ₐ (i j : ℕ) :
    basisElem (𝔾ₐ (R := R)) i * basisElem 𝔾ₐ j = (i + j).choose i • basisElem 𝔾ₐ (i + j) := by
  apply ext_coeff; intro n
  rw [map_nsmul, coeff_basisElem, nsmul_eq_mul]
  rcases lt_trichotomy n (i + j) with hlt | rfl | hgt
  · rw [coeff_basisElem_mul, ite_eq_left hlt.le, FormalGroup.𝔾ₐ_toPowerSeries]
    have hp : (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) ^ n =
        (((MvPolynomial.X 0 + MvPolynomial.X 1) ^ n : MvPolynomial (Fin 2) R) :
          MvPowerSeries (Fin 2) R) := by simp
    rw [hp, MvPolynomial.coeff_coe, MvPolynomial.coeff_add_pow]
    simp [show i + j ≠ n by omega]
  · simp
  · rw [coeff_basisElem_mul_of_lt hgt, ite_eq_right (by omega), mul_zero]

/-- **Factorial power law on `R[𝔾ₐ]`**: `β_1 ^ k = k! • β_k`. -/
theorem basisElem_one_pow_𝔾ₐ (k : ℕ) :
    (basisElem (𝔾ₐ (R := R)) 1) ^ k = k.factorial • basisElem 𝔾ₐ k := by
  induction k with
  | zero => simp [one_def]
  | succ k ih =>
    rw [pow_succ, ih, ← Nat.cast_smul_eq_nsmul R, smul_mul_assoc, basisElem_mul_basisElem_𝔾ₐ,
      ← Nat.cast_smul_eq_nsmul R, smul_smul, ← Nat.cast_mul, Nat.choose_symm_add,
      Nat.choose_one_right, Nat.mul_comm, ← Nat.factorial_succ, Nat.cast_smul_eq_nsmul R]

/-- **Antipode on `R[𝔾ₐ]`**: `S_{𝔾ₐ}(β_k) = (-1)^k • β_k`. -/
@[simp high, grind =] theorem antipode_basisElem_𝔾ₐ (k : ℕ) :
    HopfAlgebra.antipode R (basisElem (𝔾ₐ (R := R)) k) = (-1 : R) ^ k • basisElem 𝔾ₐ k := by
  have hneg (m : ℕ) : (-PowerSeries.X : PowerSeries R) ^ m =
      PowerSeries.C ((-1 : R) ^ m) * PowerSeries.X ^ m := by rw [neg_eq_neg_one_mul, mul_pow]; simp
  rw [antipode_basisElem, FormalGroup.addInvX_𝔾ₐ, Finset.sum_eq_single k]
  · rw [hneg, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_left rfl, mul_one]
  · intro n _ hnk
    rw [hneg, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hnk.symm,
      mul_zero, zero_smul]
  · exact fun hk ↦ (hk (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim

/-- Over any nontrivial commutative ring `R`, `β_1 ≠ 0` in `F.GroupRing`. -/
theorem basisElem_one_ne_zero [Nontrivial R] (F : FormalGroup R) : basisElem F 1 ≠ 0 :=
  fun h ↦ one_ne_zero (α := R) (by simpa using congrArg (coeff F 1) h)

/-- In prime characteristic `p`, the primitive generator `β_1 ∈ R[𝔾ₐ]` satisfies `β_1 ^ p = 0`. -/
@[simp, grind =] theorem basisElem_one_pow_prime_𝔾ₐ (p : ℕ) [Fact p.Prime] [CharP R p] :
    (basisElem (𝔾ₐ (R := R)) 1) ^ p = 0 := by
  have hp : (p.factorial : R) = 0 :=
    (CharP.cast_eq_zero_iff R p _).mpr (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl)
  rw [basisElem_one_pow_𝔾ₐ, ← Nat.cast_smul_eq_nsmul R, hp, zero_smul]

/-- In prime characteristic `p`, `β_1 ∈ R[𝔾ₐ]` is nilpotent. -/
theorem isNilpotent_basisElem_one_𝔾ₐ (p : ℕ) [Fact p.Prime] [CharP R p] :
    IsNilpotent (basisElem (𝔾ₐ (R := R)) 1) :=
  ⟨p, basisElem_one_pow_prime_𝔾ₐ p⟩

/-- Over a nontrivial commutative ring `R` of prime characteristic `p`, `R[𝔾ₐ]` is not reduced. -/
theorem not_isReduced_𝔾ₐ (p : ℕ) [Fact p.Prime] [CharP R p] [Nontrivial R] :
    ¬ IsReduced (𝔾ₐ (R := R)).GroupRing :=
  fun _ ↦ basisElem_one_ne_zero (𝔾ₐ (R := R)) (isNilpotent_basisElem_one_𝔾ₐ p).eq_zero

private theorem coeff_X_pow_mul_X_pow_natCast (i j a b c : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j)
      ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) ^ a * MvPowerSeries.X 1 ^ b *
        (c : MvPowerSeries (Fin 2) R)) =
      if a = i ∧ b = j then (c : R) else 0 := by
  set d : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
  have hc : (c : MvPowerSeries (Fin 2) R) = MvPowerSeries.C (c : R) :=
    (map_natCast MvPowerSeries.C c).symm
  rw [hc, mul_comm _ (MvPowerSeries.C _), MvPowerSeries.coeff_C_mul,
    show (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) ^ a * MvPowerSeries.X 1 ^ b =
      ((MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) R) :
        MvPowerSeries (Fin 2) R) by simp,
    MvPolynomial.coeff_coe, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
  have heq : (Finsupp.single 0 a + Finsupp.single 1 b = d) ↔ a = i ∧ b = j :=
    ⟨fun h ↦ ⟨by simpa [d] using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) h,
        by simpa [d] using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 1) h⟩,
      fun ⟨ha, hb⟩ ↦ by subst ha hb; rfl⟩
  by_cases hab : a = i ∧ b = j <;>
    [rw [ite_eq_left hab, ite_eq_left (heq.mpr hab), mul_one];
     rw [ite_eq_right hab, ite_eq_right (mt heq.mp hab), mul_zero]]

private theorem coeff_𝔾ₘ_pow_binom_term (i j n r : ℕ) (hn : n ≤ i + j) (hr : r ≤ n) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j)
      (((MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) * (MvPowerSeries.X 0 + 1)) ^ r *
        MvPowerSeries.X 0 ^ (n - r) * (n.choose r : MvPowerSeries (Fin 2) R)) =
      if r = j ∧ i ≤ n then ((n.choose j * j.choose (i + j - n) : ℕ) : R) else 0 := by
  set X₀ : MvPowerSeries (Fin 2) R := MvPowerSeries.X 0
  set X₁ : MvPowerSeries (Fin 2) R := MvPowerSeries.X 1
  have hc : (n.choose r : MvPowerSeries (Fin 2) R) = MvPowerSeries.C (n.choose r : R) :=
    (map_natCast MvPowerSeries.C (n.choose r)).symm
  rw [hc, mul_comm _ (MvPowerSeries.C _), MvPowerSeries.coeff_C_mul,
    show (X₁ * (X₀ + 1)) ^ r * X₀ ^ (n - r) = X₀ ^ (n - r) * (X₀ + 1) ^ r * X₁ ^ r by
      rw [mul_pow]; ring,
    add_pow]
  simp only [one_pow, mul_one, Finset.sum_mul, Finset.mul_sum]
  have hinner (s : ℕ) :
      X₀ ^ (n - r) * (X₀ ^ s * (r.choose s : MvPowerSeries (Fin 2) R)) * X₁ ^ r =
        X₀ ^ (n - r + s) * X₁ ^ r * (r.choose s : MvPowerSeries (Fin 2) R) := by
    rw [← mul_assoc, ← pow_add]; ring
  simp_rw [hinner, map_sum, X₀, X₁, coeff_X_pow_mul_X_pow_natCast]
  by_cases hrj : r = j
  · subst hrj
    by_cases hi : i ≤ n
    · rw [ite_eq_left ⟨rfl, hi⟩, Finset.sum_eq_single (i + r - n)]
      · rw [ite_eq_left ⟨by omega, rfl⟩, Nat.cast_mul]
      · intro s _ hs; rw [ite_eq_right]; rintro ⟨h0, _⟩; omega
      · exact fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim
    · rw [ite_eq_right (fun ⟨_, h⟩ ↦ hi h), Finset.sum_eq_zero, mul_zero]
      intro s hs; rw [Finset.mem_range] at hs; rw [ite_eq_right]; rintro ⟨h0, _⟩; omega
  · rw [ite_eq_right (fun ⟨h, _⟩ ↦ hrj h), Finset.sum_eq_zero, mul_zero]
    intro s _; rw [ite_eq_right]; rintro ⟨_, h1⟩; exact hrj h1

/-- **Binomial multiplication on `R[𝔾ₘ]`**:
`β_i * β_j = ∑_{n = max(i, j)}^{i + j} (n.choose j * j.choose (i + j - n)) • β_n`. -/
theorem basisElem_mul_basisElem_𝔾ₘ (i j : ℕ) :
    basisElem (𝔾ₘ (R := R)) i * basisElem 𝔾ₘ j =
      ∑ n ∈ Finset.Icc (max i j) (i + j),
        (n.choose j * j.choose (i + j - n)) • basisElem 𝔾ₘ n := by
  apply ext_coeff; intro n; rw [map_sum]
  simp_rw [map_nsmul, coeff_basisElem, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hn : n ≤ i + j
  · rw [coeff_basisElem_mul, ite_eq_left hn, FormalGroup.𝔾ₘ_toPowerSeries]
    set X₀ : MvPowerSeries (Fin 2) R := MvPowerSeries.X 0
    set X₁ : MvPowerSeries (Fin 2) R := MvPowerSeries.X 1
    have hpow : (X₀ + X₁ + X₀ * X₁) ^ n = ((X₁ * (X₀ + 1)) + X₀) ^ n := by ring
    rw [hpow, add_pow, map_sum,
      Finset.sum_congr rfl fun r hr ↦
        coeff_𝔾ₘ_pow_binom_term (R := R) i j n r hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
    by_cases hmax : max i j ≤ n
    · obtain ⟨hin, hjn⟩ := max_le_iff.mp hmax
      rw [Finset.sum_eq_single j, Finset.sum_eq_single n]
      · rw [ite_eq_left ⟨rfl, hin⟩, ite_eq_left rfl]
      · intro m _ hmn; exact ite_eq_right hmn
      · exact fun h ↦ (h (Finset.mem_Icc.mpr ⟨hmax, hn⟩)).elim
      · intro r _ hrj; exact ite_eq_right (fun ⟨h, _⟩ ↦ hrj h)
      · exact fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))).elim
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro m hm; rw [Finset.mem_Icc] at hm; exact ite_eq_right (by omega)
      · intro r hr; rw [Finset.mem_range] at hr; rw [ite_eq_right]; rintro ⟨rfl, hin⟩
        exact hmax (max_le hin (by omega))
  · rw [coeff_basisElem_mul_of_lt (not_le.mp hn), Finset.sum_eq_zero]
    intro m hm; rw [Finset.mem_Icc] at hm; exact ite_eq_right (by omega)

/-- Degree-one multiplication identity in `R[𝔾ₘ]`: `β_1 * β_1 = β_1 + 2 • β_2`. -/
theorem basisElem_one_mul_basisElem_one_𝔾ₘ :
    basisElem (𝔾ₘ (R := R)) 1 * basisElem 𝔾ₘ 1 = basisElem 𝔾ₘ 1 + 2 • basisElem 𝔾ₘ 2 := by
  rw [basisElem_mul_basisElem_𝔾ₘ, show Finset.Icc (max 1 1) (1 + 1) = {1, 2} by decide,
    Finset.sum_pair (by decide)]; norm_num

/-- Canonical `R`-bialgebra homomorphism `Sym_R(R) →ₐc[R] R[𝔾ₐ]` over an arbitrary commutative ring
`R`, sending the primitive generator `ι(1)` to `β_1` and `ι(1)^k` to `k! • β_k`. -/
def symmetricAlgebraTo𝔾ₐBialgHom :
    SymmetricAlgebra R R →ₐc[R] (𝔾ₐ (R := R)).GroupRing :=
  BialgHom.ofAlgHom
    (SymmetricAlgebra.lift (LinearMap.toSpanSingleton R _ (basisElem (𝔾ₐ (R := R)) 1)))
    (by
      apply SymmetricAlgebra.algHom_ext; ext
      simp [SymmetricAlgebra.counitAlgHom_eq, SymmetricAlgebra.algebraMapInv_ι])
    (by
      apply SymmetricAlgebra.algHom_ext; ext
      simp [Bialgebra.comulAlgHom_apply, (isPrimitiveElem_basisElem_one 𝔾ₐ).comul_eq_tmul_add_tmul,
        add_comm])

/-- `symmetricAlgebraTo𝔾ₐBialgHom` sends the generator `ι r` to `r • basisElem 𝔾ₐ 1`. -/
@[simp, grind =] theorem symmetricAlgebraTo𝔾ₐBialgHom_ι (r : R) :
    symmetricAlgebraTo𝔾ₐBialgHom (SymmetricAlgebra.ι R R r) = r • basisElem 𝔾ₐ 1 := by
  change SymmetricAlgebra.lift _ (SymmetricAlgebra.ι R R r) = _; simp

/-- `symmetricAlgebraTo𝔾ₐBialgHom` sends `ι(1)^k` to `k! • basisElem 𝔾ₐ k`. -/
@[simp, grind =] theorem symmetricAlgebraTo𝔾ₐBialgHom_ι_one_pow (k : ℕ) :
    symmetricAlgebraTo𝔾ₐBialgHom ((SymmetricAlgebra.ι R R 1) ^ k) =
      (k.factorial : R) • basisElem 𝔾ₐ k := by
  rw [map_pow, symmetricAlgebraTo𝔾ₐBialgHom_ι, one_smul, basisElem_one_pow_𝔾ₐ,
    Nat.cast_smul_eq_nsmul]

section RationalAlgebra

private theorem inv_factorial_mul_inv_factorial (i j : ℕ) :
    (i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹ =
      ((i + j).factorial : ℚ)⁻¹ * ((i + j).choose i : ℚ) := by
  have hchoose : ((i + j).choose i : ℚ) * (i.factorial : ℚ) * (j.factorial : ℚ) =
      ((i + j).factorial : ℚ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
    rw [Nat.add_sub_cancel_left] at hnat; exact_mod_cast hnat
  have hf0 : ((i + j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf1 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hf2 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp; linear_combination -hchoose

variable [Algebra ℚ R]

private def symmetricAlgebraTo𝔾ₐInvBialgHom :
    (𝔾ₐ (R := R)).GroupRing →ₐc[R] SymmetricAlgebra R R :=
  let g : (𝔾ₐ (R := R)).GroupRing →ₗ[R] SymmetricAlgebra R R :=
    (basis (𝔾ₐ (R := R))).constr R fun k ↦
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ • (SymmetricAlgebra.ι R R 1) ^ k
  have hg (k : ℕ) : g (basisElem 𝔾ₐ k) =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ • (SymmetricAlgebra.ι R R 1) ^ k := by
    rw [← basis_apply, Module.Basis.constr_basis]
  { toLinearMap := g
    counit_comp := by
      apply linearMap_ext; intro k
      rw [LinearMap.comp_apply, hg, LinearMap.map_smul, counit_basisElem,
        ← Bialgebra.counitAlgHom_apply, map_pow, Bialgebra.counitAlgHom_apply,
        SymmetricAlgebra.counit_ι]
      rcases k with _ | k <;> simp
    map_comp_comul := by
      apply linearMap_ext; intro k
      rw [LinearMap.comp_apply, LinearMap.comp_apply, comul_basisElem, map_sum, hg,
        LinearMap.map_smul,
        TauCeti.Bialgebra.comul_pow_of_primitive _ (SymmetricAlgebra.comul_ι R R 1),
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij; subst hij
      rw [TensorProduct.map_tmul, hg, hg, TensorProduct.smul_tmul_smul,
        ← Nat.cast_smul_eq_nsmul R, smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul,
        ← map_mul, inv_factorial_mul_inv_factorial ij.1 ij.2]
    map_one' := by change g 1 = 1; rw [one_def, hg]; simp
    map_mul' := fun x y ↦ by
      let L := (mulLinearMap 𝔾ₐ).compr₂ g
      let Rmap := (LinearMap.mul R (SymmetricAlgebra R R)).compl₁₂ g g
      change L x y = Rmap x y
      refine LinearMap.congr_fun
        (LinearMap.congr_fun (linearMap_ext fun i ↦ linearMap_ext fun j ↦ ?_) x) y
      simp only [L, Rmap, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, mulLinearMap_apply,
        LinearMap.mul_apply', basisElem_mul_basisElem_𝔾ₐ, map_nsmul, hg]
      rw [← Nat.cast_smul_eq_nsmul R, smul_smul, smul_mul_smul_comm, ← pow_add,
        ← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul, mul_comm ((i + j).choose i : ℚ),
        (inv_factorial_mul_inv_factorial i j).symm] }

private theorem symmetricAlgebraTo𝔾ₐInvBialgHom_basisElem (k : ℕ) :
    symmetricAlgebraTo𝔾ₐInvBialgHom (R := R) (basisElem 𝔾ₐ k) =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ • (SymmetricAlgebra.ι R R 1) ^ k := by
  change (basis (𝔾ₐ (R := R))).constr R _ (basisElem 𝔾ₐ k) = _
  rw [← basis_apply, Module.Basis.constr_basis]

/-- Over any commutative `ℚ`-algebra `R`, `Sym_R(R)` is canonically isomorphic as an `R`-bialgebra
to `(𝔾ₐ : FormalGroup R).GroupRing`, sending `ι(1)^k ↦ k! • β_k` with inverse
`β_k ↦ (k!)⁻¹ • ι(1)^k`. -/
def symmetricAlgebraTo𝔾ₐBialgEquiv :
    SymmetricAlgebra R R ≃ₐc[R] (𝔾ₐ (R := R)).GroupRing :=
  BialgEquiv.ofBialgHom (symmetricAlgebraTo𝔾ₐBialgHom (R := R))
    (symmetricAlgebraTo𝔾ₐInvBialgHom (R := R))
    (by
      apply BialgHom.coe_linearMap_injective; apply linearMap_ext; intro k
      change symmetricAlgebraTo𝔾ₐBialgHom
          (symmetricAlgebraTo𝔾ₐInvBialgHom (R := R) (basisElem 𝔾ₐ k)) =
        basisElem 𝔾ₐ k
      have hsmul (c : R) (z : SymmetricAlgebra R R) :
          symmetricAlgebraTo𝔾ₐBialgHom (c • z) = c • symmetricAlgebraTo𝔾ₐBialgHom z :=
        (symmetricAlgebraTo𝔾ₐBialgHom (R := R) :
          SymmetricAlgebra R R →ₗ[R] (𝔾ₐ (R := R)).GroupRing).map_smul c z
      rw [symmetricAlgebraTo𝔾ₐInvBialgHom_basisElem, hsmul, symmetricAlgebraTo𝔾ₐBialgHom_ι_one_pow,
        smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_smul])
    (by
      apply BialgHom.coe_toAlgHom_injective; apply SymmetricAlgebra.algHom_ext; ext
      change symmetricAlgebraTo𝔾ₐInvBialgHom (R := R)
          (symmetricAlgebraTo𝔾ₐBialgHom (SymmetricAlgebra.ι R R 1)) =
        SymmetricAlgebra.ι R R 1
      rw [symmetricAlgebraTo𝔾ₐBialgHom_ι, one_smul, symmetricAlgebraTo𝔾ₐInvBialgHom_basisElem]
      simp)

/-- The underlying `R`-bialgebra homomorphism of `symmetricAlgebraTo𝔾ₐBialgEquiv` is
`symmetricAlgebraTo𝔾ₐBialgHom`. -/
@[simp, grind =] theorem symmetricAlgebraTo𝔾ₐBialgEquiv_toBialgHom :
    (symmetricAlgebraTo𝔾ₐBialgEquiv (R := R) :
      SymmetricAlgebra R R →ₐc[R] (𝔾ₐ (R := R)).GroupRing) =
      symmetricAlgebraTo𝔾ₐBialgHom := BialgHom.ext fun _ ↦ rfl

/-- `symmetricAlgebraTo𝔾ₐBialgEquiv` sends `ι r` to `r • basisElem 𝔾ₐ 1`. -/
@[simp, grind =] theorem symmetricAlgebraTo𝔾ₐBialgEquiv_ι (r : R) :
    symmetricAlgebraTo𝔾ₐBialgEquiv (R := R) (SymmetricAlgebra.ι R R r) = r • basisElem 𝔾ₐ 1 :=
  symmetricAlgebraTo𝔾ₐBialgHom_ι r

/-- `symmetricAlgebraTo𝔾ₐBialgEquiv` sends `ι(1)^k` to `k! • basisElem 𝔾ₐ k`. -/
@[simp, grind =] theorem symmetricAlgebraTo𝔾ₐBialgEquiv_ι_one_pow (k : ℕ) :
    symmetricAlgebraTo𝔾ₐBialgEquiv (R := R) ((SymmetricAlgebra.ι R R 1) ^ k) =
      (k.factorial : R) • basisElem 𝔾ₐ k :=
  symmetricAlgebraTo𝔾ₐBialgHom_ι_one_pow k

/-- The inverse `symmetricAlgebraTo𝔾ₐBialgEquiv.symm` sends `basisElem 𝔾ₐ k` to
`(k!)⁻¹ • ι(1)^k`. -/
@[simp, grind =] theorem symmetricAlgebraTo𝔾ₐBialgEquiv_symm_basisElem (k : ℕ) :
    (symmetricAlgebraTo𝔾ₐBialgEquiv (R := R)).symm (basisElem 𝔾ₐ k) =
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ • (SymmetricAlgebra.ι R R 1) ^ k :=
  symmetricAlgebraTo𝔾ₐInvBialgHom_basisElem k

/-- **Cartier–Milnor–Moore isomorphism for one-dimensional formal group rings**: over any
commutative `ℚ`-algebra `R` and for any one-dimensional formal group law `F` over `R`, the
symmetric algebra `Sym_R(R)` is canonically isomorphic as an `R`-bialgebra to `F.GroupRing` via
`(exp_F)_* ∘ symmetricAlgebraTo𝔾ₐBialgEquiv`. -/
def symmetricAlgebraBialgEquiv (F : FormalGroup R) :
    SymmetricAlgebra R R ≃ₐc[R] F.GroupRing :=
  symmetricAlgebraTo𝔾ₐBialgEquiv.trans (congr F.logIso.symm)

/-- Definitional factorization of `symmetricAlgebraBialgEquiv F`. -/
theorem symmetricAlgebraBialgEquiv_def (F : FormalGroup R) :
    symmetricAlgebraBialgEquiv F =
      symmetricAlgebraTo𝔾ₐBialgEquiv.trans (congr F.logIso.symm) := by
  rw [symmetricAlgebraBialgEquiv]

/-- Applying `symmetricAlgebraBialgEquiv F` factors through `symmetricAlgebraTo𝔾ₐBialgEquiv` and
`map F.expHom`. -/
@[grind =]
theorem symmetricAlgebraBialgEquiv_apply (F : FormalGroup R) (x : SymmetricAlgebra R R) :
    symmetricAlgebraBialgEquiv F x = map F.expHom (symmetricAlgebraTo𝔾ₐBialgEquiv x) := by
  change congr F.logIso.symm (symmetricAlgebraTo𝔾ₐBialgEquiv x) = _
  rw [congr_apply, TauCeti.FormalGroupIso.symm_toHom, F.logIso_invHom]

/-- Applying `(symmetricAlgebraBialgEquiv F).symm` factors through `map F.logHom` and
`symmetricAlgebraTo𝔾ₐBialgEquiv.symm`. -/
@[simp, grind =]
theorem symmetricAlgebraBialgEquiv_symm_apply (F : FormalGroup R) (y : F.GroupRing) :
    (symmetricAlgebraBialgEquiv F).symm y =
      symmetricAlgebraTo𝔾ₐBialgEquiv.symm (map F.logHom y) := by
  change symmetricAlgebraTo𝔾ₐBialgEquiv.symm ((congr F.logIso.symm).symm y) = _
  rw [congr_symm, TauCeti.FormalGroupIso.symm_symm, congr_apply, F.logIso_toHom]

/-- `symmetricAlgebraBialgEquiv F` sends the generator `ι r` to `r • basisElem F 1`. -/
@[simp, grind =] theorem symmetricAlgebraBialgEquiv_ι (F : FormalGroup R) (r : R) :
    symmetricAlgebraBialgEquiv F (SymmetricAlgebra.ι R R r) = r • basisElem F 1 := by
  have hsmul : map F.expHom (r • basisElem 𝔾ₐ 1) = r • map F.expHom (basisElem 𝔾ₐ 1) :=
    (map F.expHom : (𝔾ₐ (R := R)).GroupRing →ₗ[R] F.GroupRing).map_smul r _
  rw [symmetricAlgebraBialgEquiv_apply, symmetricAlgebraTo𝔾ₐBialgEquiv_ι, hsmul,
    map_basisElem_one, F.expHom_toPowerSeries, F.coeff_one_exp, one_smul]

/-- Composing `symmetricAlgebraBialgEquiv F` with pushforward along `F.logHom` recovers
`symmetricAlgebraTo𝔾ₐBialgEquiv`. -/
@[simp, grind =] theorem map_logHom_comp_symmetricAlgebraBialgEquiv (F : FormalGroup R) :
    (map F.logHom).comp (symmetricAlgebraBialgEquiv F : SymmetricAlgebra R R →ₐc[R] F.GroupRing) =
      (symmetricAlgebraTo𝔾ₐBialgEquiv (R := R) :
        SymmetricAlgebra R R →ₐc[R] (𝔾ₐ (R := R)).GroupRing) := by
  refine BialgHom.ext fun x ↦ ?_
  rw [BialgHom.comp_apply, BialgEquiv.coe_toBialgHom, symmetricAlgebraBialgEquiv_apply,
    ← BialgHom.comp_apply, ← map_comp, ← F.logIso_toHom, ← F.logIso_invHom,
    F.logIso.toHom_comp_invHom, map_id, BialgHom.id_apply, BialgEquiv.coe_toBialgHom]

/-- Composing `symmetricAlgebraTo𝔾ₐBialgEquiv` with `map F.expHom` recovers
`symmetricAlgebraBialgEquiv F`. -/
@[simp, grind =] theorem map_expHom_comp_symmetricAlgebraTo𝔾ₐBialgHom (F : FormalGroup R) :
    (map F.expHom).comp (symmetricAlgebraTo𝔾ₐBialgHom (R := R)) =
      (symmetricAlgebraBialgEquiv F : SymmetricAlgebra R R →ₐc[R] F.GroupRing) :=
  BialgHom.ext fun x ↦ (symmetricAlgebraBialgEquiv_apply F x).symm

end RationalAlgebra

end Specializations

end

end PaperLib.FormalGroup.GroupRing
