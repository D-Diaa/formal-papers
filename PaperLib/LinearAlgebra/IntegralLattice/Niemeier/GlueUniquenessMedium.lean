/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Niemeier
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Complement
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Triality

/-!
# Glue-Code Uniqueness for `A₆⁴`, `A₄⁶`, and `A₇² D₅²`

This module provides shared systematic-basis, signed-permutation, and `D₄` triality-reflection
machinery for rootful Niemeier glue modules, and proves unconditionally under standard Lean axioms
that for the three medium-large rootful Niemeier root systems `A₆⁴`, `A₄⁶`, and `A₇² D₅²`
(`TauCeti.RootfulNiemeierType.a6Fourth`, `.a4Sixth`, and `.a7SquaredD5Squared`), every Lagrangian
root-free glue subgroup `H` of `r.glueModule` produces a glued lattice isometric to `r.lattice`.

## Main results

* `PaperLib.NiemeierClassification.systematic_basis_zmod`
* `PaperLib.NiemeierClassification.exists_typeD4_isometry_of_distinct`
* `PaperLib.NiemeierClassification.nonempty_isometry_gluedLattice_a6Fourth`
* `PaperLib.NiemeierClassification.nonempty_isometry_gluedLattice_a4Sixth`
* `PaperLib.NiemeierClassification.nonempty_isometry_gluedLattice_a7SquaredD5Squared`
-/

public section

namespace PaperLib.NiemeierClassification

open TauCeti TauCeti.DynkinType TauCeti.IntegralLattice

/-! ### General glue-module, cardinality, and systematic-basis helpers -/

private theorem natCard_of_isLagrangian (r : RootfulNiemeierType)
    {H : AddSubgroup r.glueModule} (hH : r.glueModule.IsLagrangian H) :
    Nat.card H = r.glueOrder :=
  Nat.pow_left_injective (by decide : 2 ≠ 0) <| by
    dsimp only
    rw [FiniteBilinearModule.IsLagrangian.card_sq _ hH.toFiniteBilinearModule
      (isNondegenerate_pi_glueAlphabet _ _), r.glueOrder_sq_eq_natCard_glueModule]

private theorem addSubgroup_eq_of_le_of_natCard_eq {G : Type*} [AddCommGroup G] [Finite G]
    {K H : AddSubgroup G} (hle : K ≤ H) (hcard : Nat.card K = Nat.card H) : K = H := by
  have : Fintype G := Fintype.ofFinite G; classical
  exact SetLike.coe_injective <| Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) hle
    (by simpa [Nat.card_eq_fintype_card] using hcard.ge)

private theorem exists_int_two_mul_eq_sum_glueMinimum {ι : Type*} [Fintype ι]
    {t : ι → DynkinType} {ht : ∀ i, (t i).IsSimplyLaced}
    {w : FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)}
    (hq : (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)).quadratic w = 0) :
    ∃ k : ℤ, ∑ i, (t i).glueMinimum (ht i) (w i) = 2 * (k : ℚ) := by
  rw [quadratic_pi_glueAlphabet_eq_sum_glueMinimum_div_two, AddCircle.coe_eq_zero_iff] at hq
  obtain ⟨k, hk⟩ := hq; simp only [zsmul_eq_mul, mul_one] at hk; exact ⟨k, by linarith⟩

private theorem sum_mul_eq_zero_of_pi_typeA_pairing_eq_zero {m n : ℕ}
    {x y : Fin m → ZMod (n + 1)}
    (hp : (FiniteQuadraticModule.pi fun _ : Fin m ↦
      (A n).glueAlphabet (isSimplyLaced_A n)).toFiniteBilinearModule.pairing x y = 0) :
    ∑ i, x i * y i = 0 := by
  have hp' := (FiniteQuadraticModule.pi_pairing
    (A := fun _ : Fin m ↦ (A n).glueAlphabet (isSimplyLaced_A n)) x y).symm.trans hp
  have hterm : ∀ i,
      ((A n).glueAlphabet (isSimplyLaced_A n)).toFiniteBilinearModule.pairing (x i) (y i) =
        (((((x i).val : ℚ) * ((y i).val : ℚ) * (n : ℚ)) /
          ((n : ℚ) + 1) : ℚ) : AddCircle (1 : ℚ)) := fun i ↦ by
    change (typeAStandardQuadraticModule n).toFiniteBilinearModule.pairing (x i) (y i) = _
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
      typeAStandardQuadraticModule_pairing_intCast n ((x i).val : ℤ) ((y i).val : ℤ)
  simp_rw [hterm, ← QuotientAddGroup.mk_sum] at hp'
  rw [show (∑ i : Fin m, (((x i).val : ℚ) * ((y i).val : ℚ) * (n : ℚ)) / ((n : ℚ) + 1)) =
      (((∑ i : Fin m, (x i).val * (y i).val : ℕ) * n : ℕ) : ℚ) / ((n : ℚ) + 1) by
    rw [← Finset.sum_div, ← Finset.sum_mul]; push_cast; rfl, AddCircle.coe_eq_zero_iff] at hp'
  obtain ⟨k, hk⟩ := hp'; simp only [zsmul_eq_mul, mul_one] at hk
  have hz : (((∑ i : Fin m, (x i).val * (y i).val : ℕ) * n : ℕ) : ℤ) = k * ((n : ℤ) + 1) := by
    exact_mod_cast (div_eq_iff (by positivity : ((n : ℚ) + 1) ≠ 0)).mp hk.symm
  have hdvd : ((n + 1 : ℕ) : ℤ) ∣ ((∑ i : Fin m, (x i).val * (y i).val : ℕ) : ℤ) * (n : ℤ) :=
    ⟨k, by push_cast at hz ⊢; linarith⟩
  have hcop : IsCoprime ((n + 1 : ℕ) : ℤ) (n : ℤ) := ⟨1, -1, by push_cast; ring⟩
  have h0 : ((∑ i : Fin m, (x i).val * (y i).val : ℕ) : ZMod (n + 1)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr <| Int.natCast_dvd_natCast.mp <|
      hcop.dvd_of_dvd_mul_right hdvd
  simpa only [Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val] using h0

/-- Any `k`-dimensional subspace `C` of `Fin n → F` admits a coordinate permutation putting it in
systematic form `[I_k | P]`. -/
private theorem exists_perm_systematic_basis {F : Type*} [Field F] {n k : ℕ} (hkn : k ≤ n)
    (C : Submodule F (Fin n → F)) (hdim : Module.finrank F C = k) :
    ∃ (σ : Equiv.Perm (Fin n)) (v : Fin k → Fin n → F), (∀ i, v i ∈ C) ∧
      (∀ i j : Fin k, v i (σ (Fin.castLE hkn j)) = if j = i then 1 else 0) := by
  let eval : Fin n → Module.Dual F C := fun j ↦ (LinearMap.proj j).comp C.subtype
  have hspan : Submodule.span F (Set.range eval) = ⊤ := by
    rw [eq_top_iff]; intro φ _
    obtain ⟨ψ, rfl⟩ := (LinearMap.dualMap_surjective_iff (f := C.subtype)).mpr
      Subtype.val_injective φ
    rw [show C.subtype.dualMap ψ = ∑ j : Fin n, ψ (Pi.single j 1) • eval j by
      ext x; change ψ (x : Fin n → F) = (∑ j : Fin n, ψ (Pi.single j 1) • eval j) x
      conv_lhs => rw [← Finset.univ_sum_single (x : Fin n → F)]
      rw [map_sum, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show Pi.single j ((x : Fin n → F) j) = (x : Fin n → F) j • Pi.single j (1 : F) by
        ext l; simp [Pi.single_apply], map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        mul_comm]; rfl]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent F (Set.range eval)
  rw [hspan] at hs_span
  have hs_fin : s.Finite := (Set.finite_range eval).subset hs_sub
  have : Finite s := hs_fin.to_subtype
  let sFin := hs_fin.toFinset
  have hsFin_card : sFin.card = k := by
    let b := Module.Basis.mk hs_li (by simp [hs_span])
    rw [show sFin.card = Nat.card (sFin : Set (Module.Dual F C)) by simp,
      Set.Finite.coe_toFinset hs_fin, ← Module.finrank_eq_nat_card_basis b,
      Subspace.dual_finrank_eq, hdim]
  choose idx hidx using fun f : sFin ↦ hs_sub (hs_fin.mem_toFinset.mp f.2)
  have hidx_inj : Function.Injective idx := fun a b hab ↦
    Subtype.ext (by rw [← hidx a, ← hidx b, hab])
  let eFin : Fin k ≃ sFin := (Fintype.equivFinOfCardEq (by simpa using hsFin_card)).symm
  let emb : Fin k ↪ Fin n := ⟨fun i ↦ idx (eFin i), hidx_inj.comp eFin.injective⟩
  let A : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hkn)
  let B : Finset (Fin n) := Finset.univ.map emb
  have hcomp_card : Fintype.card {x : Fin n // x ∉ A} = Fintype.card {x : Fin n // x ∉ B} := by
    simp only [show ∀ S : Finset (Fin n), Fintype.card {x : Fin n // x ∉ S} = Sᶜ.card from
      fun S ↦ by simpa only [Finset.mem_compl] using Fintype.card_coe Sᶜ, Finset.card_compl, A, B]
    simp
  let eA : {x // x ∈ A} ≃ Fin k :=
    { toFun := fun x ↦ ⟨x.1.1, by rcases Finset.mem_map.mp x.2 with ⟨i, _, hi⟩; simp [← hi]⟩
      invFun := fun i ↦ ⟨Fin.castLE hkn i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  let eB : Fin k ≃ {x // x ∈ B} := Equiv.ofBijective
    (fun i ↦ ⟨emb i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h ↦ emb.injective (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦ by
      rcases Finset.mem_map.mp hy with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩
  let σ : Equiv.Perm (Fin n) := ((Equiv.sumCompl (· ∈ A)).symm.trans
    ((eA.trans eB).sumCongr (Fintype.equivOfCardEq hcomp_card))).trans (Equiv.sumCompl (· ∈ B))
  have hσ : ∀ j : Fin k, σ (Fin.castLE hkn j) = emb j := fun j ↦ by
    change Equiv.sumCompl (· ∈ B) (((eA.trans eB).sumCongr _)
      ((Equiv.sumCompl (· ∈ A)).symm (Fin.castLE hkn j))) = emb j
    have hmem : Fin.castLE hkn j ∈ A := Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
    rw [Equiv.sumCompl_symm_apply_of_pos hmem]; rfl
  let π : C →ₗ[F] (Fin k → F) := LinearMap.pi fun j ↦ eval (σ (Fin.castLE hkn j))
  have hπ_inj : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    have hzero_s : ∀ f ∈ s, f x = 0 := fun f hf ↦ by
      let j : Fin k := eFin.symm ⟨f, hs_fin.mem_toFinset.mpr hf⟩
      have hfj : eval (σ (Fin.castLE hkn j)) = f := by
        rw [hσ j]; change eval (idx (eFin (eFin.symm _))) = f; simp [hidx]
      simpa [π, hfj] using congrFun hx j
    ext j
    change eval j x = 0
    exact Submodule.span_induction (p := fun f _ ↦ f x = 0) hzero_s (by simp)
      (fun _ _ _ _ hf hg ↦ by simp [hf, hg]) (fun _ _ _ hf ↦ by simp [hf])
      (hs_span.symm ▸ Submodule.mem_top : eval j ∈ Submodule.span F s)
  let πEquiv : C ≃ₗ[F] (Fin k → F) := LinearEquiv.ofBijective π
    ⟨hπ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hdim, Module.finrank_fin_fun])).mp hπ_inj⟩
  refine ⟨σ, fun i ↦ (πEquiv.symm (Pi.single i 1) : Fin n → F), fun i ↦ (πEquiv.symm _).2,
    fun i j ↦ ?_⟩
  have h := congrFun (πEquiv.apply_symm_apply (Pi.single i (1 : F))) j
  rw [show πEquiv (πEquiv.symm (Pi.single i (1 : F))) = π (πEquiv.symm (Pi.single i (1 : F)))
    from rfl] at h
  simpa only [π, LinearMap.pi_apply, eval, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.coe_subtype, Pi.single_apply] using h

private def addSubgroupToSubmoduleZMod {m p : ℕ} [NeZero p] (H : AddSubgroup (Fin m → ZMod p)) :
    Submodule (ZMod p) (Fin m → ZMod p) where
  carrier := H; add_mem' := H.add_mem; zero_mem' := H.zero_mem
  smul_mem' a x hx :=
    (show a • x = a.val • x by ext i; simp [nsmul_eq_mul]) ▸ H.nsmul_mem hx a.val

private theorem finrank_addSubgroupToSubmoduleZMod {m p k : ℕ} [Fact p.Prime]
    (H : AddSubgroup (Fin m → ZMod p)) (hcard : Nat.card H = p ^ k) :
    Module.finrank (ZMod p) (addSubgroupToSubmoduleZMod H) = k := by
  have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := addSubgroupToSubmoduleZMod H)
  rw [Nat.card_zmod] at h1
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt (h1.symm.trans hcard)

/-- Every subgroup `H` of `Fin m → ZMod p` (for prime `p`) of order `p ^ k` admits a coordinate
permutation `σ` and generators in systematic form `[I_k | P]`. -/
theorem systematic_basis_zmod {m p k : ℕ} (hp : p.Prime) (hkm : k ≤ m)
    (H : AddSubgroup (Fin m → ZMod p)) (hcard : Nat.card H = p ^ k) :
    ∃ (σ : Equiv.Perm (Fin m)) (v : Fin k → Fin m → ZMod p), (∀ i, v i ∈ H) ∧
      (∀ i j : Fin k, v i (σ (Fin.castLE hkm j)) = if j = i then 1 else 0) :=
  have : Fact p.Prime := ⟨hp⟩
  exists_perm_systematic_basis hkm (addSubgroupToSubmoduleZMod H)
    (finrank_addSubgroupToSubmoduleZMod H hcard)

private theorem units_smul_units_smul {G : Type*} [AddCommGroup G] (u : ℤˣ) (x : G) :
    u • u • x = x := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private theorem units_zmod_sq {p : ℕ} (u : ℤˣ) :
    ((u : ℤ) : ZMod p) * ((u : ℤ) : ZMod p) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Signed coordinate permutation on `Fin m → ZMod (n + 1)` acting by
`j ↦ u (σ⁻¹ j) • w (σ⁻¹ j)`. -/
@[expose] def signedPermAddEquiv {m n : ℕ} (u : Fin m → ℤˣ) (σ : Equiv.Perm (Fin m)) :
    (Fin m → ZMod (n + 1)) ≃+ (Fin m → ZMod (n + 1)) where
  toFun w j := u (σ.symm j) • w (σ.symm j)
  invFun w i := u i • w (σ i)
  left_inv w := by ext i; dsimp only; rw [Equiv.symm_apply_apply, units_smul_units_smul]
  right_inv w := by ext j; dsimp only; rw [Equiv.apply_symm_apply, units_smul_units_smul]
  map_add' _ _ := by ext j; simp [smul_add]

@[simp]
theorem signedPermAddEquiv_apply {m n : ℕ} (u : Fin m → ℤˣ) (σ : Equiv.Perm (Fin m))
    (w : Fin m → ZMod (n + 1)) (j : Fin m) :
    signedPermAddEquiv (n := n) u σ w j = u (σ.symm j) • w (σ.symm j) := rfl

@[simp]
theorem signedPermAddEquiv_symm_apply {m n : ℕ} (u : Fin m → ℤˣ) (σ : Equiv.Perm (Fin m))
    (w : Fin m → ZMod (n + 1)) (i : Fin m) :
    (signedPermAddEquiv (n := n) u σ).symm w i = u i • w (σ i) := rfl

/-- Signed-permutation equivalence of subgroups of `Fin m → ZMod (n + 1)` is transitive. -/
theorem exists_signedPerm_trans {m n : ℕ}
    {H₁ H₂ H₃ : AddSubgroup (Fin m → ZMod (n + 1))}
    (h12 : ∃ u σ, H₁.map (signedPermAddEquiv (n := n) u σ).toAddMonoidHom = H₂)
    (h23 : ∃ u σ, H₂.map (signedPermAddEquiv (n := n) u σ).toAddMonoidHom = H₃) :
    ∃ u σ, H₁.map (signedPermAddEquiv (n := n) u σ).toAddMonoidHom = H₃ := by
  rcases h12 with ⟨u₁, σ₁, rfl⟩; rcases h23 with ⟨u₂, σ₂, rfl⟩
  have hc : ∀ x, signedPermAddEquiv (n := n) u₂ σ₂ (signedPermAddEquiv (n := n) u₁ σ₁ x) =
      signedPermAddEquiv (n := n) (fun i ↦ u₂ (σ₁ i) * u₁ i) (σ₂ * σ₁) x := fun x ↦ by
    ext j
    simp only [signedPermAddEquiv_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
      Equiv.apply_symm_apply, mul_smul]
  refine ⟨fun i ↦ u₂ (σ₁ i) * u₁ i, σ₂ * σ₁, ?_⟩
  ext w; simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, (hc x).trans h⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, (hc x).symm.trans h⟩⟩

/-- Signed coordinate permutations preserve the standard dot-product orthogonality relation on
`Fin m → ZMod (n + 1)`. -/
theorem pair_signedPerm_eq {m n : ℕ} (u : Fin m → ℤˣ) (σ : Equiv.Perm (Fin m))
    {x y : Fin m → ZMod (n + 1)} (h : ∑ i, x i * y i = 0) :
    ∑ i, signedPermAddEquiv (n := n) u σ x i * signedPermAddEquiv (n := n) u σ y i = 0 := by
  have ht : ∀ i, (u i • x i) * (u i • y i) = x i * y i := fun i ↦ by
    simp only [Units.smul_def, zsmul_eq_mul]; linear_combination (x i * y i) * units_zmod_sq (u i)
  simpa [signedPermAddEquiv_apply, ht] using (Equiv.sum_comp σ.symm (fun i ↦ x i * y i)).trans h

private theorem ofEq_self {A : FiniteQuadraticModule} (h : A = A) (x : A) :
    FiniteQuadraticModule.Isometry.ofEq h x = x := by
  rw [FiniteQuadraticModule.Isometry.ofEq_rfl]; rfl

/-- The sign-negation isometry `Isometry.unitsSMul v` on a simply-laced root lattice induces
scalar multiplication by `v : ℤˣ` on its glue alphabet. -/
theorem glueAlphabetIsometry_unitsSMul {d : DynkinType} (hv : d.Valid)
    (hl : d.IsSimplyLaced) (v : ℤˣ) (x : d.glueAlphabet hl) :
    d.glueAlphabetIsometry hv hl (v • x) =
      (Isometry.unitsSMul v (d.rootLattice hl)).discriminantQuadraticIsometry
        (d.isEven_rootLattice hl) (d.glueAlphabetIsometry hv hl x) := by
  let iso := d.glueAlphabetIsometry hv hl
  have h1 := Isometry.discriminantQuadraticIsometry_apply
    (Isometry.unitsSMul v (d.rootLattice hl)) (d.isEven_rootLattice hl) (iso x)
  have h2 := Isometry.discriminantGroupEquiv_unitsSMul_apply v (d.rootLattice hl) (iso x)
  exact ((Units.smul_def v x).symm ▸ map_zsmul iso.toAddEquiv (v : ℤ) x).trans
    (h2.symm.trans h1.symm)

/-- Transport an isometry of glued lattices from an explicit indexed family of Dynkin types back to
`r.componentType` and `r.lattice`. -/
theorem nonempty_isometry_of_explicit_family
    (r : RootfulNiemeierType) {m : ℕ} (t : Fin m → DynkinType)
    (ht : ∀ i, (t i).IsSimplyLaced) (hv : ∀ i, (t i).Valid) (hm : r.components.length = m)
    (hc : ∀ i : Fin r.components.length, t (Fin.cast hm i) = r.componentType i)
    (H : AddSubgroup r.glueModule) (hH : r.glueModule.IsLagrangian H)
    (hiso : Nonempty (Isometry
      (gluedLattice t ht hv (H.map (r.glueModuleIsometry ht hm hc).toAddEquiv.toAddMonoidHom)
        ((FiniteQuadraticModule.Isometry.isIsotropic_map_iff _
          (r.glueModuleIsometry ht hm hc) H).mpr hH.isIsotropic))
      (gluedLattice t ht hv
        (r.glueSubgroup.map (r.glueModuleIsometry ht hm hc).toAddEquiv.toAddMonoidHom)
        ((FiniteQuadraticModule.Isometry.isIsotropic_map_iff _
          (r.glueModuleIsometry ht hm hc) r.glueSubgroup).mpr r.isIsotropic_glueSubgroup)))) :
    Nonempty (Isometry
      (gluedLattice r.componentType r.isSimplyLaced_componentType r.valid_componentType
        H hH.isIsotropic) r.lattice) := by
  subst hm; let φ := r.glueModuleIsometry ht rfl hc
  have hidx : ∀ k, r.componentType ((Equiv.refl _) k) = t k := fun k ↦ (hc k).symm
  have hcongr_eq : ∀ w : r.glueModule,
      piGlueAlphabetCongr r.componentType r.isSimplyLaced_componentType (Equiv.refl _) hidx w =
        φ w := fun w ↦ by
    ext k; rw [piGlueAlphabetCongr_apply]; exact (r.glueModuleIsometry_apply ht rfl hc w k).symm
  have hmem : ∀ (M : AddSubgroup r.glueModule) (w : r.glueModule),
      φ w ∈ M.map φ.toAddEquiv.toAddMonoidHom ↔ w ∈ M := fun M w ↦
    ⟨fun ⟨x, hx, h⟩ ↦ φ.injective h ▸ hx, fun hx ↦ ⟨w, hx, rfl⟩⟩
  have e1 := gluedLatticeIsometryOfEq r.componentType r.isSimplyLaced_componentType
    r.valid_componentType H hH.isIsotropic hv
    ((FiniteQuadraticModule.Isometry.isIsotropic_map_iff _ φ H).mpr hH.isIsotropic)
    (Equiv.refl _) hidx fun w ↦ by rw [hcongr_eq w]; exact hmem H w
  have e3 := gluedLatticeIsometryOfEq r.componentType r.isSimplyLaced_componentType
    r.valid_componentType r.glueSubgroup r.isIsotropic_glueSubgroup hv
    ((FiniteQuadraticModule.Isometry.isIsotropic_map_iff _ φ r.glueSubgroup).mpr
      r.isIsotropic_glueSubgroup)
    (Equiv.refl _) hidx fun w ↦ by rw [hcongr_eq w]; exact hmem r.glueSubgroup w
  rcases hiso with ⟨e2⟩; rw [r.lattice_def]; exact ⟨(e1.trans e2).trans e3.symm⟩

private noncomputable def gluedLattice_isometry_of_subgroup_eq {m : ℕ} {t : Fin m → DynkinType}
    {ht : ∀ i, (t i).IsSimplyLaced} (hv : ∀ i, (t i).Valid)
    {H K : AddSubgroup (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i))}
    (hH : (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)).IsIsotropic H)
    (hK : (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)).IsIsotropic K)
    (heq : H = K) : Isometry (gluedLattice t ht hv H hH) (gluedLattice t ht hv K hK) := by
  subst heq; exact Isometry.refl _

/-- Reduce glued-lattice isometry for a pure `A_n^m` Niemeier type to finding a signed coordinate
permutation carrying the explicit glue subgroup onto the canonical generator list. -/
theorem nonempty_isometry_of_typeA_explicit
    (r : RootfulNiemeierType) {m n : ℕ} (hvA : (A n).Valid) (hm : r.components.length = m)
    (hc : ∀ i : Fin r.components.length, A n = r.componentType i)
    (hvalid : ∀ l ∈ (r.glueWords : Set (List ℕ)),
      List.ofFn (fun i : Fin m ↦ ((l.getD i.val 0 : ZMod (n + 1)).val)) = l)
    (H : AddSubgroup r.glueModule) (hH : r.glueModule.IsLagrangian H)
    (hmin : ∀ w ∈ H, w ≠ 0 →
      4 ≤ ∑ i, (r.componentType i).glueMinimum (r.isSimplyLaced_componentType i) (w i))
    (hex : ∀ H₁ : AddSubgroup (Fin m → ZMod (n + 1)), Nat.card H₁ = r.glueOrder →
      (∀ x ∈ H₁, ∀ y ∈ H₁, ∑ i : Fin m, x i * y i = 0) →
      (∀ w ∈ H₁, ∃ k : ℤ, ∑ i : Fin m, (A n).glueMinimum (isSimplyLaced_A n) (w i) = 2 * k) →
      (∀ w ∈ H₁, w ≠ 0 → 4 ≤ ∑ i : Fin m, (A n).glueMinimum (isSimplyLaced_A n) (w i)) →
      ∃ (u : Fin m → ℤˣ) (σ : Equiv.Perm (Fin m)),
        ∀ l ∈ r.glueWords,
          typeAGlueWordOfDigits n m l ∈ H₁.map (signedPermAddEquiv (n := n) u σ).toAddMonoidHom) :
    Nonempty (Isometry
      (gluedLattice r.componentType r.isSimplyLaced_componentType r.valid_componentType
        H hH.isIsotropic) r.lattice) := by
  let φ := r.glueModuleIsometry (fun _ : Fin m ↦ isSimplyLaced_A n) hm hc
  let H₁ : AddSubgroup (Fin m → ZMod (n + 1)) := H.map φ.toAddEquiv.toAddMonoidHom
  let H₂ : AddSubgroup (Fin m → ZMod (n + 1)) := r.glueSubgroup.map φ.toAddEquiv.toAddMonoidHom
  have hL₁ : (FiniteQuadraticModule.pi fun _ : Fin m ↦
      (A n).glueAlphabet (isSimplyLaced_A n)).IsLagrangian H₁ :=
    (FiniteQuadraticModule.Isometry.isLagrangian_map_iff _ φ H).mpr hH
  have hH2 : (FiniteQuadraticModule.pi fun _ : Fin m ↦
      (A n).glueAlphabet (isSimplyLaced_A n)).IsIsotropic H₂ :=
    (FiniteQuadraticModule.Isometry.isIsotropic_map_iff _ φ r.glueSubgroup).mpr
      r.isIsotropic_glueSubgroup
  have hcard₁ : Nat.card H₁ = r.glueOrder :=
    (AddSubgroup.card_map_of_injective φ.toAddEquiv.injective).trans (natCard_of_isLagrangian r hH)
  obtain ⟨u, σ, hgen⟩ := hex H₁ hcard₁
    (fun x hx y hy ↦ sum_mul_eq_zero_of_pi_typeA_pairing_eq_zero
      ((FiniteBilinearModule.isIsotropic_def _).mp
        (FiniteQuadraticModule.IsIsotropic.toFiniteBilinearModule _ hL₁.isIsotropic) x hx y hy))
    (fun w hw ↦ exists_int_two_mul_eq_sum_glueMinimum
      ((FiniteQuadraticModule.isIsotropic_def _).mp hL₁.isIsotropic w hw))
    (by rintro _ ⟨w, hw, rfl⟩ hw0
        exact (hmin w hw fun h ↦ hw0 (by rw [h]; exact map_zero φ.toAddEquiv.toAddMonoidHom)
          ).trans_eq
            (r.sum_glueMinimum_glueModuleIsometry (fun _ ↦ isSimplyLaced_A n) hm hc w).symm)
  let K := H₁.map (signedPermAddEquiv (n := n) u σ).toAddMonoidHom
  have hle : H₂ ≤ K := by
    have heq2 : H₂ = AddSubgroup.closure
        (typeAGlueWordOfDigits n m '' (r.glueWords : Set (List ℕ))) :=
      (r.map_glueSubgroup_glueModuleIsometry (fun _ : Fin m ↦ isSimplyLaced_A n) hm hc).trans
        (congrArg AddSubgroup.closure (decoded_typeA_eq_image_ofDigits n m _ hvalid))
    exact heq2 ▸ (AddSubgroup.closure_le K).mpr (by rintro _ ⟨l, hl, rfl⟩; exact hgen l hl)
  have hEq : K = H₂ := (addSubgroup_eq_of_le_of_natCard_eq hle <|
    ((AddSubgroup.card_map_of_injective φ.toAddEquiv.injective).trans
      (natCard_of_isLagrangian r r.isLagrangian_glueSubgroup)).trans
      ((AddSubgroup.card_map_of_injective (signedPermAddEquiv (n := n) u σ).injective).trans
        hcard₁).symm).symm
  exact nonempty_isometry_of_explicit_family r (fun _ ↦ A n) (fun _ ↦ isSimplyLaced_A n)
    (fun _ ↦ hvA) hm hc H hH
    ⟨gluedLatticeIsometry (fun _ : Fin m ↦ A n) (fun _ ↦ isSimplyLaced_A n) (fun _ ↦ hvA)
      H₁ hL₁.isIsotropic (fun _ ↦ hvA) hH2
      ((Isometry.pi fun i ↦ Isometry.unitsSMul (u i) ((A n).rootLattice (isSimplyLaced_A n))).trans
        (Isometry.piCongrLeft (fun _ ↦ (A n).rootLattice (isSimplyLaced_A n)) σ))
      (fun w j ↦ u (σ.symm j) • w (σ.symm j))
      (discriminantQuadraticIsometry_signedPerm_glueWordIsometry hvA u σ)
      (fun w ↦ by
        change signedPermAddEquiv (n := n) u σ w ∈ H₂ ↔ (w : Fin m → ZMod (n + 1)) ∈ H₁
        rw [← hEq]
        exact ⟨fun ⟨x, hx, hx'⟩ ↦ (signedPermAddEquiv (n := n) u σ).injective hx' ▸ hx,
          fun hw ↦ ⟨w, hw, rfl⟩⟩)⟩

/-! ### The reflection and full `S₃` action on the `D₄` glue alphabet -/

private def flip4Fun (x : Fin 4 → ℚ) : Fin 4 → ℚ := fun i ↦ if i = ⊤ then -x i else x i

private theorem flip4Fun_mem_checkerboardCarrier {x : Fin 4 → ℚ}
    (hx : x ∈ checkerboardCarrier 4) : flip4Fun x ∈ checkerboardCarrier 4 := by
  rw [← checkerboardLattice_carrier, mem_checkerboardLattice_carrier_iff] at hx ⊢
  rcases hx with ⟨hz, m, hm⟩; choose z hz using hz
  refine ⟨fun i ↦ by unfold flip4Fun; split_ifs; · exact ⟨-z i, by simp [hz i]⟩
                     · exact ⟨z i, hz i⟩, m - z ⊤, ?_⟩
  have hsum : ∑ i : Fin 4, flip4Fun x i = (∑ i : Fin 4, x i) - 2 * x ⊤ := by
    simp [flip4Fun, Fin.sum_univ_four, Fin.top_eq_last]; ring
  rw [hsum, hm, hz ⊤]; push_cast; ring

private theorem flip4Fun_flip4Fun (x : Fin 4 → ℚ) : flip4Fun (flip4Fun x) = x := by
  ext i; simp only [flip4Fun]; split_ifs <;> simp

private noncomputable def checkerboardFlip4 :
    Isometry (checkerboardLattice 4) (checkerboardLattice 4) where
  toIsometryEquiv :=
    { toLinearEquiv :=
        { toFun := flip4Fun, invFun := flip4Fun,
          map_add' := fun _ _ ↦ by ext i; simp only [flip4Fun, Pi.add_apply]; split_ifs <;> ring,
          map_smul' := fun _ _ ↦ by
            ext i; simp only [flip4Fun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            split_ifs <;> ring,
          left_inv := flip4Fun_flip4Fun, right_inv := flip4Fun_flip4Fun }
      map_app' := fun _ _ ↦ by
        rw [checkerboardLattice_form_apply, checkerboardLattice_form_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [flip4Fun]; split_ifs <;> ring }
  map_carrier := by
    rw [checkerboardLattice_carrier]
    exact le_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact flip4Fun_mem_checkerboardCarrier hx)
      fun x hx ↦ ⟨flip4Fun x, flip4Fun_mem_checkerboardCarrier hx, flip4Fun_flip4Fun x⟩

private noncomputable def typeD4Flip :
    Isometry ((D 4).rootLattice (isSimplyLaced_D 4)) ((D 4).rootLattice (isSimplyLaced_D 4)) :=
  (rootLatticeIsometryCheckerboard 4 le_rfl (isSimplyLaced_D 4)).symm.conjMulEquiv checkerboardFlip4

private theorem discriminantGroupEquiv_typeD4Flip_glueLabelEquiv (i : Fin 4) :
    typeD4Flip.discriminantGroupEquiv
        ((D 4).glueAlphabetIsometry (valid_D.mpr le_rfl) (isSimplyLaced_D 4)
          ((D 4).glueLabelEquiv (isSimplyLaced_D 4) i)) =
      (D 4).glueAlphabetIsometry (valid_D.mpr le_rfl) (isSimplyLaced_D 4)
        ((D 4).glueLabelEquiv (isSimplyLaced_D 4) (![0, 3, 2, 1] i)) := by
  have hev : Even (4 : ℕ) := by decide
  have hlabel : ∀ j : Fin 4,
      (D 4).glueAlphabetIsometry (valid_D.mpr le_rfl) (isSimplyLaced_D 4)
        ((D 4).glueLabelEquiv (isSimplyLaced_D 4) j) =
      (rootLatticeIsometryCheckerboard 4 le_rfl (isSimplyLaced_D 4)).symm.discriminantGroupEquiv
        (![0, checkerboardSpinorClass 4, checkerboardVectorClass 4,
          checkerboardCospinorClass 4] j) := fun j ↦ by
    rw [glueAlphabetIsometry_D_apply_of_even 4 (valid_D.mpr le_rfl) (isSimplyLaced_D 4) hev]
    congr 1; rw [glueLabelEquiv_D_of_even 4 (isSimplyLaced_D 4) hev j]
    fin_cases j
    · exact map_zero _
    · exact zmodTwoProdAddEquivCheckerboardDiscriminantGroup_apply_zero_one 4 hev
    · exact zmodTwoProdAddEquivCheckerboardDiscriminantGroup_apply_one_zero 4 hev
    · exact zmodTwoProdAddEquivCheckerboardDiscriminantGroup_apply_one_one 4 hev
  rw [hlabel i, hlabel (![0, 3, 2, 1] i), typeD4Flip,
    Isometry.discriminantGroupEquiv_conjMulEquiv_apply]; congr 1
  have hfl : ∀ x j, checkerboardFlip4 x j = if j = ⊤ then -x j else x j := fun _ _ ↦ rfl
  fin_cases i
  · exact map_zero _
  · change checkerboardFlip4.discriminantGroupEquiv (checkerboardSpinorClass 4) =
      checkerboardCospinorClass 4
    conv_lhs => rw [checkerboardSpinorClass_def]
    rw [Isometry.discriminantGroupEquiv_mk, mk_eq_checkerboardCospinorClass_iff]
    exact mem_checkerboardCarrier_of_even_sum (fun _ ↦ 0) (fun j ↦ by
      simp only [Pi.sub_apply, Isometry.coe_dualCarrierEquiv_apply, hfl,
        checkerboardSpinor_apply, checkerboardCospinor_apply]; split_ifs <;> norm_num) (by decide)
  · change checkerboardFlip4.discriminantGroupEquiv (checkerboardVectorClass 4) =
      checkerboardVectorClass 4
    conv_lhs => rw [checkerboardVectorClass_def]
    rw [Isometry.discriminantGroupEquiv_mk, mk_eq_checkerboardVectorClass_iff]
    exact mem_checkerboardCarrier_of_even_sum (fun j ↦ if j = ⊤ then -2 else 0) (fun j ↦ by
      simp only [Pi.sub_apply, Isometry.coe_dualCarrierEquiv_apply, hfl,
        checkerboardVector_apply]; split_ifs <;> norm_num) (by decide)
  · change checkerboardFlip4.discriminantGroupEquiv (checkerboardCospinorClass 4) =
      checkerboardSpinorClass 4
    conv_lhs => rw [checkerboardCospinorClass_def]
    rw [Isometry.discriminantGroupEquiv_mk, mk_eq_checkerboardSpinorClass_iff]
    exact mem_checkerboardCarrier_of_even_sum (fun _ ↦ 0) (fun j ↦ by
      simp only [Pi.sub_apply, Isometry.coe_dualCarrierEquiv_apply, hfl,
        checkerboardSpinor_apply, checkerboardCospinor_apply]; split_ifs <;> norm_num) (by decide)

/-- Every permutation of the three nonzero labels of `(D 4).glueAlphabet` is realized by an
isometry of the `D₄` root lattice. -/
theorem exists_typeD4_isometry_of_distinct
    {d₁ d₂ d₃ : (D 4).glueAlphabet (isSimplyLaced_D 4)}
    (h1 : d₁ ≠ 0) (h2 : d₂ ≠ 0) (h3 : d₃ ≠ 0)
    (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃) (h23 : d₂ ≠ d₃) :
    ∃ (f : Isometry ((D 4).rootLattice (isSimplyLaced_D 4))
        ((D 4).rootLattice (isSimplyLaced_D 4)))
      (g : (D 4).glueAlphabet (isSimplyLaced_D 4) ≃+ (D 4).glueAlphabet (isSimplyLaced_D 4)),
      (∀ x, (D 4).glueAlphabetIsometry (valid_D.mpr le_rfl) (isSimplyLaced_D 4) (g x) =
        f.discriminantQuadraticIsometry ((D 4).isEven_rootLattice (isSimplyLaced_D 4))
          ((D 4).glueAlphabetIsometry (valid_D.mpr le_rfl) (isSimplyLaced_D 4) x)) ∧
      g d₁ = (D 4).glueLabelEquiv (isSimplyLaced_D 4) 1 ∧
      g d₂ = (D 4).glueLabelEquiv (isSimplyLaced_D 4) 2 ∧
      g d₃ = (D 4).glueLabelEquiv (isSimplyLaced_D 4) 3 := by
  let L := (D 4).glueLabelEquiv (isSimplyLaced_D 4)
  let I := (D 4).glueAlphabetIsometry (valid_D.mpr le_rfl) (isSimplyLaced_D 4)
  let T := typeD4Triality (isSimplyLaced_D 4); let F := typeD4Flip
  obtain ⟨a₁, ha₁⟩ := L.surjective d₁; obtain ⟨a₂, ha₂⟩ := L.surjective d₂
  obtain ⟨a₃, ha₃⟩ := L.surjective d₃
  have hL0 : L 0 = 0 := (D 4).glueLabelEquiv_zero (isSimplyLaced_D 4)
  have ha1 : a₁ ≠ 0 := fun h ↦ h1 (by rw [← ha₁, h, hL0])
  have ha2 : a₂ ≠ 0 := fun h ↦ h2 (by rw [← ha₂, h, hL0])
  have ha3 : a₃ ≠ 0 := fun h ↦ h3 (by rw [← ha₃, h, hL0])
  have ha12 : a₁ ≠ a₂ := fun h ↦ h12 (by rw [← ha₁, ← ha₂, h])
  have ha13 : a₁ ≠ a₃ := fun h ↦ h13 (by rw [← ha₁, ← ha₃, h])
  have ha23 : a₂ ≠ a₃ := fun h ↦ h23 (by rw [← ha₂, ← ha₃, h])
  have hT := discriminantGroupEquiv_typeD4Triality_glueLabelEquiv (isSimplyLaced_D 4)
    (valid_D.mpr le_rfl)
  have hF := discriminantGroupEquiv_typeD4Flip_glueLabelEquiv
  have pack : ∀ (f : Isometry ((D 4).rootLattice (isSimplyLaced_D 4))
      ((D 4).rootLattice (isSimplyLaced_D 4))) (p : Fin 4 → Fin 4),
      (∀ i : Fin 4, f.discriminantGroupEquiv (I (L i)) = I (L (p i))) →
      p a₁ = 1 → p a₂ = 2 → p a₃ = 3 →
      ∃ (f' : Isometry ((D 4).rootLattice (isSimplyLaced_D 4))
          ((D 4).rootLattice (isSimplyLaced_D 4)))
        (g : (D 4).glueAlphabet (isSimplyLaced_D 4) ≃+ (D 4).glueAlphabet (isSimplyLaced_D 4)),
        (∀ x, I (g x) = f'.discriminantQuadraticIsometry
          ((D 4).isEven_rootLattice (isSimplyLaced_D 4)) (I x)) ∧
        g d₁ = L 1 ∧ g d₂ = L 2 ∧ g d₃ = L 3 := fun f p hp h1p h2p h3p ↦ by
    let g := (I.toAddEquiv.trans (f.discriminantQuadraticIsometry
      ((D 4).isEven_rootLattice (isSimplyLaced_D 4))).toAddEquiv).trans I.toAddEquiv.symm
    have hg : ∀ i : Fin 4, g (L i) = L (p i) := fun i ↦ I.injective <|
      (I.toAddEquiv.apply_symm_apply _).trans <|
        (Isometry.discriminantQuadraticIsometry_apply f _ (I (L i))).trans (hp i)
    exact ⟨f, g, fun _ ↦ I.toAddEquiv.apply_symm_apply _,
      by rw [← ha₁, hg, h1p], by rw [← ha₂, hg, h2p], by rw [← ha₃, hg, h3p]⟩
  have h1_act : ∀ i : Fin 4, (1 : Isometry ((D 4).rootLattice (isSimplyLaced_D 4))
      ((D 4).rootLattice (isSimplyLaced_D 4))).discriminantGroupEquiv (I (L i)) = I (L i) :=
    fun _ ↦ by rw [Isometry.one_def, Isometry.discriminantGroupEquiv_refl]; rfl
  have hmul : ∀ (f₁ f₂ : Isometry ((D 4).rootLattice (isSimplyLaced_D 4))
      ((D 4).rootLattice (isSimplyLaced_D 4))) (p₁ p₂ : Fin 4 → Fin 4),
      (∀ i, f₁.discriminantGroupEquiv (I (L i)) = I (L (p₁ i))) →
      (∀ i, f₂.discriminantGroupEquiv (I (L i)) = I (L (p₂ i))) →
      ∀ i, (f₁ * f₂).discriminantGroupEquiv (I (L i)) = I (L (p₁ (p₂ i))) :=
        fun _ _ _ _ h₁ h₂ i ↦ by
    rw [Isometry.mul_def, Isometry.discriminantGroupEquiv_trans]
    exact (LinearEquiv.trans_apply _).trans (by rw [h₂ i, h₁ _])
  let pT : Fin 4 → Fin 4 := ![0, 2, 3, 1]; let pF : Fin 4 → Fin 4 := ![0, 3, 2, 1]
  have hT2 := hmul T T pT pT hT hT
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases a₃ <;> try contradiction
  · exact pack 1 id h1_act rfl rfl rfl
  · exact pack (T * F) (fun i ↦ pT (pF i)) (hmul T F pT pF hT hF) rfl rfl rfl
  · exact pack (T * T * F) (fun i ↦ pT (pT (pF i))) (hmul _ F _ pF hT2 hF) rfl rfl rfl
  · exact pack (T * T) (fun i ↦ pT (pT i)) hT2 rfl rfl rfl
  · exact pack T pT hT rfl rfl rfl
  · exact pack F pF hF rfl rfl rfl

/-! ### Case 2: `A₆⁴` (`a6Fourth`) -/

private theorem a6Fourth_unique_explicit (H : AddSubgroup (Fin 4 → ZMod 7))
    (hcard : Nat.card H = 49) (hpair : ∀ x ∈ H, ∀ y ∈ H, ∑ i : Fin 4, x i * y i = 0) :
    ∃ (u : Fin 4 → ℤˣ) (σ : Equiv.Perm (Fin 4)),
      ![(1 : ZMod 7), 0, 4, 5] ∈ H.map (signedPermAddEquiv (n := 6) u σ).toAddMonoidHom ∧
      ![(0 : ZMod 7), 1, 2, 4] ∈ H.map (signedPermAddEquiv (n := 6) u σ).toAddMonoidHom := by
  obtain ⟨σ₀, v, hvH, hv_sys⟩ :=
    systematic_basis_zmod (by decide : Nat.Prime 7) (by decide : 2 ≤ 4) H (by norm_num [hcard])
  let H₁ := H.map (signedPermAddEquiv (n := 6) (fun _ ↦ 1) σ₀.symm).toAddMonoidHom
  let r₀ : Fin 4 → ZMod 7 := fun j ↦ v 0 (σ₀ j); let r₁ : Fin 4 → ZMod 7 := fun j ↦ v 1 (σ₀ j)
  have hr₀ : r₀ ∈ H₁ := ⟨v 0, hvH 0, by ext j; simp [signedPermAddEquiv, r₀]⟩
  have hr₁ : r₁ ∈ H₁ := ⟨v 1, hvH 1, by ext j; simp [signedPermAddEquiv, r₁]⟩
  have hpair₁ : ∀ x ∈ H₁, ∀ y ∈ H₁, ∑ i : Fin 4, x i * y i = 0 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact pair_signedPerm_eq _ _ (hpair x hx y hy)
  have hr00 : r₀ 0 = 1 := hv_sys 0 0; have hr01 : r₀ 1 = 0 := hv_sys 0 1
  have hr10 : r₁ 0 = 0 := hv_sys 1 0; have hr11 : r₁ 1 = 1 := hv_sys 1 1
  have h00 : 1 + r₀ 2 * r₀ 2 + r₀ 3 * r₀ 3 = 0 := by
    simpa [Fin.sum_univ_four, hr00, hr01] using hpair₁ r₀ hr₀ r₀ hr₀
  have h11 : 1 + r₁ 2 * r₁ 2 + r₁ 3 * r₁ 3 = 0 := by
    simpa [Fin.sum_univ_four, hr10, hr11] using hpair₁ r₁ hr₁ r₁ hr₁
  have h01 : r₀ 2 * r₁ 2 + r₀ 3 * r₁ 3 = 0 := by
    simpa [Fin.sum_univ_four, hr00, hr01, hr10, hr11] using hpair₁ r₀ hr₀ r₁ hr₁
  let τ : Equiv.Perm (Fin 4) := if r₀ 2 = 3 ∨ r₀ 2 = 4 then Equiv.refl _ else Equiv.swap 2 3
  let H₂ := H₁.map (signedPermAddEquiv (n := 6) (fun _ ↦ 1) τ).toAddMonoidHom
  let s₀ := signedPermAddEquiv (n := 6) (fun _ ↦ 1) τ r₀
  let s₁ := signedPermAddEquiv (n := 6) (fun _ ↦ 1) τ r₁
  have hs₀ : s₀ ∈ H₂ := ⟨r₀, hr₀, rfl⟩; have hs₁ : s₁ ∈ H₂ := ⟨r₁, hr₁, rfl⟩
  have hτ0 : τ.symm 0 = 0 := by dsimp only [τ]; split_ifs <;> decide
  have hτ1 : τ.symm 1 = 1 := by dsimp only [τ]; split_ifs <;> decide
  have hs00 : s₀ 0 = 1 := by simp [s₀, signedPermAddEquiv, hτ0, hr00]
  have hs01' : s₀ 1 = 0 := by simp [s₀, signedPermAddEquiv, hτ1, hr01]
  have hs10 : s₁ 0 = 0 := by simp [s₁, signedPermAddEquiv, hτ0, hr10]
  have hs11' : s₁ 1 = 1 := by simp [s₁, signedPermAddEquiv, hτ1, hr11]
  have hs_pair : ((s₀ 2 = 3 ∨ s₀ 2 = 4) ∧ (s₀ 3 = 2 ∨ s₀ 3 = 5)) ∧
      (1 + s₁ 2 * s₁ 2 + s₁ 3 * s₁ 3 = 0) ∧ (s₀ 2 * s₁ 2 + s₀ 3 * s₁ 3 = 0) := by
    have hval : (r₀ 2 = 3 ∨ r₀ 2 = 4) ∧ (r₀ 3 = 2 ∨ r₀ 3 = 5) ∨
        (r₀ 3 = 3 ∨ r₀ 3 = 4) ∧ (r₀ 2 = 2 ∨ r₀ 2 = 5) :=
      (by decide : ∀ a b : ZMod 7, 1 + a * a + b * b = 0 →
        (a = 3 ∨ a = 4) ∧ (b = 2 ∨ b = 5) ∨ (b = 3 ∨ b = 4) ∧ (a = 2 ∨ a = 5)) _ _ h00
    dsimp only [s₀, s₁, signedPermAddEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, τ]; split_ifs with h
    · simp only [one_smul, Equiv.refl_symm, Equiv.refl_apply]
      refine ⟨hval.resolve_right fun ⟨_, h2⟩ ↦ ?_, h11, h01⟩
      rcases h with h | h <;> rcases h2 with h2 | h2 <;> exact absurd (h.symm.trans h2) (by decide)
    · have hsw2 : (Equiv.swap (2 : Fin 4) 3).symm 2 = 3 := by decide
      have hsw3 : (Equiv.swap (2 : Fin 4) 3).symm 3 = 2 := by decide
      simp only [one_smul, hsw2, hsw3]
      exact ⟨hval.resolve_left fun h' ↦ h h'.1, by linear_combination h11,
        by linear_combination h01⟩
  rcases hs_pair with ⟨⟨hs02, hs03⟩, hs11, hs01⟩
  let u2 : ℤˣ := if s₀ 2 = 4 then 1 else -1; let u3 : ℤˣ := if s₀ 3 = 5 then 1 else -1
  have hu_s0 : u2 • s₀ 2 = 4 ∧ u3 • s₀ 3 = 5 := ⟨by dsimp only [u2]; rcases hs02 with h | h <;>
    (rw [h]; decide), by dsimp only [u3]; rcases hs03 with h | h <;> (rw [h]; decide)⟩
  have hu_s1 : (u2 • s₁ 2 = 2 ∧ u3 • s₁ 3 = 4) ∨ (u2 • s₁ 2 = 5 ∧ u3 • s₁ 3 = 3) := by
    refine (by decide : ∀ c d : ZMod 7, 1 + c * c + d * d = 0 → 4 * c + 5 * d = 0 →
      (c = 2 ∧ d = 4) ∨ (c = 5 ∧ d = 3)) _ _ ?_ ?_
    · simp only [Units.smul_def, zsmul_eq_mul]
      linear_combination hs11 + (s₁ 2 * s₁ 2) * units_zmod_sq u2 + (s₁ 3 * s₁ 3) * units_zmod_sq u3
    · rw [show (4 : ZMod 7) * (u2 • s₁ 2) + 5 * (u3 • s₁ 3) =
        (u2 • s₀ 2) * (u2 • s₁ 2) + (u3 • s₀ 3) * (u3 • s₁ 3) by rw [hu_s0.1, hu_s0.2]]
      simp only [Units.smul_def, zsmul_eq_mul]
      linear_combination hs01 + (s₀ 2 * s₁ 2) * units_zmod_sq u2 + (s₀ 3 * s₁ 3) * units_zmod_sq u3
  let u1 : ℤˣ := if u2 • s₁ 2 = 2 then 1 else -1; let uFin : Fin 4 → ℤˣ := ![1, u1, u2, u3]
  obtain ⟨u, σ, hEq⟩ := exists_signedPerm_trans
    (exists_signedPerm_trans ⟨fun _ ↦ 1, σ₀.symm, rfl⟩ ⟨fun _ ↦ 1, τ, rfl⟩)
    ⟨uFin, Equiv.refl _, rfl⟩
  refine ⟨u, σ, ?_, ?_⟩
  · rw [hEq]; refine ⟨s₀, hs₀, ?_⟩
    ext i; fin_cases i <;> simp [signedPermAddEquiv, uFin, hs00, hs01', hu_s0.1, hu_s0.2]
  · rw [hEq]; refine ⟨u1 • s₁, (Units.smul_def u1 s₁).symm ▸ H₂.zsmul_mem hs₁ (u1 : ℤ), ?_⟩
    have h12 : u1 • u2 • s₁ 2 = 2 ∧ u1 • u3 • s₁ 3 = 4 := by
      dsimp only [u1]; rcases hu_s1 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> (rw [hc, hd]; decide)
    ext i; fin_cases i <;>
      simp [signedPermAddEquiv, uFin, hs10, hs11', units_smul_units_smul, h12.1, h12.2]

/-- Every Lagrangian root-free glue subgroup for `A₆⁴` produces a lattice isometric to
`a6Fourth.lattice`. -/
theorem nonempty_isometry_gluedLattice_a6Fourth
    (H : AddSubgroup RootfulNiemeierType.a6Fourth.glueModule)
    (hH : RootfulNiemeierType.a6Fourth.glueModule.IsLagrangian H)
    (hmin : ∀ w ∈ H, w ≠ 0 →
      4 ≤ ∑ i, (RootfulNiemeierType.a6Fourth.componentType i).glueMinimum
        (RootfulNiemeierType.a6Fourth.isSimplyLaced_componentType i) (w i)) :
    Nonempty (Isometry
      (gluedLattice RootfulNiemeierType.a6Fourth.componentType
        RootfulNiemeierType.a6Fourth.isSimplyLaced_componentType
        RootfulNiemeierType.a6Fourth.valid_componentType H hH.isIsotropic)
      RootfulNiemeierType.a6Fourth.lattice) :=
  nonempty_isometry_of_typeA_explicit .a6Fourth (valid_A.mpr (by decide : 1 ≤ 6)) rfl
    (fun i ↦ by fin_cases i <;> rfl) (by decide) H hH hmin fun H₁ hcard hpair _ _ ↦ by
      obtain ⟨u, σ, hg0, hg1⟩ := a6Fourth_unique_explicit H₁ hcard hpair
      refine ⟨u, σ, fun l hl ↦ ?_⟩
      have hl' : l = [1, 2, 1, 6] ∨ l = [1, 6, 2, 1] ∨ l = [1, 1, 6, 2] := by revert l hl; decide
      have hlin : (typeAGlueWordOfDigits 6 4 l : Fin 4 → ZMod 7) =
          l.getD 0 0 • ![(1 : ZMod 7), 0, 4, 5] + l.getD 1 0 • ![(0 : ZMod 7), 1, 2, 4] := by
        rcases hl' with rfl | rfl | rfl <;> (ext i; fin_cases i <;> (
          rw [typeAGlueWordOfDigits_apply]; change (_ : ZMod 7) = _; decide))
      exact hlin ▸ AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ hg0 _)
        (AddSubgroup.nsmul_mem _ hg1 _)

/-! ### Case 4: `A₄⁶` (`a4Sixth`) -/

private theorem glueMinimum_A4_le (a : ZMod 5) :
    (A 4).glueMinimum (isSimplyLaced_A 4) a ≤ 6 / 5 := by
  rw [glueMinimum_A]
  have hv : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 := by have := a.val_lt; omega
  rcases hv with h | h | h | h | h <;> rw [h] <;> norm_num

private theorem a4Sixth_row_has_unique_pm_one (a b c : ZMod 5)
    (hsq : 1 + a * a + b * b + c * c = 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a = 1 ∨ a = 4) ∧ (b = 2 ∨ b = 3) ∧ (c = 2 ∨ c = 3) ∨
    (b = 1 ∨ b = 4) ∧ (a = 2 ∨ a = 3) ∧ (c = 2 ∨ c = 3) ∨
    (c = 1 ∨ c = 4) ∧ (a = 2 ∨ a = 3) ∧ (b = 2 ∨ b = 3) := by
  have h5 : ∀ x : ZMod 5, x ≠ 0 → (x = 1 ∨ x = 4) ∨ (x = 2 ∨ x = 3) := by decide
  have h1 : ∀ x : ZMod 5, x = 1 ∨ x = 4 → x * x = 1 := by decide
  have h2 : ∀ x : ZMod 5, x = 2 ∨ x = 3 → x * x = 4 := by decide
  rcases h5 a ha with ha | ha <;> rcases h5 b hb with hb | hb <;> rcases h5 c hc with hc | hc <;>
    first | exact Or.inl ⟨ha, hb, hc⟩ | exact Or.inr (Or.inl ⟨hb, ha, hc⟩)
          | exact Or.inr (Or.inr ⟨hc, ha, hb⟩)
          | (first | rw [h1 _ ha] at hsq | rw [h2 _ ha] at hsq
             first | rw [h1 _ hb] at hsq | rw [h2 _ hb] at hsq
             first | rw [h1 _ hc] at hsq | rw [h2 _ hc] at hsq
             exact absurd hsq (by decide))

private theorem a4Sixth_orth_not_same_pm1 (a b x y u v : ZMod 5)
    (horth : a * b + x * y + u * v = 0) (ha : a = 1 ∨ a = 4) (hb : b = 1 ∨ b = 4)
    (hx : x = 2 ∨ x = 3) (hy : y = 2 ∨ y = 3) (hu : u = 2 ∨ u = 3) (hv : v = 2 ∨
      v = 3) : False := by
  have hm1 : ∀ p q : ZMod 5, (p = 1 ∨ p = 4) → (q = 1 ∨ q = 4) → p * q = 1 ∨ p * q = 4 := by decide
  have hm2 : ∀ p q : ZMod 5, (p = 2 ∨ p = 3) → (q = 2 ∨ q = 3) → p * q = 1 ∨ p * q = 4 := by decide
  rcases hm1 a b ha hb with h1 | h1 <;> rcases hm2 x y hx hy with h2 | h2 <;>
    rcases hm2 u v hu hv with h3 | h3 <;> (rw [h1, h2, h3] at horth; exact absurd horth (by decide))

private def permTail {k : ℕ} (p : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + k)) where
  toFun i := if h : i.1 < k then i else Fin.natAdd k (p ⟨i.1 - k, by omega⟩)
  invFun i := if h : i.1 < k then i else Fin.natAdd k (p.symm ⟨i.1 - k, by omega⟩)
  left_inv i := by
    dsimp only; split_ifs with h1 h2; · rfl
    · simp [Fin.natAdd] at h2
    · ext; simp [Fin.natAdd]; omega
  right_inv i := by
    dsimp only; split_ifs with h1 h2; · rfl
    · simp [Fin.natAdd] at h2
    · ext; simp [Fin.natAdd]; omega

private theorem permTail_symm_castLE {k : ℕ} (p : Equiv.Perm (Fin k)) (j : Fin k) :
    (permTail p).symm (Fin.castLE (by omega) j) = Fin.castLE (by omega) j := by
  change (if h : j.1 < k then Fin.castLE _ j else _) = _; simp [j.2]

private theorem permTail_symm_natAdd {k : ℕ} (p : Equiv.Perm (Fin k)) (j : Fin k) :
    (permTail p).symm (Fin.natAdd k j) = Fin.natAdd k (p.symm j) := by
  change (if h : (Fin.natAdd k j).1 < k then _ else _) = _
  simp only [Fin.val_natAdd, dite_eq_right (show ¬(k + j.1 < k) by omega),
    Nat.add_sub_cancel_left, Fin.eta]

private theorem a4Sixth_unique_explicit (H : AddSubgroup (Fin 6 → ZMod 5))
    (hcard : Nat.card H = 125) (hpair : ∀ x ∈ H, ∀ y ∈ H, ∑ i : Fin 6, x i * y i = 0)
    (hmin : ∀ w ∈ H, w ≠ 0 → 4 ≤ ∑ i : Fin 6, (A 4).glueMinimum (isSimplyLaced_A 4) (w i)) :
    ∃ (u : Fin 6 → ℤˣ) (σ : Equiv.Perm (Fin 6)),
      ![(1 : ZMod 5), 0, 0, 2, 1, 2] ∈ H.map (signedPermAddEquiv (n := 4) u σ).toAddMonoidHom ∧
      ![(0 : ZMod 5), 1, 0, 4, 3, 2] ∈ H.map (signedPermAddEquiv (n := 4) u σ).toAddMonoidHom ∧
      ![(0 : ZMod 5), 0, 1, 2, 3, 4] ∈ H.map (signedPermAddEquiv (n := 4) u σ).toAddMonoidHom := by
  obtain ⟨σ₀, v, hvH, hv_sys⟩ :=
    systematic_basis_zmod (by decide : Nat.Prime 5) (by decide : 3 ≤ 6) H (by norm_num [hcard])
  let H₁ := H.map (signedPermAddEquiv (n := 4) (fun _ ↦ 1) σ₀.symm).toAddMonoidHom
  let r : Fin 3 → Fin 6 → ZMod 5 := fun k j ↦ v k (σ₀ j)
  have hr : ∀ k, r k ∈ H₁ := fun k ↦ ⟨v k, hvH k, by ext j; simp [signedPermAddEquiv, r]⟩
  have hpair₁ : ∀ x ∈ H₁, ∀ y ∈ H₁, ∑ i : Fin 6, x i * y i = 0 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact pair_signedPerm_eq _ _ (hpair x hx y hy)
  have hmin₁ : ∀ w ∈ H₁, w ≠ 0 →
      4 ≤ ∑ i : Fin 6, (A 4).glueMinimum (isSimplyLaced_A 4) (w i) := by
    rintro _ ⟨w, hw, rfl⟩ hw0
    have hEq : (∑ i : Fin 6, (A 4).glueMinimum (isSimplyLaced_A 4) (w (σ₀ i))) =
        ∑ i : Fin 6, (A 4).glueMinimum (isSimplyLaced_A 4) (w i) :=
      Equiv.sum_comp σ₀ (fun i ↦ (A 4).glueMinimum (isSimplyLaced_A 4) (w i))
    simp only [AddEquiv.coe_toAddMonoidHom, signedPermAddEquiv_apply, one_smul, Equiv.symm_symm]
    rw [hEq]
    exact hmin w hw fun h ↦ hw0 (by rw [h, map_zero])
  have hrow : ∀ k : Fin 3, ∃ c : Fin 3,
      (r k (Fin.natAdd 3 c) = 1 ∨ r k (Fin.natAdd 3 c) = 4) ∧
      ∀ j : Fin 3, j ≠ c → (r k (Fin.natAdd 3 j) = 2 ∨ r k (Fin.natAdd 3 j) = 3) := fun k ↦ by
    have hgz : (A 4).glueMinimum (isSimplyLaced_A 4) (0 : ZMod 5) = 0 := by
      rw [glueMinimum_A]; norm_num
    have hg1 : (A 4).glueMinimum (isSimplyLaced_A 4) (1 : ZMod 5) = 4 / 5 := by
      rw [glueMinimum_A, show (1 : ZMod 5).val = 1 from rfl]; norm_num
    have h0 : r k 0 = if (0 : Fin 3) = k then 1 else 0 := hv_sys k 0
    have h1 : r k 1 = if (1 : Fin 3) = k then 1 else 0 := hv_sys k 1
    have h2 : r k 2 = if (2 : Fin 3) = k then 1 else 0 := hv_sys k 2
    have hsq : 1 + r k 3 * r k 3 + r k 4 * r k 4 + r k 5 * r k 5 = 0 := by
      have h := hpair₁ (r k) (hr k) (r k) (hr k); rw [Fin.sum_univ_six] at h
      have h3 : r k 0 * r k 0 + r k 1 * r k 1 + r k 2 * r k 2 = 1 := by
        rw [h0, h1, h2]; fin_cases k <;> decide
      linear_combination h - h3
    have hmk : 4 ≤ (4 / 5 : ℚ) + (A 4).glueMinimum (isSimplyLaced_A 4) (r k 3) +
        (A 4).glueMinimum (isSimplyLaced_A 4) (r k 4) +
        (A 4).glueMinimum (isSimplyLaced_A 4) (r k 5) := by
      have hne : r k ≠ 0 := fun h0' ↦ by
        have hkk := congrFun h0' (Fin.castLE (by decide : 3 ≤ 6) k)
        change v k (σ₀ (Fin.castLE (by decide : 3 ≤ 6) k)) = 0 at hkk
        rw [hv_sys k k] at hkk; exact (by decide : (1 : ZMod 5) ≠ 0) (by simpa using hkk)
      have hm := hmin₁ (r k) (hr k) hne; rw [Fin.sum_univ_six] at hm
      have h3m : (A 4).glueMinimum (isSimplyLaced_A 4) (r k 0) +
          (A 4).glueMinimum (isSimplyLaced_A 4) (r k 1) +
          (A 4).glueMinimum (isSimplyLaced_A 4) (r k 2) = 4 / 5 := by
        fin_cases k <;> (dsimp only; rw [h0, h1, h2]; norm_num [hg1, hgz])
      linarith
    have hnz : r k 3 ≠ 0 ∧ r k 4 ≠ 0 ∧ r k 5 ≠ 0 :=
      ⟨fun h ↦ by have := glueMinimum_A4_le (r k 4); have := glueMinimum_A4_le (r k 5)
                  rw [h, hgz] at hmk; linarith,
       fun h ↦ by have := glueMinimum_A4_le (r k 3); have := glueMinimum_A4_le (r k 5)
                  rw [h, hgz] at hmk; linarith,
       fun h ↦ by have := glueMinimum_A4_le (r k 3); have := glueMinimum_A4_le (r k 4)
                  rw [h, hgz] at hmk; linarith⟩
    rcases a4Sixth_row_has_unique_pm_one _ _ _ hsq hnz.1 hnz.2.1 hnz.2.2 with
        ⟨h3, h4, h5⟩ | ⟨h4, h3, h5⟩ | ⟨h5, h3, h4⟩
    · exact ⟨0, h3, fun j hj ↦ by fin_cases j <;> simp_all⟩
    · exact ⟨1, h4, fun j hj ↦ by fin_cases j <;> simp_all⟩
    · exact ⟨2, h5, fun j hj ↦ by fin_cases j <;> simp_all⟩
  choose col hcol_pm1 hcol_pm2 using hrow
  have hcol_inj : Function.Injective col := fun i j hij ↦ by
    by_contra hne
    have horth : r i 3 * r j 3 + r i 4 * r j 4 + r i 5 * r j 5 = 0 := by
      have h := hpair₁ (r i) (hr i) (r j) (hr j); rw [Fin.sum_univ_six] at h
      have hp : ∀ m : Fin 3, r i (Fin.castLE (by decide : 3 ≤ 6) m) *
          r j (Fin.castLE (by decide : 3 ≤ 6) m) = 0 := fun m ↦ by
        change v i (σ₀ _) * v j (σ₀ _) = 0; rw [hv_sys i m, hv_sys j m]
        split_ifs with h1 h2; · exact absurd (h1.symm.trans h2) hne
        all_goals simp
      have hp0 : r i 0 * r j 0 = 0 := hp 0
      have hp1 : r i 1 * r j 1 = 0 := hp 1
      have hp2 : r i 2 * r j 2 = 0 := hp 2
      linear_combination h - hp0 - hp1 - hp2
    have hci := hcol_pm1 i; have hcj := hij ▸ hcol_pm1 j
    have hci' := hcol_pm2 i
    have hcj' : ∀ t : Fin 3, t ≠ col i → r j (Fin.natAdd 3 t) = 2 ∨ r j (Fin.natAdd 3 t) = 3 :=
      fun t ht ↦ hcol_pm2 j t (hij ▸ ht)
    generalize col i = c at hci hcj hci' hcj'; fin_cases c
    · exact a4Sixth_orth_not_same_pm1 (r i 3) (r j 3) (r i 4) (r j 4) (r i 5) (r j 5) horth
        hci hcj (hci' 1 (by decide)) (hcj' 1 (by decide))
        (hci' 2 (by decide)) (hcj' 2 (by decide))
    · exact a4Sixth_orth_not_same_pm1 (r i 4) (r j 4) (r i 3) (r j 3) (r i 5) (r j 5)
        (by linear_combination horth) hci hcj (hci' 0 (by decide)) (hcj' 0 (by decide))
        (hci' 2 (by decide)) (hcj' 2 (by decide))
    · exact a4Sixth_orth_not_same_pm1 (r i 5) (r j 5) (r i 3) (r j 3) (r i 4) (r j 4)
        (by linear_combination horth) hci hcj (hci' 0 (by decide)) (hcj' 0 (by decide))
        (hci' 1 (by decide)) (hcj' 1 (by decide))
  let target : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let p3 : Equiv.Perm (Fin 3) :=
    (Equiv.ofBijective col (Finite.injective_iff_bijective.mp hcol_inj)).symm.trans target
  let τ : Equiv.Perm (Fin 6) := permTail p3
  let H₂ := H₁.map (signedPermAddEquiv (n := 4) (fun _ ↦ 1) τ).toAddMonoidHom
  let s : Fin 3 → Fin 6 → ZMod 5 := fun k ↦ signedPermAddEquiv (n := 4) (fun _ ↦ 1) τ (r k)
  have hs : ∀ k, s k ∈ H₂ := fun k ↦ ⟨r k, hr k, rfl⟩
  have hssys : ∀ i j : Fin 3, s i (Fin.castLE (by decide : 3 ≤ 6) j) = if j = i then 1 else 0 :=
    fun i j ↦ by
      change (1 : ℤˣ) • r i ((permTail p3).symm (Fin.castLE (by decide : 3 ≤ 6) j)) = _
      rw [one_smul, permTail_symm_castLE]; exact hv_sys i j
  have hst : ∀ k m : Fin 3, s k (Fin.natAdd 3 (target m)) = r k (Fin.natAdd 3 (col m)) :=
    fun k m ↦ by
      change (1 : ℤˣ) • r k ((permTail p3).symm (Fin.natAdd 3 (target m))) = _
      rw [one_smul, permTail_symm_natAdd]; simp [p3]
  have ht0 : Fin.natAdd 3 (target 0) = (4 : Fin 6) := by decide
  have ht1 : Fin.natAdd 3 (target 1) = (3 : Fin 6) := by decide
  have ht2 : Fin.natAdd 3 (target 2) = (5 : Fin 6) := by decide
  have hs_pm1 : ∀ k : Fin 3, s k (Fin.natAdd 3 (target k)) = 1 ∨
      s k (Fin.natAdd 3 (target k)) = 4 := fun k ↦ hst k k ▸ hcol_pm1 k
  have hs_pm2 : ∀ k m : Fin 3, m ≠ k →
      s k (Fin.natAdd 3 (target m)) = 2 ∨ s k (Fin.natAdd 3 (target m)) = 3 := fun k m hmk ↦
    hst k m ▸ hcol_pm2 k (col m) (fun h ↦ hmk (hcol_inj h))
  have hpair₂ : ∀ x ∈ H₂, ∀ y ∈ H₂, ∑ i : Fin 6, x i * y i = 0 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact pair_signedPerm_eq _ _ (hpair₁ x hx y hy)
  have hs0k : ∀ k : Fin 3, k ≠ 0 → s 0 3 * s k 3 + s 0 4 * s k 4 + s 0 5 * s k 5 = 0 :=
    fun k hk ↦ by
      have h := hpair₂ (s 0) (hs 0) (s k) (hs k); rw [Fin.sum_univ_six] at h
      have h00 : s 0 0 = 1 := hssys 0 0; have h01 : s 0 1 = 0 := hssys 0 1
      have h02 : s 0 2 = 0 := hssys 0 2
      have hk0 : s k 0 = 0 := by simpa [hk.symm] using hssys k 0
      simp only [h00, h01, h02, hk0] at h; linear_combination h
  let u3 : ℤˣ := if s 0 3 = 2 then 1 else -1; let u4 : ℤˣ := if s 0 4 = 1 then 1 else -1
  let u5 : ℤˣ := if s 0 5 = 2 then 1 else -1
  have hs03 : s 0 3 = 2 ∨ s 0 3 = 3 := ht1 ▸ hs_pm2 0 1 (by decide)
  have hs04 : s 0 4 = 1 ∨ s 0 4 = 4 := ht0 ▸ hs_pm1 0
  have hs05 : s 0 5 = 2 ∨ s 0 5 = 3 := ht2 ▸ hs_pm2 0 2 (by decide)
  have hu0 : u3 • s 0 3 = 2 ∧ u4 • s 0 4 = 1 ∧ u5 • s 0 5 = 2 :=
    ⟨by dsimp only [u3]; rcases hs03 with h | h <;> (rw [h]; decide),
     by dsimp only [u4]; rcases hs04 with h | h <;> (rw [h]; decide),
     by dsimp only [u5]; rcases hs05 with h | h <;> (rw [h]; decide)⟩
  have hu0k : ∀ {k : Fin 3}, k ≠ 0 →
      2 * (u3 • s k 3) + 1 * (u4 • s k 4) + 2 * (u5 • s k 5) = 0 := fun {k} hk ↦ by
    rw [show (2 : ZMod 5) * (u3 • s k 3) + 1 * (u4 • s k 4) + 2 * (u5 • s k 5) =
      (u3 • s 0 3) * (u3 • s k 3) + (u4 • s 0 4) * (u4 • s k 4) +
      (u5 • s 0 5) * (u5 • s k 5) by rw [hu0.1, hu0.2.1, hu0.2.2]]
    simp only [Units.smul_def, zsmul_eq_mul]
    linear_combination hs0k k hk + (s 0 3 * s k 3) * units_zmod_sq u3 +
      (s 0 4 * s k 4) * units_zmod_sq u4 + (s 0 5 * s k 5) * units_zmod_sq u5
  have hpm1 : ∀ (u : ℤˣ) (x : ZMod 5), (x = 1 ∨ x = 4) → (u • x = 1 ∨ u • x = 4) := fun u x hx ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases hx with rfl | rfl <;> decide
  have hpm2 : ∀ (u : ℤˣ) (x : ZMod 5), (x = 2 ∨ x = 3) → (u • x = 2 ∨ u • x = 3) := fun u x hx ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases hx with rfl | rfl <;> decide
  have hs13 : s 1 3 = 1 ∨ s 1 3 = 4 := ht1 ▸ hs_pm1 1
  have hs14 : s 1 4 = 2 ∨ s 1 4 = 3 := ht0 ▸ hs_pm2 1 0 (by decide)
  have hs15 : s 1 5 = 2 ∨ s 1 5 = 3 := ht2 ▸ hs_pm2 1 2 (by decide)
  have hu1_cases : (u3 • s 1 3 = 4 ∧ u4 • s 1 4 = 3 ∧ u5 • s 1 5 = 2) ∨
      (u3 • s 1 3 = 1 ∧ u4 • s 1 4 = 2 ∧ u5 • s 1 5 = 3) := by
    have h := hu0k (k := 1) (by decide)
    rcases hpm1 u3 _ hs13 with ha | ha <;> rcases hpm2 u4 _ hs14 with hb | hb <;>
      rcases hpm2 u5 _ hs15 with hc | hc <;> rw [ha, hb, hc] at h <;>
      first | exact absurd h (by decide) | exact Or.inl ⟨ha, hb, hc⟩ | exact Or.inr ⟨ha, hb, hc⟩
  have hs23 : s 2 3 = 2 ∨ s 2 3 = 3 := ht1 ▸ hs_pm2 2 1 (by decide)
  have hs24 : s 2 4 = 2 ∨ s 2 4 = 3 := ht0 ▸ hs_pm2 2 0 (by decide)
  have hs25 : s 2 5 = 1 ∨ s 2 5 = 4 := ht2 ▸ hs_pm1 2
  have hu2_cases : (u3 • s 2 3 = 2 ∧ u4 • s 2 4 = 3 ∧ u5 • s 2 5 = 4) ∨
      (u3 • s 2 3 = 3 ∧ u4 • s 2 4 = 2 ∧ u5 • s 2 5 = 1) := by
    have h := hu0k (k := 2) (by decide)
    rcases hpm2 u3 _ hs23 with ha | ha <;> rcases hpm2 u4 _ hs24 with hb | hb <;>
      rcases hpm1 u5 _ hs25 with hc | hc <;> rw [ha, hb, hc] at h <;>
      first | exact absurd h (by decide) | exact Or.inl ⟨ha, hb, hc⟩ | exact Or.inr ⟨ha, hb, hc⟩
  let u1 : ℤˣ := if u3 • s 1 3 = 4 then 1 else -1; let u2 : ℤˣ := if u5 • s 2 5 = 4 then 1 else -1
  let uFin : Fin 6 → ℤˣ := ![1, u1, u2, u3, u4, u5]
  obtain ⟨u, σ, hEq⟩ := exists_signedPerm_trans
    (exists_signedPerm_trans ⟨fun _ ↦ 1, σ₀.symm, rfl⟩ ⟨fun _ ↦ 1, τ, rfl⟩)
    ⟨uFin, Equiv.refl _, rfl⟩
  have h00 : s 0 0 = 1 := hssys 0 0; have h01 : s 0 1 = 0 := hssys 0 1
  have h02 : s 0 2 = 0 := hssys 0 2
  have h10 : s 1 0 = 0 := hssys 1 0; have h11 : s 1 1 = 1 := hssys 1 1
  have h12 : s 1 2 = 0 := hssys 1 2
  have h20 : s 2 0 = 0 := hssys 2 0; have h21 : s 2 1 = 0 := hssys 2 1
  have h22 : s 2 2 = 1 := hssys 2 2
  refine ⟨u, σ, ?_, ?_, ?_⟩
  · rw [hEq]; refine ⟨s 0, hs 0, ?_⟩
    ext i; fin_cases i <;>
      simp [signedPermAddEquiv_apply, uFin, h00, h01, h02, hu0.1, hu0.2.1, hu0.2.2]
  · rw [hEq]; refine ⟨u1 • s 1, (Units.smul_def u1 (s 1)).symm ▸ H₂.zsmul_mem (hs 1) (u1 : ℤ), ?_⟩
    have h1 : u1 • u3 • s 1 3 = 4 ∧ u1 • u4 • s 1 4 = 3 ∧ u1 • u5 • s 1 5 = 2 := by
      dsimp only [u1]; rcases hu1_cases with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> (rw [a, b, c]; decide)
    ext i; fin_cases i <;> simp [signedPermAddEquiv_apply, uFin, h10, h11, h12,
      units_smul_units_smul, h1.1, h1.2.1, h1.2.2]
  · rw [hEq]; refine ⟨u2 • s 2, (Units.smul_def u2 (s 2)).symm ▸ H₂.zsmul_mem (hs 2) (u2 : ℤ), ?_⟩
    have h2 : u2 • u3 • s 2 3 = 2 ∧ u2 • u4 • s 2 4 = 3 ∧ u2 • u5 • s 2 5 = 4 := by
      dsimp only [u2]; rcases hu2_cases with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> (rw [a, b, c]; decide)
    ext i; fin_cases i <;> simp [signedPermAddEquiv_apply, uFin, h20, h21, h22,
      units_smul_units_smul, h2.1, h2.2.1, h2.2.2]

/-- Every Lagrangian root-free glue subgroup for `A₄⁶` produces a lattice isometric to
`a4Sixth.lattice`. -/
theorem nonempty_isometry_gluedLattice_a4Sixth
    (H : AddSubgroup RootfulNiemeierType.a4Sixth.glueModule)
    (hH : RootfulNiemeierType.a4Sixth.glueModule.IsLagrangian H)
    (hmin : ∀ w ∈ H, w ≠ 0 →
      4 ≤ ∑ i, (RootfulNiemeierType.a4Sixth.componentType i).glueMinimum
        (RootfulNiemeierType.a4Sixth.isSimplyLaced_componentType i) (w i)) :
    Nonempty (Isometry
      (gluedLattice RootfulNiemeierType.a4Sixth.componentType
        RootfulNiemeierType.a4Sixth.isSimplyLaced_componentType
        RootfulNiemeierType.a4Sixth.valid_componentType H hH.isIsotropic)
      RootfulNiemeierType.a4Sixth.lattice) :=
  nonempty_isometry_of_typeA_explicit .a4Sixth (valid_A.mpr (by decide : 1 ≤ 4)) rfl
    (fun i ↦ by fin_cases i <;> rfl) (by decide) H hH hmin fun H₁ hcard hpair _ hmin₁ ↦ by
      obtain ⟨u, σ, hg0, hg1, hg2⟩ := a4Sixth_unique_explicit H₁ hcard hpair hmin₁
      refine ⟨u, σ, fun l hl ↦ ?_⟩
      have hl' : l = [1, 0, 1, 4, 4, 1] ∨ l = [1, 1, 0, 1, 4, 4] ∨ l = [1, 4, 1, 0, 1, 4] ∨
          l = [1, 4, 4, 1, 0, 1] ∨ l = [1, 1, 4, 4, 1, 0] := by revert l hl; decide
      have hlin : (typeAGlueWordOfDigits 4 6 l : Fin 6 → ZMod 5) =
          l.getD 0 0 • ![(1 : ZMod 5), 0, 0, 2, 1, 2] +
          l.getD 1 0 • ![(0 : ZMod 5), 1, 0, 4, 3, 2] +
          l.getD 2 0 • ![(0 : ZMod 5), 0, 1, 2, 3, 4] := by
        rcases hl' with rfl | rfl | rfl | rfl | rfl <;> (ext i; fin_cases i <;> (
          rw [typeAGlueWordOfDigits_apply]; change (_ : ZMod 5) = _; decide))
      exact hlin ▸ AddSubgroup.add_mem _ (AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ hg0 _)
        (AddSubgroup.nsmul_mem _ hg1 _)) (AddSubgroup.nsmul_mem _ hg2 _)

/-! ### Case 1: `A₇² D₅²` (`a7SquaredD5Squared`) -/

private def m75 (x : ZMod 8 × ZMod 8 × ZMod 4 × ZMod 4) : ℕ :=
  x.1.val * (8 - x.1.val) + x.2.1.val * (8 - x.2.1.val) +
    (if x.2.2.1 = 0 then 0 else if x.2.2.1 = 2 then 8 else 10) +
    (if x.2.2.2 = 0 then 0 else if x.2.2.2 = 2 then 8 else 10)

private def ok75 (x : ZMod 8 × ZMod 8 × ZMod 4 × ZMod 4) : Prop :=
  x = 0 ∨ (16 ∣ m75 x ∧ 32 ≤ m75 x)

private instance (x : ZMod 8 × ZMod 8 × ZMod 4 × ZMod 4) : Decidable (ok75 x) := by
  unfold ok75; infer_instance

private def a75SymEquiv (sA sD : Bool) (u : Fin 4 → ℤˣ) :
    (ZMod 8 × ZMod 8 × ZMod 4 × ZMod 4) ≃+ (ZMod 8 × ZMod 8 × ZMod 4 × ZMod 4) where
  toFun x := (u 0 • (if sA then x.2.1 else x.1), u 1 • (if sA then x.1 else x.2.1),
    u 2 • (if sD then x.2.2.2 else x.2.2.1), u 3 • (if sD then x.2.2.1 else x.2.2.2))
  invFun x := (if sA then u 1 • x.2.1 else u 0 • x.1, if sA then u 0 • x.1 else u 1 • x.2.1,
    if sD then u 3 • x.2.2.2 else u 2 • x.2.2.1, if sD then u 2 • x.2.2.1 else u 3 • x.2.2.2)
  left_inv := fun ⟨_, _, _, _⟩ ↦ by cases sA <;> cases sD <;> simp [units_smul_units_smul]
  right_inv := fun ⟨_, _, _, _⟩ ↦ by cases sA <;> cases sD <;> simp [units_smul_units_smul]
  map_add' := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ↦ by cases sA <;> cases sD <;> simp [smul_add]

private theorem ok75_a75SymEquiv (sA sD : Bool) (u : Fin 4 → ℤˣ)
    {x : ZMod 8 × ZMod 8 × ZMod 4 × ZMod 4} (hx : ok75 x) : ok75 (a75SymEquiv sA sD u x) := by
  have hmA : ∀ (v : ℤˣ) (a : ZMod 8), (v • a).val * (8 - (v • a).val) = a.val * (8 - a.val) :=
    fun v a ↦ by rcases Int.units_eq_one_or v with rfl | rfl <;> revert a <;> decide
  have hmD : ∀ (v : ℤˣ) (c : ZMod 4),
      (if v • c = 0 then 0 else if v • c = 2 then 8 else 10) =
      (if c = 0 then 0 else if c = 2 then 8 else 10) :=
    fun v c ↦ by rcases Int.units_eq_one_or v with rfl | rfl <;> revert c <;> decide
  have hm : m75 (a75SymEquiv sA sD u x) = m75 x := by
    cases sA <;> cases sD <;> simp [a75SymEquiv, m75, hmA, hmD] <;> ring
  simpa [ok75, hm, (a75SymEquiv sA sD u).map_eq_zero_iff] using hx

private theorem a7SquaredD5Squared_unique_explicit
    (H : AddSubgroup (ZMod 8 × ZMod 8 × ZMod 4 × ZMod 4))
    (hcard : Nat.card H = 32) (hok : ∀ x ∈ H, ok75 x) :
    ∃ (sA sD : Bool) (u : Fin 4 → ℤˣ),
      ((1 : ZMod 8), (1 : ZMod 8), (1 : ZMod 4), (2 : ZMod 4)) ∈
        H.map (a75SymEquiv sA sD u).toAddMonoidHom ∧
      ((1 : ZMod 8), (7 : ZMod 8), (2 : ZMod 4), (1 : ZMod 4)) ∈
        H.map (a75SymEquiv sA sD u).toAddMonoidHom := by
  let mul2 : H →+ H := AddMonoidHom.mk' (fun x ↦ ⟨2 • x.1, H.nsmul_mem x.2 2⟩) fun _ _ ↦ by
    ext <;> simp [smul_add]
  have hker2 : Nat.card mul2.ker ≤ 4 := by
    let f : mul2.ker → Fin 2 × Fin 2 := fun x ↦
      (if x.1.1.1 = 0 then 0 else 1, if x.1.1.2.1 = 0 then 0 else 1)
    have hf : Function.Injective f := fun x y hxy ↦ by
      have hx2 : 2 • x.1.1 = 0 := congrArg Subtype.val x.2
      have hy2 : 2 • y.1.1 = 0 := congrArg Subtype.val y.2
      have h04 : ∀ a : ZMod 8, 2 • a = 0 → a = 0 ∨ a = 4 := by decide
      have h1 : x.1.1.1 = y.1.1.1 := by
        have hfx := congrArg Prod.fst hxy; simp only [f] at hfx
        rcases h04 _ (congrArg Prod.fst hx2) with hx | hx <;>
          rcases h04 _ (congrArg Prod.fst hy2) with hy | hy <;> simp_all
      have h2 : x.1.1.2.1 = y.1.1.2.1 := by
        have hfx := congrArg Prod.snd hxy; simp only [f] at hfx
        rcases h04 _ (congrArg (fun z ↦ z.2.1) hx2) with hx | hx <;>
          rcases h04 _ (congrArg (fun z ↦ z.2.1) hy2) with hy | hy <;> simp_all
      have h2d : 2 • (x.1.1 - y.1.1) = 0 := by rw [smul_sub, hx2, hy2, sub_self]
      have hcd := (by decide : ∀ c d : ZMod 4, 2 • c = 0 → 2 • d = 0 → ok75 (0, 0, c, d) →
          c = 0 ∧ d = 0) _ _ (congrArg (fun z ↦ z.2.2.1) h2d) (congrArg (fun z ↦ z.2.2.2) h2d) (by
        have := hok _ (H.sub_mem x.1.2 y.1.2)
        rwa [show x.1.1 - y.1.1 = (0, 0, x.1.1.2.2.1 - y.1.1.2.2.1, x.1.1.2.2.2 - y.1.1.2.2.2)
          by ext <;> simp [h1, h2]] at this)
      exact Subtype.ext (Subtype.ext (Prod.ext h1 (Prod.ext h2
        (Prod.ext (sub_eq_zero.mp hcd.1) (sub_eq_zero.mp hcd.2)))))
    exact (Nat.card_le_card_of_injective f hf).trans_eq (by simp)
  obtain ⟨g₀, hg₀H, hg₀4⟩ : ∃ g ∈ H, 4 • g ≠ 0 := by
    by_contra hno; push Not at hno
    have hrange : mul2.range ≤ mul2.ker := by
      rintro _ ⟨x, rfl⟩; rw [AddMonoidHom.mem_ker]; apply Subtype.ext
      change 2 • (2 • x.1) = 0; rw [← mul_smul]; exact hno x.1 x.2
    have him := (Nat.card_le_card_of_injective _
      (AddSubgroup.inclusion_injective hrange)).trans hker2
    have h1 := AddSubgroup.card_mul_index mul2.ker
    rw [(AddSubgroup.index_eq_card mul2.ker).trans
      (Nat.card_congr (QuotientAddGroup.quotientKerEquivRange mul2).toEquiv)] at h1; nlinarith
  have hodd_or : (g₀.1 = 1 ∨ g₀.1 = 3 ∨ g₀.1 = 5 ∨ g₀.1 = 7) ∨
      (g₀.2.1 = 1 ∨ g₀.2.1 = 3 ∨ g₀.2.1 = 5 ∨ g₀.2.1 = 7) := by
    by_contra hno; push Not at hno
    have hev : ∀ a : ZMod 8, a ≠ 1 → a ≠ 3 → a ≠ 5 → a ≠ 7 → 4 • a = 0 := by decide
    have h4 : ∀ c : ZMod 4, 4 • c = 0 := by decide
    exact hg₀4 (Prod.ext (hev _ hno.1.1 hno.1.2.1 hno.1.2.2.1 hno.1.2.2.2)
      (Prod.ext (hev _ hno.2.1 hno.2.2.1 hno.2.2.2.1 hno.2.2.2.2) (Prod.ext (h4 _) (h4 _))))
  let sA : Bool := decide ¬(g₀.1 = 1 ∨ g₀.1 = 3 ∨ g₀.1 = 5 ∨ g₀.1 = 7)
  let H₁ := H.map (a75SymEquiv sA false (fun _ ↦ 1)).toAddMonoidHom
  have hcard₁ : Nat.card H₁ = 32 :=
    (AddSubgroup.card_map_of_injective (a75SymEquiv sA false (fun _ ↦ 1)).injective).trans hcard
  have hok₁ : ∀ x ∈ H₁, ok75 x := by rintro _ ⟨x, hx, rfl⟩; exact ok75_a75SymEquiv _ _ _ (hok x hx)
  obtain ⟨g₁, hg₁H, hg₁1⟩ : ∃ g ∈ H₁, g.1 = 1 := by
    let g' := a75SymEquiv sA false (fun _ ↦ 1) g₀
    have hg'odd : g'.1 = 1 ∨ g'.1 = 3 ∨ g'.1 = 5 ∨ g'.1 = 7 := by
      dsimp only [g', a75SymEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, sA]
      by_cases h : g₀.1 = 1 ∨ g₀.1 = 3 ∨ g₀.1 = 5 ∨ g₀.1 = 7
      · simp [h]
      · simp [h, hodd_or.resolve_left h]
    refine ⟨g'.1.val • g', H₁.nsmul_mem ⟨g₀, hg₀H, rfl⟩ g'.1.val, ?_⟩
    rcases hg'odd with h | h | h | h <;> (change g'.1.val • g'.1 = 1; rw [h]; decide)
  let proj0 : H₁ →+ ZMod 8 := AddMonoidHom.mk' (fun x ↦ x.1.1) fun _ _ ↦ rfl
  have hker0 : Nat.card proj0.ker = 4 := by
    have hsurj : Function.Surjective proj0 := fun a ↦
      ⟨⟨a.val • g₁, H₁.nsmul_mem hg₁H a.val⟩, by change a.val • g₁.1 = a; simp [hg₁1]⟩
    have h1 := AddSubgroup.card_mul_index proj0.ker
    have h2 : proj0.ker.index = Nat.card (ZMod 8) := (AddSubgroup.index_eq_card proj0.ker).trans
      (Nat.card_congr ((QuotientAddGroup.quotientKerEquivRange proj0).trans
        (AddEquiv.ofBijective (AddSubgroup.subtype _) ⟨Subtype.val_injective, fun a ↦ by
          obtain ⟨x, rfl⟩ := hsurj a; exact ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩⟩)).toEquiv)
    rw [h2, Nat.card_zmod, hcard₁] at h1; omega
  obtain ⟨v, hvH, hv0, hv1, hv2, hv3⟩ : ∃ v ∈ H₁, v.1 = 0 ∧ v.2.1 = 2 ∧
      (v.2.2.1 = 1 ∨ v.2.2.1 = 3) ∧ (v.2.2.2 = 1 ∨ v.2.2.2 = 3) := by
    have hne_sub : ∃ x : proj0.ker, x.1.1 ≠ 0 ∧ x.1.1 ≠ (0, 4, 2, 2) := by
      by_contra hno; push Not at hno
      let f : proj0.ker → Bool := fun x ↦ decide (x.1.1 = 0)
      have hf : Function.Injective f := fun x y hxy ↦ Subtype.ext <| Subtype.ext <| by
        by_cases hx : x.1.1 = 0 <;> by_cases hy : y.1.1 = 0
        · exact hx.trans hy.symm
        · have hfx : f x = true := decide_eq_true hx
          have hfy : f y = false := decide_eq_false hy
          rw [hfx, hfy] at hxy; cases hxy
        · have hfx : f x = false := decide_eq_false hx
          have hfy : f y = true := decide_eq_true hy
          rw [hfx, hfy] at hxy; cases hxy
        · exact (hno x hx).trans (hno y hy).symm
      have hcardB : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
      have := (Nat.card_le_card_of_injective f hf).trans_eq hcardB; omega
    obtain ⟨⟨⟨v, hvH⟩, hv0⟩, hvne0, hvne4⟩ := hne_sub; have hv0' : v.1 = 0 := hv0
    have hvc := (by decide : ∀ (b : ZMod 8) (c d : ZMod 4), ok75 (0, b, c, d) →
      (b = 0 ∧ c = 0 ∧ d = 0) ∨ (b = 4 ∧ c = 2 ∧ d = 2) ∨
        ((b = 2 ∨ b = 6) ∧ (c = 1 ∨ c = 3) ∧ (d = 1 ∨ d = 3))) v.2.1 v.2.2.1 v.2.2.2 (by
      have := hok₁ v hvH; rwa [show v =
        (0, v.2.1, v.2.2.1, v.2.2.2) from Prod.ext hv0' rfl] at this)
    rcases hvc with ⟨hb, hc, hd⟩ | ⟨hb, hc, hd⟩ | ⟨hb | hb, hc, hd⟩
    · exact absurd (Prod.ext hv0' (Prod.ext hb (Prod.ext hc hd))) hvne0
    · exact absurd (Prod.ext hv0' (Prod.ext hb (Prod.ext hc hd))) hvne4
    · exact ⟨v, hvH, hv0', hb, hc, hd⟩
    · exact ⟨-v, H₁.neg_mem hvH, by change -v.1 = 0; rw [hv0']; rfl,
        by change -v.2.1 = 2; rw [hb]; decide,
        by rcases hc with hc | hc <;> (change -v.2.2.1 = 1 ∨ -v.2.2.1 = 3; rw [hc]; decide),
        by rcases hd with hd | hd <;> (change -v.2.2.2 = 1 ∨ -v.2.2.2 = 3; rw [hd]; decide)⟩
  let u2 : ℤˣ := if v.2.2.1 = 3 then 1 else -1; let u3 : ℤˣ := if v.2.2.2 = 1 then 1 else -1
  let uA : Fin 4 → ℤˣ := ![1, 1, u2, u3]
  let H₂ := H₁.map (a75SymEquiv false false uA).toAddMonoidHom
  have hok₂ : ∀ x ∈ H₂, ok75 x := by rintro _ ⟨x, hx, rfl⟩; exact ok75_a75SymEquiv _ _ _ (hok₁ x hx)
  have hv₂H : ((0 : ZMod 8), (2 : ZMod 8), (3 : ZMod 4), (1 : ZMod 4)) ∈ H₂ :=
    ⟨v, hvH, Prod.ext (by simp [a75SymEquiv, uA, hv0]) (Prod.ext (by simp [a75SymEquiv, uA, hv1])
      (Prod.ext (by change u2 • v.2.2.1 = 3; dsimp only [u2]; rcases hv2 with h | h <;>
        (rw [h]; decide)) (by change u3 • v.2.2.2 = 1; dsimp only [u3]; rcases hv3 with h | h <;>
          (rw [h]; decide))))⟩
  let g₂ := a75SymEquiv false false uA g₁
  have hg₂H : g₂ ∈ H₂ := ⟨g₁, hg₁H, rfl⟩
  have hg₂1 : g₂.1 = 1 := by simp [g₂, a75SymEquiv, uA, hg₁1]
  have hg₂odd : g₂.2.1 = 1 ∨ g₂.2.1 = 3 ∨ g₂.2.1 = 5 ∨ g₂.2.1 = 7 := by
    refine (by decide : ∀ b : ZMod 8, ok75 (4, 4 • b, 0, 0) → b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7) _ ?_
    have h4g := hok₂ (4 • g₂) (H₂.nsmul_mem hg₂H 4); have h4z : ∀ c : ZMod 4, 4 • c = 0 := by decide
    rwa [show 4 • g₂ = (4, 4 • g₂.2.1, 0, 0) from Prod.ext (by change 4 • g₂.1 = 4; rw [hg₂1]; rfl)
      (Prod.ext rfl (Prod.ext (h4z g₂.2.2.1) (h4z g₂.2.2.2)))] at h4g
  obtain ⟨w, hwH, hw0, hw1⟩ : ∃ w ∈ H₂, w.1 = 1 ∧ w.2.1 = 1 := by
    have hk : ∃ k : ℕ, g₂.2.1 + k • (2 : ZMod 8) = 1 := by
      rcases hg₂odd with h | h | h | h
      · exact ⟨0, by rw [h]; decide⟩
      · exact ⟨3, by rw [h]; decide⟩
      · exact ⟨2, by rw [h]; decide⟩
      · exact ⟨1, by rw [h]; decide⟩
    obtain ⟨k, hk⟩ := hk
    exact ⟨g₂ + k • (0, 2, 3, 1), H₂.add_mem hg₂H (H₂.nsmul_mem hv₂H k), by simp [hg₂1], hk⟩
  have hcd : (w.2.2.1 = 1 ∧ w.2.2.2 = 2) ∨ (w.2.2.1 = 2 ∧ w.2.2.2 = 3) :=
    (by decide : ∀ c d : ZMod 4, ok75 (1, 1, c, d) → ok75 (1, 3, c + 3, d + 1) →
      ok75 (2, 2, 2 • c, 2 • d) → (c = 1 ∧ d = 2) ∨ (c = 2 ∧ d = 3)) w.2.2.1 w.2.2.2
      (by have := hok₂ w hwH
          rwa [show w = (1, 1, w.2.2.1, w.2.2.2) from Prod.ext hw0 (Prod.ext hw1 rfl)] at this)
      (by have := hok₂ (w + (0, 2, 3, 1)) (H₂.add_mem hwH hv₂H)
          rwa [show w + (0, 2, 3, 1) = (1, 3, w.2.2.1 + 3, w.2.2.2 + 1) from
            Prod.ext (by change w.1 + 0 = 1; rw [hw0]; rfl)
              (Prod.ext (by change w.2.1 + 2 = 3; rw [hw1]; rfl) rfl)] at this)
      (by have := hok₂ (2 • w) (H₂.nsmul_mem hwH 2)
          rwa [show 2 • w = (2, 2, 2 • w.2.2.1, 2 • w.2.2.2) from
            Prod.ext (by change 2 • w.1 = 2; rw [hw0]; rfl)
              (Prod.ext (by change 2 • w.2.1 = 2; rw [hw1]; rfl) rfl)] at this)
  have hH₂_eq : H₂ = H.map (a75SymEquiv sA false uA).toAddMonoidHom := by
    ext z; simp only [H₂, H₁, AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
    have hact : ∀ x, a75SymEquiv false false uA (a75SymEquiv sA false (fun _ ↦ 1) x) =
        a75SymEquiv sA false uA x := fun x ↦ by cases sA <;> simp [a75SymEquiv]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, (hact x).symm.trans h⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, (hact x).trans h⟩⟩
  rcases hcd with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · refine ⟨sA, false, uA, ?_, ?_⟩
    · rw [← hH₂_eq]
      exact (show w = (1, 1, 1, 2) from Prod.ext hw0 (Prod.ext hw1 (Prod.ext hc hd))) ▸ hwH
    · rw [← hH₂_eq]
      exact (show w - (0, 2, 3, 1) = (1, 7, 2, 1) from
        Prod.ext (by change w.1 - 0 = 1; rw [hw0]; rfl)
          (Prod.ext (by change w.2.1 - 2 = 7; rw [hw1]; rfl)
            (Prod.ext (by change w.2.2.1 - 3 = 2; rw [hc]; rfl)
              (by change w.2.2.2 - 1 = 1; rw [hd]; rfl)))) ▸ H₂.sub_mem hwH hv₂H
  · let uB : Fin 4 → ℤˣ := ![1, 1, -u3, -u2]
    have hcompT : H₂.map (a75SymEquiv false true ![1, 1, -1, -1]).toAddMonoidHom =
        H.map (a75SymEquiv sA true uB).toAddMonoidHom := by
      ext z; simp only [hH₂_eq, AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
      have hact : ∀ x, a75SymEquiv false true ![1, 1, -1, -1] (a75SymEquiv sA false uA x) =
          a75SymEquiv sA true uB x := fun x ↦ by
        cases sA <;> ext <;> simp [a75SymEquiv, uA, uB, neg_smul, Units.smul_def, zsmul_eq_mul]
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, (hact x).symm.trans h⟩,
        fun ⟨x, hx, h⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, (hact x).trans h⟩⟩
    refine ⟨sA, true, uB, ?_, ?_⟩
    · rw [← hcompT]; refine ⟨w, hwH, Prod.ext (by change (1 : ℤˣ) • w.1 = 1; rw [hw0]; rfl)
        (Prod.ext (by change (1 : ℤˣ) • w.2.1 = 1; rw [hw1]; rfl)
          (Prod.ext (by change (-1 : ℤˣ) • w.2.2.2 = 1; rw [hd]; decide)
            (by change (-1 : ℤˣ) • w.2.2.1 = 2; rw [hc]; decide)))⟩
    · rw [← hcompT]; refine ⟨w - (0, 2, 3, 1), H₂.sub_mem hwH hv₂H,
        Prod.ext (by change (1 : ℤˣ) • (w.1 - 0) = 1; rw [hw0]; rfl)
          (Prod.ext (by change (1 : ℤˣ) • (w.2.1 - 2) = 7; rw [hw1]; decide)
            (Prod.ext (by change (-1 : ℤˣ) • (w.2.2.2 - 1) = 2; rw [hd]; decide)
              (by change (-1 : ℤˣ) • (w.2.2.1 - 3) = 1; rw [hc]; decide)))⟩

/-- Every Lagrangian root-free glue subgroup for `A₇² D₅²` produces a lattice isometric to
`a7SquaredD5Squared.lattice`. -/
theorem nonempty_isometry_gluedLattice_a7SquaredD5Squared
    (H : AddSubgroup RootfulNiemeierType.a7SquaredD5Squared.glueModule)
    (hH : RootfulNiemeierType.a7SquaredD5Squared.glueModule.IsLagrangian H)
    (hmin : ∀ w ∈ H, w ≠ 0 →
      4 ≤ ∑ i, (RootfulNiemeierType.a7SquaredD5Squared.componentType i).glueMinimum
        (RootfulNiemeierType.a7SquaredD5Squared.isSimplyLaced_componentType i) (w i)) :
    Nonempty (Isometry
      (gluedLattice RootfulNiemeierType.a7SquaredD5Squared.componentType
        RootfulNiemeierType.a7SquaredD5Squared.isSimplyLaced_componentType
        RootfulNiemeierType.a7SquaredD5Squared.valid_componentType H hH.isIsotropic)
      RootfulNiemeierType.a7SquaredD5Squared.lattice) := by
  let t : Fin 4 → DynkinType := ![A 7, A 7, D 5, D 5]
  let ht : ∀ i, (t i).IsSimplyLaced := fun i ↦ match i with
    | 0 | 1 => isSimplyLaced_A 7 | 2 | 3 => isSimplyLaced_D 5
  have hv : ∀ i, (t i).Valid := fun i ↦ by fin_cases i <;> simp [t, valid_A, valid_D]
  have hm : RootfulNiemeierType.a7SquaredD5Squared.components.length = 4 := rfl
  have hc : ∀ i : Fin RootfulNiemeierType.a7SquaredD5Squared.components.length,
      t (Fin.cast hm i) = RootfulNiemeierType.a7SquaredD5Squared.componentType i :=
    fun i ↦ by fin_cases i <;> rfl
  refine nonempty_isometry_of_explicit_family .a7SquaredD5Squared t ht hv hm hc H hH ?_
  let φ := RootfulNiemeierType.a7SquaredD5Squared.glueModuleIsometry ht hm hc
  let H₁ := H.map φ.toAddEquiv.toAddMonoidHom
  let H₂ := RootfulNiemeierType.a7SquaredD5Squared.glueSubgroup.map φ.toAddEquiv.toAddMonoidHom
  have hL₁ : (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)).IsLagrangian H₁ :=
    (FiniteQuadraticModule.Isometry.isLagrangian_map_iff _ φ H).mpr hH
  have hH₂ : (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)).IsIsotropic H₂ :=
    (FiniteQuadraticModule.Isometry.isIsotropic_map_iff _ φ _).mpr
      RootfulNiemeierType.a7SquaredD5Squared.isIsotropic_glueSubgroup
  let d5Eq := FiniteQuadraticModule.Isometry.ofEq
    (glueAlphabet_D_of_odd 5 (isSimplyLaced_D 5) (by decide))
  let e : (∀ i, (t i).glueAlphabet (ht i)) ≃+ (ZMod 8 × ZMod 8 × ZMod 4 × ZMod 4) :=
    { toFun := fun w ↦ (w 0, w 1, d5Eq (w 2), d5Eq (w 3))
      invFun := fun x i ↦ match i with
        | 0 => x.1 | 1 => x.2.1 | 2 => d5Eq.symm x.2.2.1 | 3 => d5Eq.symm x.2.2.2
      left_inv := fun w ↦ by
        ext i; fin_cases i <;> first | rfl | exact d5Eq.symm_apply_apply _
      right_inv := fun ⟨_, _, c, d⟩ ↦
        Prod.ext rfl (Prod.ext rfl (Prod.ext (d5Eq.apply_symm_apply c) (d5Eq.apply_symm_apply d)))
      map_add' := fun x y ↦ Prod.ext rfl (Prod.ext rfl (Prod.ext
        (map_add d5Eq.toAddEquiv (x 2) (y 2)) (map_add d5Eq.toAddEquiv (x 3) (y 3)))) }
  have hcardE : Nat.card (H₁.map e.toAddMonoidHom) = 32 :=
    (AddSubgroup.card_map_of_injective e.injective).trans
      ((AddSubgroup.card_map_of_injective φ.toAddEquiv.injective).trans
        (natCard_of_isLagrangian .a7SquaredD5Squared hH))
  have hokE : ∀ x ∈ H₁.map e.toAddMonoidHom, ok75 x := by
    rintro _ ⟨w, hw, rfl⟩; by_cases hw0 : w = 0
    · exact Or.inl (by rw [hw0, map_zero])
    · right
      have hgm : ∑ i : Fin 4, (t i).glueMinimum (ht i) (w i) = (m75 (e w) : ℚ) / 8 := by
        rw [Fin.sum_univ_four]
        have h0 : (A 7).glueMinimum (isSimplyLaced_A 7) (e w).1 =
            ((e w).1.val : ℚ) * (8 - (e w).1.val) / 8 := by rw [glueMinimum_A]; ring
        have h1 : (A 7).glueMinimum (isSimplyLaced_A 7) (e w).2.1 =
            ((e w).2.1.val : ℚ) * (8 - (e w).2.1.val) / 8 := by rw [glueMinimum_A]; ring
        have h2 := glueMinimum_D_of_odd 5 (isSimplyLaced_D 5) (by decide) (w 2) (e w).2.2.1 rfl
        have h3 := glueMinimum_D_of_odd 5 (isSimplyLaced_D 5) (by decide) (w 3) (e w).2.2.2 rfl
        change (A 7).glueMinimum _ (e w).1 + (A 7).glueMinimum _ (e w).2.1 +
          (D 5).glueMinimum _ (w 2) + (D 5).glueMinimum _ (w 3) = _
        rw [h0, h1, h2, h3]; dsimp only [m75]
        split_ifs <;> simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (le_of_lt (e w).1.val_lt),
          Nat.cast_sub (le_of_lt (e w).2.1.val_lt), Nat.cast_ofNat, Nat.cast_zero] <;> ring
      obtain ⟨k, hk⟩ := exists_int_two_mul_eq_sum_glueMinimum
        ((FiniteQuadraticModule.isIsotropic_def _).mp hL₁.isIsotropic w hw)
      have hminw : 4 ≤ ∑ i : Fin 4, (t i).glueMinimum (ht i) (w i) := by
        obtain ⟨w₀, hw₀, rfl⟩ := hw
        exact (hmin w₀ hw₀ (fun h ↦ hw0 (by rw [h]; exact map_zero φ.toAddEquiv.toAddMonoidHom))
          ).trans_eq (RootfulNiemeierType.sum_glueMinimum_glueModuleIsometry
            .a7SquaredD5Squared ht hm hc w₀).symm
      rw [hgm] at hk hminw
      exact ⟨Int.natCast_dvd_natCast.mp ⟨k, by
        exact_mod_cast (by linarith : (m75 (e w) : ℚ) = 16 * k)⟩,
        by exact_mod_cast (by linarith : (32 : ℚ) ≤ m75 (e w))⟩
  obtain ⟨sA, sD, u, hg1, hg2⟩ :=
    a7SquaredD5Squared_unique_explicit (H₁.map e.toAddMonoidHom) hcardE hokE
  let σ : Equiv.Perm (Fin 4) := (if sA then Equiv.swap 0 1 else Equiv.refl _).trans
    (if sD then Equiv.swap 2 3 else Equiv.refl _)
  have hσ : ∀ k : Fin 4, t (σ k) = t k := fun k ↦ by cases sA <;> cases sD <;> fin_cases k <;> rfl
  let cσ := piGlueAlphabetCongr t ht (s := t) (hs := ht) σ hσ
  let H₁' := H₁.map cσ.toAddEquiv.toAddMonoidHom
  have hH₁' : (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)).IsIsotropic H₁' :=
    (FiniteQuadraticModule.Isometry.isIsotropic_map_iff _ cσ H₁).mpr hL₁.isIsotropic
  let uEquiv : (∀ i, (t i).glueAlphabet (ht i)) ≃+ (∀ i, (t i).glueAlphabet (ht i)) :=
    { toFun := fun w i ↦ u i • w i, invFun := fun w i ↦ u i • w i,
      left_inv := fun w ↦ by ext i; exact units_smul_units_smul _ _,
      right_inv := fun w ↦ by ext i; exact units_smul_units_smul _ _,
      map_add' := fun _ _ ↦ by ext i; simp [smul_add] }
  let K := H₁'.map uEquiv.toAddMonoidHom
  have hK_eq_map : K.map e.toAddMonoidHom =
      (H₁.map e.toAddMonoidHom).map (a75SymEquiv sA sD u).toAddMonoidHom := by
    ext z; simp only [K, H₁', AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
    have hact : ∀ w : ∀ i, (t i).glueAlphabet (ht i),
        e (uEquiv (cσ w)) = a75SymEquiv sA sD u (e w) := fun w ↦ by
      have hc0 := piGlueAlphabetCongr_apply t ht (s := t) (hs := ht) σ hσ w 0
      have hc1 := piGlueAlphabetCongr_apply t ht (s := t) (hs := ht) σ hσ w 1
      have hc2 := piGlueAlphabetCongr_apply t ht (s := t) (hs := ht) σ hσ w 2
      have hc3 := piGlueAlphabetCongr_apply t ht (s := t) (hs := ht) σ hσ w 3
      have hsm : ∀ (v : ℤˣ) (x : (D 5).glueAlphabet (isSimplyLaced_D 5)),
          d5Eq (v • x) = v • d5Eq x := fun v x ↦ by
        rw [Units.smul_def, Units.smul_def]; exact map_zsmul d5Eq.toAddEquiv (v : ℤ) x
      cases sA <;> cases sD <;>
        exact Prod.ext
          (by change u 0 • cσ w 0 = _; rw [hc0]; exact congrArg (u 0 • ·) (ofEq_self _ _))
          (Prod.ext
            (by change u 1 • cσ w 1 = _; rw [hc1]; exact congrArg (u 1 • ·) (ofEq_self _ _))
            (Prod.ext ((hsm (u 2) (cσ w 2)).trans
                (congrArg (u 2 • ·) (congrArg d5Eq (hc2.trans (ofEq_self _ _)))))
              ((hsm (u 3) (cσ w 3)).trans
                (congrArg (u 3 • ·) (congrArg d5Eq (hc3.trans (ofEq_self _ _)))))))
    exact ⟨fun ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, h⟩ ↦ ⟨e w, ⟨w, hw, rfl⟩, (hact w).symm.trans h⟩,
      fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ ⟨uEquiv (cσ w), ⟨cσ w, ⟨w, hw, rfl⟩, rfl⟩, (hact w).trans h⟩⟩
  have hK_le : H₂ ≤ K := by
    have heq2 : H₂ = AddSubgroup.closure
        {w | ∃ l ∈ RootfulNiemeierType.a7SquaredD5Squared.glueWords,
          decodeGlueWord t ht l = some w} :=
      RootfulNiemeierType.map_glueSubgroup_glueModuleIsometry .a7SquaredD5Squared ht hm hc
    refine heq2 ▸ (AddSubgroup.closure_le K).mpr ?_; rintro w ⟨l, hl, hw⟩
    have hl' : l = [1, 1, 1, 2] ∨ l = [1, 7, 2, 1] := by clear hw; revert l hl; decide
    rw [decodeGlueWord_eq_some_iff] at hw
    have hd5 : ∀ j : Fin 4,
        (((D 5).glueLabelEquiv (isSimplyLaced_D 5)).symm (d5Eq.symm (j.val : ZMod 4))).val =
          j.val := fun j ↦ congrArg Fin.val <|
      ((D 5).glueLabelEquiv (isSimplyLaced_D 5)).symm_apply_eq.mpr <| d5Eq.injective <|
        (d5Eq.apply_symm_apply _).trans
          (glueLabelEquiv_D_of_odd 5 (isSimplyLaced_D 5) (by decide) j).symm
    have hA : ∀ a : ZMod 8, (((A 7).glueLabelEquiv (isSimplyLaced_A 7)).symm a).val = a.val :=
      fun a ↦ congrArg Fin.val (glueLabelEquiv_A_symm_apply 7 (isSimplyLaced_A 7) a)
    have hmem_of : ∀ (a b : ZMod 8) (c d : Fin 4),
        (a, b, (c.val : ZMod 4), (d.val : ZMod 4)) ∈
          (H₁.map e.toAddMonoidHom).map (a75SymEquiv sA sD u).toAddMonoidHom →
        [a.val, b.val, c.val, d.val] = l → w ∈ K := fun a b c d hx hlist ↦ by
      rw [← hK_eq_map] at hx; rcases hx with ⟨y, hy, hyx⟩
      have hwk : e.symm (a, b, (c.val : ZMod 4), (d.val : ZMod 4)) ∈ K :=
        hyx ▸ (e.symm_apply_apply y).symm ▸ hy
      have hcode : encodeGlueWord t ht (e.symm (a, b, (c.val : ZMod 4), (d.val : ZMod 4))) = l := by
        rw [encodeGlueWord_def]
        simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one,
          Fin.succ_one_eq_two, Fin.reduceSucc]
        change [(((A 7).glueLabelEquiv (isSimplyLaced_A 7)).symm a).val,
          (((A 7).glueLabelEquiv (isSimplyLaced_A 7)).symm b).val,
          (((D 5).glueLabelEquiv (isSimplyLaced_D 5)).symm (d5Eq.symm (c.val : ZMod 4))).val,
          (((D 5).glueLabelEquiv (isSimplyLaced_D 5)).symm (d5Eq.symm (d.val : ZMod 4))).val] = l
        rw [hA a, hA b, hd5 c, hd5 d]; exact hlist
      exact (encodeGlueWord_injective t ht (hw.symm.trans hcode.symm)) ▸ hwk
    rcases hl' with rfl | rfl
    · exact hmem_of 1 1 1 2 hg1 rfl
    · exact hmem_of 1 7 2 1 hg2 rfl
  have hK_eq : K = H₂ := (addSubgroup_eq_of_le_of_natCard_eq hK_le <|
    ((AddSubgroup.card_map_of_injective φ.toAddEquiv.injective).trans
      (natCard_of_isLagrangian .a7SquaredD5Squared
        RootfulNiemeierType.a7SquaredD5Squared.isLagrangian_glueSubgroup)).trans
      ((AddSubgroup.card_map_of_injective uEquiv.injective).trans
        ((AddSubgroup.card_map_of_injective cσ.toAddEquiv.injective).trans
          ((AddSubgroup.card_map_of_injective φ.toAddEquiv.injective).trans
            (natCard_of_isLagrangian .a7SquaredD5Squared hH)))).symm).symm
  have hK_iso : (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)).IsIsotropic K :=
    hK_eq ▸ hH₂
  have eA := gluedLatticeIsometryOfEq t ht hv H₁ hL₁.isIsotropic hv hH₁' σ hσ fun w ↦
    ⟨fun ⟨x, hx, hx'⟩ ↦ cσ.injective hx' ▸ hx, fun hw ↦ ⟨w, hw, rfl⟩⟩
  have eB := gluedLatticePiIsometry t ht hv H₁' hH₁' hv hK_iso
    (fun i ↦ Isometry.unitsSMul (u i) ((t i).rootLattice (ht i))) (fun i x ↦ u i • x)
    (fun i x ↦ glueAlphabetIsometry_unitsSMul (hv i) (ht i) (u i) x)
    (fun w ↦ ⟨fun ⟨x, hx, hx'⟩ ↦ uEquiv.injective hx' ▸ hx, fun hw ↦ ⟨w, hw, rfl⟩⟩)
  exact ⟨(eA.trans eB).trans (gluedLattice_isometry_of_subgroup_eq hv hK_iso hH₂ hK_eq)⟩

end PaperLib.NiemeierClassification
