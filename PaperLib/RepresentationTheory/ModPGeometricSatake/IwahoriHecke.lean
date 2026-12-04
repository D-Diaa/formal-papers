module

public import PaperLib.RepresentationTheory.ModPGeometricSatake.AffineTits
public import PaperLib.RepresentationTheory.Reductive.Satake
public import PaperLib.RepresentationTheory.HeckeAlgebra.ZeroHecke.Algebra
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.GroupTheory.Coxeter.Matsumoto
public import TauCeti.NumberTheory.HeckeRing.Degree
public import TauCeti.NumberTheory.HeckeRing.Normalizer

import Mathlib.Tactic.Group

/-!
# Mod-`p` Iwahori–Hecke Algebra and Extended Demazure Basis

Constructs the standard Iwahori–Bruhat basis `T_x = [I n_x I]` of the mod-`p` Iwahori–Hecke
algebra `𝕋 ⊤ I (ZMod p)` for a `ChevalleyDatum D` over a non-Archimedean local field `F` of
residue characteristic `p`, establishes its Iwahori–Matsumoto relations, lifts
`PaperLib.ZeroHeckeAlgebra` into `𝕋 ⊤ I (ZMod p)`, and constructs the extended Demazure basis
`iwahoriDemazureBasis`:

1. **Iwahori–Matsumoto relations**:
   - `iwahoriHeckeBasis_simple_mul_eq`: `T_{s_a} * T_x = T_{s_a x}` when `ℓ(x) ≤ ℓ(s_a x)`.
   - `iwahoriHeckeBasis_simple_mul_self`: `T_{s_a} * T_{s_a} = -T_{s_a}` in `𝕋 ⊤ I (ZMod p)`.
   - `iwahoriHeckeBasis_mul_alcoveStab_right`, `iwahoriHeckeBasis_alcoveStab_mul_left`:
     `T_x * T_ω = T_{x ω}` and `T_ω * T_x = T_{ω x}` for `ω ∈ Ω_D`.
2. **Zero-Hecke algebra lift**: `iwahoriZeroHeckeHom` sending `barPiW cs u ↦ T_u` and
   `piW cs u ↦ ∑_{v ≤ u} T_v`.
3. **Extended Demazure basis**: `iwahoriDemazureBasis F p x = ∑_{y ≤_ext x} T_y` satisfying
   `iwahoriDemazureBasis_mul : D_x * D_y = D_{x ⋆ y}`.
-/

public section

open AlgebraicGeometry.Parahoric
open RootPairing.AffineCoxeter
open scoped HeckeCosetModule Pointwise ValuativeRel

namespace TauCeti.DynkinType.ChevalleyDatum

universe u

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-! ### Part 1: Multiplicity Invariance and Iwahori–Hecke Basis -/

section IwahoriBasis

private theorem multiplicity_eq_of_mk_eq {G : Type*} [Group G] {Δ : Submonoid G} {H : Subgroup G}
    [IsHeckeTriple Δ H H] {g₁ g₁' g₂ g₂' d d' : Δ}
    (h₁ : HeckeCoset.mk H H g₁ = HeckeCoset.mk H H g₁')
    (h₂ : HeckeCoset.mk H H g₂ = HeckeCoset.mk H H g₂')
    (hd : HeckeCoset.mk H H d = HeckeCoset.mk H H d') :
    DoubleCoset.multiplicity H H H g₁.1 g₂.1 d.1 =
      DoubleCoset.multiplicity H H H g₁'.1 g₂'.1 d'.1 := by
  classical
  have h12 : DoubleCoset.multiplicity H H H g₁.1 g₂.1 d.1 =
      DoubleCoset.multiplicity H H H g₁'.1 g₂'.1 d.1 := by
    have hL :=
      HeckeCoset.card_filter_smulOrbit_eq_multiplicity (H := H) g₁ g₂ ⟨1, Δ.one_mem⟩ d
    have hR :=
      HeckeCoset.card_filter_smulOrbit_eq_multiplicity (H := H) g₁' g₂' ⟨1, Δ.one_mem⟩ d
    simp only [inv_one, one_mul] at hL hR
    rw [← hL, ← hR, HeckeCoset.smulOrbit_congr_left _ h₁]
    congr 1
    ext i
    simp only [Finset.mem_filter, HeckeCoset.smulOrbit_congr_left _ h₂]
  have hd_mem : d'.1 ∈ DoubleCoset.doubleCoset d.1 (H : Set G) H := by
    rw [HeckeCoset.eq_iff.mp hd]
    exact DoubleCoset.mem_doubleCoset_self H H d'.1
  exact h12.trans (DoubleCoset.multiplicity_doubleCoset_congr g₁'.1 g₂'.1 hd_mem).symm

/-- Standard Iwahori–Bruhat basis element `T_x = [I n_x I] ∈ 𝕋 ⊤ I (ZMod p)`. -/
noncomputable def iwahoriHeckeBasis (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ) (x : D.extAffineWeylSubgroup) :
    𝕋 (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (ZMod p) :=
  HeckeCosetModule.single (ZMod p)
    (HeckeCoset.mk (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) ⟨D.extWeylRep F x, trivial⟩) 1

theorem iwahoriHeckeBasis_def (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ) (x : D.extAffineWeylSubgroup) :
    D.iwahoriHeckeBasis F p x =
      HeckeCosetModule.single (ZMod p)
        (HeckeCoset.mk (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)
          ⟨D.extWeylRep F x, trivial⟩) 1 := (rfl)

theorem heckeCoset_iwahori_eq_of_affineWeylProj_eq (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : D.weylSubgroup F}
    {x : D.extAffineWeylSubgroup} (h : D.affineWeylProj F n = x) :
    HeckeCoset.mk (Δ := (⊤ : Submonoid (D.points F))) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)
        ⟨n.1, trivial⟩ =
      HeckeCoset.mk (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)
        ⟨D.extWeylRep F x, trivial⟩ := by
  rw [HeckeCoset.eq_iff]
  exact D.doubleCoset_iwahori_eq_of_affineWeylProj_eq F
    (h.trans (D.affineWeylProj_extWeylRep F x).symm)

theorem iwahoriHeckeBasis_eq_single_of_affineWeylProj_eq (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ) {n : D.weylSubgroup F}
    {x : D.extAffineWeylSubgroup} (h : D.affineWeylProj F n = x) :
    D.iwahoriHeckeBasis F p x =
      HeckeCosetModule.single (ZMod p)
        (HeckeCoset.mk (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) ⟨n.1, trivial⟩) 1 := by
  rw [iwahoriHeckeBasis_def, D.heckeCoset_iwahori_eq_of_affineWeylProj_eq F h]

theorem iwahoriHeckeBasis_one (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ) :
    D.iwahoriHeckeBasis F p 1 = 1 := by
  rw [D.iwahoriHeckeBasis_eq_single_of_affineWeylProj_eq F p (n := 1) (map_one _)]
  rfl

theorem heckeCoset_iwahori_injective (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    Function.Injective fun x : D.extAffineWeylSubgroup =>
      HeckeCoset.mk (Δ := (⊤ : Submonoid (D.points F)))
        (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) ⟨D.extWeylRep F x, trivial⟩ := by
  intro x y h
  exact D.doubleCoset_iwahori_inj F
    ((HeckeCoset.eq_iff (Δ := (⊤ : Submonoid (D.points F)))).mp h)

theorem iwahoriHeckeBasis_injective (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] :
    Function.Injective (D.iwahoriHeckeBasis F p) := by
  classical
  intro x y h
  have h1 : HeckeCoset.mk (Δ := (⊤ : Submonoid (D.points F))) (D.iwahoriSubgroup F)
      (D.iwahoriSubgroup F) ⟨D.extWeylRep F x, trivial⟩ =
    HeckeCoset.mk (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) ⟨D.extWeylRep F y, trivial⟩ := by
    by_contra hne
    have hne' : HeckeCoset.mk (Δ := (⊤ : Submonoid (D.points F))) (D.iwahoriSubgroup F)
        (D.iwahoriSubgroup F) ⟨D.extWeylRep F y, trivial⟩ ≠
      HeckeCoset.mk (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)
        ⟨D.extWeylRep F x, trivial⟩ := Ne.symm hne
    have heval := congrArg (fun f => f (HeckeCoset.mk (D.iwahoriSubgroup F)
      (D.iwahoriSubgroup F) ⟨D.extWeylRep F x, trivial⟩)) h
    simp only [iwahoriHeckeBasis_def, HeckeCosetModule.single_apply, ↓reduceIte, hne'] at heval
    exact one_ne_zero heval
  exact D.heckeCoset_iwahori_injective F h1

end IwahoriBasis

/-! ### Part 2: Iwahori–Matsumoto Relations -/

section IwahoriMatsumoto

private theorem affRootAct_affineSimpleRep_neg_wallPosRoot (F : Type u) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (a : Option (t.rationalBase ht).support) :
    let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    let P := t.rationalRootSystem ht
    let rb := t.rationalBase ht
    affRootAct P
        (D.mem_extAffineWeylSubgroup_iff.mp
          (D.affineWeylProj F (D.affineSimpleRep F π a)).2).1
        (affRootNeg P (wallPosRoot P rb a)) =
      wallPosRoot P rb a := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let rb := t.rationalBase ht
  let p := wallPosRoot P rb a
  apply affRoot_eq_of_forall_sub_eq P
  intro z
  have hproj : (D.affineWeylProj F (D.affineSimpleRep F π a)).1 =
      P.affineCoreflection p.1 p.2 := by
    rw [D.affineWeylProj_affineSimpleRep F hπ a, coe_affineSimpleRefl,
      ← affineCoreflection_wallPosRoot P rb a]
  have hsub := root'_affRootAct_sub P
    (D.mem_extAffineWeylSubgroup_iff.mp (D.affineWeylProj F (D.affineSimpleRep F π a)).2).1
    (affRootNeg P p) ((D.affineWeylProj F (D.affineSimpleRep F π a)).1.symm z)
  rw [AffineEquiv.apply_symm_apply] at hsub
  have hinv_eq : (D.affineWeylProj F (D.affineSimpleRep F π a)).1.symm z =
      P.affineCoreflection p.1 p.2 z := by
    have hsq : (D.affineWeylProj F (D.affineSimpleRep F π a)).1 *
        (D.affineWeylProj F (D.affineSimpleRep F π a)).1 = 1 := by
      rw [hproj, P.affineCoreflection_mul_self]
    apply (D.affineWeylProj F (D.affineSimpleRep F π a)).1.injective
    rw [AffineEquiv.apply_symm_apply, ← hproj]
    exact (congrArg (fun e : (Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ) => e z) hsq).symm
  rw [hsub, root'_affRootNeg_sub, hinv_eq, P.affineCoreflection_apply_eq_sub, map_sub, map_smul,
    P.root'_coroot_eq_pairing, P.pairing_same, smul_eq_mul]
  ring

private theorem affineSimpleExt_ne_one (a : Option (t.rationalBase ht).support) :
    D.affineSimpleExt a ≠ 1 := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  intro h
  have h1 := congrArg (fun x => (D.extAffineWeylEquiv x).left) h
  rw [D.extAffineWeylEquiv_affineSimpleExt, map_one] at h1
  change affineSimpleRefl (t.rationalRootSystem ht) (t.rationalBase ht) a = 1 at h1
  have h2 : (affineCoxeterSystemD t ht).simple a = 1 :=
    (affineCoxeterSystem_simple (t.rationalRootSystem ht) (t.rationalBase ht) a).trans h1
  have h3 := congrArg (affineCoxeterSystemD t ht).length h2
  rw [(affineCoxeterSystemD t ht).length_simple, (affineCoxeterSystemD t ht).length_one] at h3
  omega

private theorem multiplicity_affineSimpleRep_le_one (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (a : Option (t.rationalBase ht).support)
    {x : D.extAffineWeylSubgroup} (hlen : D.extLength x ≤ D.extLength (D.affineSimpleExt a * x)) :
    let I := D.iwahoriSubgroup F
    let na : D.points F := D.affineSimpleRep F π a
    let nx : D.points F := D.extWeylRep F x
    DoubleCoset.multiplicity I I I na nx (na * nx) ≤ 1 := by
  dsimp only
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let rb := t.rationalBase ht
  let I := D.iwahoriSubgroup F
  let na : D.points F := D.affineSimpleRep F π a
  let nx : D.points F := D.extWeylRep F x
  have hsq : na * na ∈ I := D.affineSimpleRep_mul_self_mem_iwahoriSubgroup F hπ a
  rw [DoubleCoset.multiplicity_def]
  have hfst : ∀ i : DoubleCoset.DecompQuotient I I na, ∀ j : DoubleCoset.DecompQuotient I I nx,
      (((i.out : D.points F) * na * ((j.out : D.points F) * nx) : D.points F) : D.points F ⧸ I) =
        (na * nx : D.points F ⧸ I) →
      i = QuotientGroup.mk (1 : I) := by
    intro i j hij
    have hm_mem :
        (na * nx)⁻¹ * ((i.out : D.points F) * na * ((j.out : D.points F) * nx)) ∈ I := by
      have hq := (QuotientGroup.eq.mp hij)
      have hinv := inv_mem hq
      have hre : (((i.out : D.points F) * na * ((j.out : D.points F) * nx))⁻¹ * (na * nx))⁻¹ =
          (na * nx)⁻¹ * ((i.out : D.points F) * na * ((j.out : D.points F) * nx)) := by group
      rwa [hre] at hinv
    let m : D.points F := (na * nx)⁻¹ * ((i.out : D.points F) * na * ((j.out : D.points F) * nx))
    obtain ⟨g', hg'I, u, hu, hsplit, hg'_conj⟩ := D.exists_iwahori_split F hπ a i.out.2
    have hconj_g' : na⁻¹ * g' * na ∈ I := by
      have hre : na⁻¹ * g' * na = (na * na)⁻¹ * (na * g' * na⁻¹) * (na * na) := by group
      rw [hre]
      exact mul_mem (mul_mem (inv_mem hsq) hg'_conj) hsq
    have hu_conj : na * u * na⁻¹ ∈ I := by
      rcases D.exists_rankOne_exchange F hπ a hu with hgood | ⟨iL, hiLI, v, hv, huv⟩
      · exact hgood
      · exfalso
        have hv_conj_aff : na * v * na⁻¹ ∈ D.affRootSubgroup F π (wallPosRoot P rb a) := by
          have hact := D.affRootAct_affineSimpleRep_neg_wallPosRoot F hπ a
          dsimp only at hact
          rw [← hact]
          exact (D.conj_affRootSubgroup F hπ (D.affineSimpleRep F π a)
            (affRootNeg P (wallPosRoot P rb a)) v).mpr hv
        have hiv : na * v * na⁻¹ ∈ I :=
          D.affRootSubgroup_le_iwahoriSubgroup_of_isAffineRootPos F hπ
            (isAffineRootPos_wallPosRoot P rb a) hv_conj_aff
        have hu_dc : na⁻¹ * u * na ∈ DoubleCoset.doubleCoset na (I : Set (D.points F)) I := by
          refine DoubleCoset.mem_doubleCoset.mpr
            ⟨(na * na)⁻¹ * iL * (na * na)⁻¹,
              mul_mem (mul_mem (inv_mem hsq) hiLI) (inv_mem hsq),
              (na * v * na⁻¹) * (na * na),
              mul_mem hiv hsq, ?_⟩
          change na * u = iL * v at huv
          have hstep :
              (na * na)⁻¹ * iL * (na * na)⁻¹ * na * ((na * v * na⁻¹) * (na * na)) =
              na⁻¹ * na⁻¹ * (iL * v) * na := by group
          rw [hstep, ← huv]
          group
        have hi_dc : na⁻¹ * (i.out : D.points F) * na ∈
            DoubleCoset.doubleCoset na (I : Set (D.points F)) I := by
          obtain ⟨a₁, ha₁, a₂, ha₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp hu_dc
          refine DoubleCoset.mem_doubleCoset.mpr
            ⟨(na⁻¹ * g' * na) * a₁, mul_mem hconj_g' ha₁, a₂, ha₂, ?_⟩
          calc na⁻¹ * (i.out : D.points F) * na
              = (na⁻¹ * g' * na) * (na⁻¹ * u * na) := by rw [hsplit]; group
            _ = (na⁻¹ * g' * na) * (a₁ * na * a₂) := by rw [heq]
            _ = (na⁻¹ * g' * na) * a₁ * na * a₂ := by group
        have hnx_prod : nx * m ∈
            DoubleCoset.doubleCoset na (I : Set (D.points F)) I *
              DoubleCoset.doubleCoset nx (I : Set (D.points F)) I := by
          refine ⟨na⁻¹ * (i.out : D.points F) * na, hi_dc,
            (j.out : D.points F) * nx,
            DoubleCoset.mem_doubleCoset.mpr ⟨(j.out : D.points F), j.out.2, 1, one_mem _, by
              rw [mul_one]⟩, ?_⟩
          dsimp only [m]
          group
        rw [D.doubleCoset_affineSimpleRep_mul_eq F hπ a hlen] at hnx_prod
        obtain ⟨b₁, hb₁, b₂, hb₂, hbe⟩ := DoubleCoset.mem_doubleCoset.mp hnx_prod
        have hnx_in : nx ∈ DoubleCoset.doubleCoset
            (D.extWeylRep F (D.affineSimpleExt a * x) : D.points F)
            (I : Set (D.points F)) I := by
          refine DoubleCoset.mem_doubleCoset.mpr
            ⟨b₁, hb₁, b₂ * m⁻¹, mul_mem hb₂ (inv_mem hm_mem), ?_⟩
          let nax : D.points F := D.extWeylRep F (D.affineSimpleExt a * x)
          calc nx = (nx * m) * m⁻¹ := by group
            _ = (b₁ * nax * b₂) * m⁻¹ := by rw [hbe]
            _ = b₁ * nax * (b₂ * m⁻¹) := by group
        have hxeq : x = D.affineSimpleExt a * x :=
          D.doubleCoset_iwahori_inj F (DoubleCoset.doubleCoset_eq_of_mem hnx_in)
        have ha1 : D.affineSimpleExt a = 1 := by
          calc D.affineSimpleExt a = (D.affineSimpleExt a * x) * x⁻¹ := by group
            _ = x * x⁻¹ := by rw [← hxeq]
            _ = 1 := mul_inv_cancel x
        exact D.affineSimpleExt_ne_one a ha1
    have hi_conj : na⁻¹ * (i.out : D.points F) * na ∈ I := by
      have hconj_u : na⁻¹ * u * na ∈ I := by
        have hre : na⁻¹ * u * na = (na * na)⁻¹ * (na * u * na⁻¹) * (na * na) := by group
        rw [hre]
        exact mul_mem (mul_mem (inv_mem hsq) hu_conj) hsq
      have hre :
          na⁻¹ * (i.out : D.points F) * na = (na⁻¹ * g' * na) * (na⁻¹ * u * na) := by
        rw [hsplit]; group
      rw [hre]
      exact mul_mem hconj_g' hconj_u
    rw [← Quotient.out_eq i]
    change QuotientGroup.mk i.out = QuotientGroup.mk (1 : I)
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ← ConjAct.toConjAct_inv, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv]
    have hre : na⁻¹ * (i.out⁻¹ * (1 : I) : I).1 * na =
        (na⁻¹ * (i.out : D.points F) * na)⁻¹ := by
      simp only [Subgroup.coe_inv, mul_one]; group
    rw [hre]
    exact inv_mem hi_conj
  have hsub : Subsingleton
      {p : DoubleCoset.DecompQuotient I I na × DoubleCoset.DecompQuotient I I nx |
        (((p.1.out : D.points F) * na * ((p.2.out : D.points F) * nx) : D.points F) :
          D.points F ⧸ I) = (na * nx : D.points F ⧸ I)} := by
    constructor
    rintro ⟨⟨i₁, j₁⟩, hp₁⟩ ⟨⟨i₂, j₂⟩, hp₂⟩
    simp only [Set.mem_ofPred_eq] at hp₁ hp₂
    have hi₁ := hfst i₁ j₁ hp₁
    have hi₂ := hfst i₂ j₂ hp₂
    obtain rfl : i₁ = i₂ := hi₁.trans hi₂.symm
    obtain rfl : j₁ = j₂ := DoubleCoset.snd_eq_of_fst_eq hp₁ hp₂
    rfl
  exact Finite.card_le_one_iff_subsingleton.mpr hsub

/-- **Length-increasing Iwahori–Matsumoto multiplication**: if `ℓ(x) ≤ ℓ(s_a x)`, then
`T_{s_a} * T_x = T_{s_a x}` in `𝕋 ⊤ I (ZMod p)`. -/
theorem iwahoriHeckeBasis_simple_mul_eq (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ)
    [IsHeckeTriple (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)]
    (a : Option (t.rationalBase ht).support) {x : D.extAffineWeylSubgroup}
    (hlen : D.extLength x ≤ D.extLength (D.affineSimpleExt a * x)) :
    D.iwahoriHeckeBasis F p (D.affineSimpleExt a) * D.iwahoriHeckeBasis F p x =
      D.iwahoriHeckeBasis F p (D.affineSimpleExt a * x) := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer F
  let I := D.iwahoriSubgroup F
  let na : D.points F := D.affineSimpleRep F π a
  let nx : D.points F := D.extWeylRep F x
  let D₁ : HeckeCoset (⊤ : Submonoid (D.points F)) I I := HeckeCoset.mk I I ⟨na, trivial⟩
  let D₂ : HeckeCoset (⊤ : Submonoid (D.points F)) I I := HeckeCoset.mk I I ⟨nx, trivial⟩
  let D₃ : HeckeCoset (⊤ : Submonoid (D.points F)) I I :=
    HeckeCoset.mk I I ⟨D.extWeylRep F (D.affineSimpleExt a * x), trivial⟩
  have hD₁ : D.iwahoriHeckeBasis F p (D.affineSimpleExt a) =
      HeckeCosetModule.single (ZMod p) D₁ 1 :=
    D.iwahoriHeckeBasis_eq_single_of_affineWeylProj_eq F p
      (D.affineWeylProj_affineSimpleRep_eq F hπ a)
  rw [hD₁, iwahoriHeckeBasis_def, iwahoriHeckeBasis_def, HeckeCosetModule.mul_def]
  refine HeckeCosetModule.mul_single_single_of_mulMap_eq (ZMod p) D₁ D₂ D₃ ?_ ?_
  · intro q
    rw [HeckeCoset.mulMap_eq_mk, HeckeCoset.eq_iff]
    have h1 : (q.1.out : D.points F) * (D₁.rep : D.points F) ∈
        DoubleCoset.doubleCoset na (I : Set (D.points F)) I := by
      have hrep := D₁.rep_mem
      rw [HeckeCoset.toSet_mk] at hrep
      obtain ⟨u, hu, v, hv, heq⟩ := DoubleCoset.mem_doubleCoset.mp hrep
      refine DoubleCoset.mem_doubleCoset.mpr ⟨(q.1.out : D.points F) * u,
        mul_mem q.1.out.2 hu, v, hv, ?_⟩
      exact (congrArg ((q.1.out : D.points F) * ·) heq).trans (by group)
    have h2 : (q.2.out : D.points F) * (D₂.rep : D.points F) ∈
        DoubleCoset.doubleCoset nx (I : Set (D.points F)) I := by
      have hrep := D₂.rep_mem
      rw [HeckeCoset.toSet_mk] at hrep
      obtain ⟨u, hu, v, hv, heq⟩ := DoubleCoset.mem_doubleCoset.mp hrep
      refine DoubleCoset.mem_doubleCoset.mpr ⟨(q.2.out : D.points F) * u,
        mul_mem q.2.out.2 hu, v, hv, ?_⟩
      exact (congrArg ((q.2.out : D.points F) * ·) heq).trans (by group)
    have hprod : (q.1.out : D.points F) * (D₁.rep : D.points F) *
        ((q.2.out : D.points F) * (D₂.rep : D.points F)) ∈
        DoubleCoset.doubleCoset (D.extWeylRep F (D.affineSimpleExt a * x) : D.points F)
          (I : Set (D.points F)) I := by
      rw [← D.doubleCoset_affineSimpleRep_mul_eq F hπ a hlen]
      exact ⟨_, h1, _, h2, rfl⟩
    exact DoubleCoset.doubleCoset_eq_of_mem hprod
  · have hD₃_eq :
        HeckeCoset.mk (Δ := (⊤ : Submonoid (D.points F))) I I ⟨na * nx, trivial⟩ = D₃ := by
      rw [HeckeCoset.eq_iff]
      apply DoubleCoset.doubleCoset_eq_of_mem
      rw [← D.doubleCoset_affineSimpleRep_mul_eq F hπ a hlen]
      exact ⟨na, DoubleCoset.mem_doubleCoset_self _ _ _,
        nx, DoubleCoset.mem_doubleCoset_self _ _ _, rfl⟩
    have hcongr := multiplicity_eq_of_mk_eq
      (h₁ := D₁.mk_rep) (h₂ := D₂.mk_rep) (hd := D₃.mk_rep.trans hD₃_eq.symm)
    rw [hcongr]
    exact D.multiplicity_affineSimpleRep_le_one F hπ a hlen

private theorem natCard_residueField_cast_eq_zero (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ) [hp : Fact p.Prime]
    [CharP 𝓀[F] p] :
    ((Nat.card 𝓀[F] : ℕ) : ZMod p) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  have hord : addOrderOf (1 : 𝓀[F]) = p := by
    have hdvd : addOrderOf (1 : 𝓀[F]) ∣ p := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, mul_one, CharP.cast_eq_zero]
    rcases hp.out.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · exfalso
      have h0 : (1 : 𝓀[F]) = 0 := by
        simpa [h1] using addOrderOf_nsmul_eq_zero (1 : 𝓀[F])
      exact one_ne_zero h0
    · exact hp_eq
  rw [← hord]
  exact addOrderOf_dvd_natCard (1 : 𝓀[F])

/-- **Quadratic relation in characteristic `p`**: `T_{s_a} * T_{s_a} = -T_{s_a}` in
`𝕋 ⊤ I (ZMod p)`. -/
theorem iwahoriHeckeBasis_simple_mul_self (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] [CharP 𝓀[F] p]
    [IsHeckeTriple (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)]
    (a : Option (t.rationalBase ht).support) :
    D.iwahoriHeckeBasis F p (D.affineSimpleExt a) * D.iwahoriHeckeBasis F p (D.affineSimpleExt a) =
      -D.iwahoriHeckeBasis F p (D.affineSimpleExt a) := by
  classical
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer F
  let I := D.iwahoriSubgroup F
  let na : D.points F := D.affineSimpleRep F π a
  let D_a : HeckeCoset (⊤ : Submonoid (D.points F)) I I := HeckeCoset.mk I I ⟨na, trivial⟩
  let D_1 : HeckeCoset (⊤ : Submonoid (D.points F)) I I := 1
  have hD_a_ne : D_a ≠ D_1 := by
    intro heq
    have h1 : HeckeCoset.mk (Δ := (⊤ : Submonoid (D.points F))) I I
        ⟨D.extWeylRep F (D.affineSimpleExt a), trivial⟩ =
      HeckeCoset.mk I I ⟨D.extWeylRep F 1, trivial⟩ := by
      rw [← D.heckeCoset_iwahori_eq_of_affineWeylProj_eq F
          (D.affineWeylProj_affineSimpleRep_eq F hπ a),
        ← D.heckeCoset_iwahori_eq_of_affineWeylProj_eq F (n := 1) (map_one _)]
      exact heq
    exact D.affineSimpleExt_ne_one a (D.heckeCoset_iwahori_injective F h1)
  have hzero : ∀ A : HeckeCoset (⊤ : Submonoid (D.points F)) I I, A ≠ D_1 → A ≠ D_a →
      DoubleCoset.multiplicity I I I D_a.rep.1 D_a.rep.1 A.rep.1 = 0 := by
    intro A hA1 hAa
    by_contra hne
    have hmem := (HeckeCoset.mem_image_mulMap_iff D_a.rep D_a.rep A).mpr hne
    obtain ⟨q, -, hq⟩ := Finset.mem_image.mp hmem
    have hrep_in :
        (D_a.rep : D.points F) ∈ DoubleCoset.doubleCoset na (I : Set (D.points F)) I := by
      simpa [D_a, HeckeCoset.toSet_mk] using D_a.rep_mem
    have hmul_in : ∀ r : DoubleCoset.DecompQuotient I I D_a.rep.1,
        (r.out : D.points F) * (D_a.rep : D.points F) ∈
          DoubleCoset.doubleCoset na (I : Set (D.points F)) I := by
      intro r
      obtain ⟨u, hu, v, hv, heq⟩ := DoubleCoset.mem_doubleCoset.mp hrep_in
      refine DoubleCoset.mem_doubleCoset.mpr ⟨(r.out : D.points F) * u,
        mul_mem r.out.2 hu, v, hv, ?_⟩
      exact (congrArg ((r.out : D.points F) * ·) heq).trans (by group)
    have hprod_in : (q.1.out : D.points F) * (D_a.rep : D.points F) *
        ((q.2.out : D.points F) * (D_a.rep : D.points F)) ∈
        (I : Set (D.points F)) ∪ DoubleCoset.doubleCoset na (I : Set (D.points F)) I := by
      rw [← D.doubleCoset_affineSimpleRep_mul_self F hπ a]
      exact ⟨_, hmul_in q.1, _, hmul_in q.2, rfl⟩
    rw [HeckeCoset.mulMap_eq_mk] at hq
    rcases hprod_in with hI | hna
    · apply hA1
      rw [← hq]
      change HeckeCoset.mk I I _ = HeckeCoset.mk I I ⟨1, trivial⟩
      rw [HeckeCoset.eq_iff]
      apply DoubleCoset.doubleCoset_eq_of_mem
      exact DoubleCoset.mem_doubleCoset.mpr ⟨_, hI, 1, one_mem _, by rw [mul_one, mul_one]⟩
    · apply hAa
      rw [← hq]
      rw [HeckeCoset.eq_iff]
      exact DoubleCoset.doubleCoset_eq_of_mem hna
  let c₀ : ℕ := DoubleCoset.multiplicity I I I D_a.rep.1 D_a.rep.1 D_1.rep.1
  let c₁ : ℕ := DoubleCoset.multiplicity I I I D_a.rep.1 D_a.rep.1 D_a.rep.1
  have hformula : ∀ (R : Type) [Semiring R],
      HeckeCosetModule.single R D_a 1 * HeckeCosetModule.single R D_a 1 =
        (c₀ : R) • (1 : 𝕋 (⊤ : Submonoid (D.points F)) I R) +
          (c₁ : R) • HeckeCosetModule.single R D_a 1 := by
    intro R _
    ext A
    rw [HeckeCosetModule.single_mul_single, one_smul, one_smul,
      HeckeCosetModule.structureConstants_apply, HeckeCosetModule.add_apply,
      HeckeCosetModule.smul_apply, HeckeCosetModule.smul_apply, HeckeCosetModule.one_def,
      HeckeCosetModule.single_apply, HeckeCosetModule.single_apply]
    by_cases hA1 : A = D_1
    · subst hA1
      simp only [D_1, ↓reduceIte, hD_a_ne, mul_one, mul_zero, add_zero, c₀]
    · by_cases hAa : A = D_a
      · subst hAa
        have hne1 : (1 : HeckeCoset (⊤ : Submonoid (D.points F)) I I) ≠ D_a := Ne.symm hD_a_ne
        simp only [hne1, ↓reduceIte, mul_zero, mul_one, zero_add, c₁]
      · have hne1 : (1 : HeckeCoset (⊤ : Submonoid (D.points F)) I I) ≠ A := Ne.symm hA1
        have hnea : D_a ≠ A := Ne.symm hAa
        simp only [hne1, hnea, ↓reduceIte, mul_zero, add_zero]
        rw [hzero A hA1 hAa, Nat.cast_zero]
  have hc₀ : c₀ = Nat.card 𝓀[F] := by
    have hcongr : c₀ = DoubleCoset.multiplicity I I I na na 1 :=
      multiplicity_eq_of_mk_eq D_a.mk_rep D_a.mk_rep D_1.mk_rep
    rw [hcongr, DoubleCoset.multiplicity_eq_card_filter]
    have hsq : na * na ∈ I := D.affineSimpleRep_mul_self_mem_iwahoriSubgroup F hπ a
    have hall : ∀ i : DoubleCoset.DecompQuotient I I na,
        ((i.out : D.points F) * na)⁻¹ * 1 ∈
          DoubleCoset.doubleCoset na (I : Set (D.points F)) I := by
      intro i
      refine DoubleCoset.mem_doubleCoset.mpr
        ⟨(na * na)⁻¹, inv_mem hsq, (i.out : D.points F)⁻¹, inv_mem i.out.2, ?_⟩
      group
    have heq_univ : Nat.card {i : DoubleCoset.DecompQuotient I I na |
        ((i.out : D.points F) * na)⁻¹ * 1 ∈
          DoubleCoset.doubleCoset na (I : Set (D.points F)) I} =
        Nat.card (DoubleCoset.DecompQuotient I I na) :=
      Nat.card_congr (Equiv.subtypeUnivEquiv hall)
    rw [heq_univ]
    exact D.natCard_decompQuotient_affineSimpleRep F hπ a
  have hdeg_Da : D_a.degree = Nat.card 𝓀[F] := by
    rw [HeckeCoset.degree_mk]
    exact D.natCard_decompQuotient_affineSimpleRep F hπ a
  have hc₁ : c₁ + 1 = Nat.card 𝓀[F] := by
    have hnat := congrArg (LeftCosetModule.deg (⊤ : Submonoid (D.points F)) I ℕ) (hformula ℕ)
    rw [HeckeCosetModule.one_def, HeckeCosetModule.smul_single_one,
      HeckeCosetModule.smul_single_one, map_mul, map_add, LeftCosetModule.deg_single,
      LeftCosetModule.deg_single, LeftCosetModule.deg_single, HeckeCoset.degree_one,
      hdeg_Da, hc₀] at hnat
    simp only [smul_eq_mul, mul_one, one_mul] at hnat
    have hq_pos : 0 < Nat.card 𝓀[F] := Nat.card_pos
    have hnat' : Nat.card 𝓀[F] * Nat.card 𝓀[F] = (c₁ + 1) * Nat.card 𝓀[F] := by
      linarith
    exact (Nat.mul_right_cancel hq_pos hnat').symm
  have hD_a_eq : D.iwahoriHeckeBasis F p (D.affineSimpleExt a) =
      HeckeCosetModule.single (ZMod p) D_a 1 :=
    D.iwahoriHeckeBasis_eq_single_of_affineWeylProj_eq F p
      (D.affineWeylProj_affineSimpleRep_eq F hπ a)
  rw [hD_a_eq, hformula (ZMod p)]
  have hq0 : ((Nat.card 𝓀[F] : ℕ) : ZMod p) = 0 := natCard_residueField_cast_eq_zero F p
  have hc₀_z : (c₀ : ZMod p) = 0 := by rw [hc₀, hq0]
  have hc₁_z : (c₁ : ZMod p) = -1 := by
    have hadd : (c₁ : ZMod p) + 1 = 0 := by
      have := congrArg (Nat.cast (R := ZMod p)) hc₁
      simpa only [Nat.cast_add, Nat.cast_one, hq0] using this
    exact eq_neg_of_add_eq_zero_left hadd
  rw [hc₀_z, hc₁_z, zero_smul, zero_add, neg_one_smul]

/-- Right multiplication by a length-`0` element `ω ∈ Ω_D`: `T_x * T_ω = T_{x ω}`. -/
theorem iwahoriHeckeBasis_mul_alcoveStab_right (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ)
    [IsHeckeTriple (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)]
    (x : D.extAffineWeylSubgroup) (ω : D.alcoveStabSubgroup) :
    D.iwahoriHeckeBasis F p x *
        D.iwahoriHeckeBasis F p ⟨ω.1, D.alcoveStabSubgroup_le_extAffineWeylSubgroup ω.2⟩ =
      D.iwahoriHeckeBasis F p
        (x * ⟨ω.1, D.alcoveStabSubgroup_le_extAffineWeylSubgroup ω.2⟩) := by
  let I := D.iwahoriSubgroup F
  let ωx : D.extAffineWeylSubgroup :=
    ⟨ω.1, D.alcoveStabSubgroup_le_extAffineWeylSubgroup ω.2⟩
  have hnorm :
      (D.extWeylRep F ωx : D.points F) ∈ Subgroup.normalizer (I : Set (D.points F)) := by
    have hmem : (D.affineWeylProj F (D.extWeylRep F ωx)).1 ∈ D.alcoveStabSubgroup := by
      rw [D.affineWeylProj_extWeylRep]; exact ω.2
    exact D.mem_normalizer_iwahoriSubgroup_of_mem_alcoveStabSubgroup F hmem
  rw [iwahoriHeckeBasis_def, iwahoriHeckeBasis_def,
    HeckeCosetModule.single_mul_single_of_mem_normalizer_right
      (Δ := (⊤ : Submonoid (D.points F)))
      (y := ⟨D.extWeylRep F ωx, trivial⟩) (ZMod p) hnorm]
  have hprod : D.affineWeylProj F (D.extWeylRep F x * D.extWeylRep F ωx) = x * ωx := by
    rw [map_mul, D.affineWeylProj_extWeylRep, D.affineWeylProj_extWeylRep]
  exact (D.iwahoriHeckeBasis_eq_single_of_affineWeylProj_eq F p hprod).symm

/-- Left multiplication by a length-`0` element `ω ∈ Ω_D`: `T_ω * T_x = T_{ω x}`. -/
theorem iwahoriHeckeBasis_alcoveStab_mul_left (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ)
    [IsHeckeTriple (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)]
    (ω : D.alcoveStabSubgroup) (x : D.extAffineWeylSubgroup) :
    D.iwahoriHeckeBasis F p ⟨ω.1, D.alcoveStabSubgroup_le_extAffineWeylSubgroup ω.2⟩ *
        D.iwahoriHeckeBasis F p x =
      D.iwahoriHeckeBasis F p
        (⟨ω.1, D.alcoveStabSubgroup_le_extAffineWeylSubgroup ω.2⟩ * x) := by
  let I := D.iwahoriSubgroup F
  let ωx : D.extAffineWeylSubgroup :=
    ⟨ω.1, D.alcoveStabSubgroup_le_extAffineWeylSubgroup ω.2⟩
  have hnorm :
      (D.extWeylRep F ωx : D.points F) ∈ Subgroup.normalizer (I : Set (D.points F)) := by
    have hmem : (D.affineWeylProj F (D.extWeylRep F ωx)).1 ∈ D.alcoveStabSubgroup := by
      rw [D.affineWeylProj_extWeylRep]; exact ω.2
    exact D.mem_normalizer_iwahoriSubgroup_of_mem_alcoveStabSubgroup F hmem
  rw [iwahoriHeckeBasis_def, iwahoriHeckeBasis_def,
    HeckeCosetModule.single_mul_single_of_mem_normalizer
      (Δ := (⊤ : Submonoid (D.points F)))
      (x := ⟨D.extWeylRep F ωx, trivial⟩) (ZMod p) hnorm]
  have hprod : D.affineWeylProj F (D.extWeylRep F ωx * D.extWeylRep F x) = ωx * x := by
    rw [map_mul, D.affineWeylProj_extWeylRep, D.affineWeylProj_extWeylRep]
  exact (D.iwahoriHeckeBasis_eq_single_of_affineWeylProj_eq F p hprod).symm

end IwahoriMatsumoto

/-! ### Part 3: Zero-Hecke Algebra Lift and Extended Demazure Basis -/

section ZeroHeckeLift

private theorem prod_map_neg_iwahoriHeckeBasis_of_isReduced (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ)
    [IsHeckeTriple (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)]
    {ω : List (Option (t.rationalBase ht).support)}
    (hω : (affineCoxeterSystemD t ht).IsReduced ω) :
    (ω.map fun a => -D.iwahoriHeckeBasis F p (D.affineSimpleExt a)).prod =
      (-1 : ZMod p) ^ ω.length •
        D.iwahoriHeckeBasis F p
          ⟨((affineCoxeterSystemD t ht).wordProd ω).1,
            D.affineWeylGroup_le_extAffineWeylSubgroup
              ((affineCoxeterSystemD t ht).wordProd ω).2⟩ := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let cs := affineCoxeterSystemD t ht
  induction ω with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, one_smul,
      CoxeterSystem.wordProd_nil]
    exact (D.iwahoriHeckeBasis_one F p).symm
  | cons a tl ih =>
    have htl : cs.IsReduced tl := by
      rw [CoxeterSystem.IsReduced] at hω ⊢
      change cs.length (cs.wordProd (a :: tl)) = (a :: tl).length at hω
      have h1 := cs.length_simple_mul (cs.wordProd tl) a
      have h2 := cs.length_wordProd_le tl
      rw [CoxeterSystem.wordProd_cons, List.length_cons] at hω
      rcases h1 with h1 | h1 <;> omega
    have hprod_eq : D.affineSimpleExt a *
        ⟨(cs.wordProd tl).1, D.affineWeylGroup_le_extAffineWeylSubgroup (cs.wordProd tl).2⟩ =
        ⟨(cs.wordProd (a :: tl)).1,
          D.affineWeylGroup_le_extAffineWeylSubgroup (cs.wordProd (a :: tl)).2⟩ := by
      apply D.extAffineWeylEquiv.injective
      rw [map_mul, D.extAffineWeylEquiv_affineSimpleExt,
        D.extAffineWeylEquiv_inl_of_mem_affineWeylGroup,
        D.extAffineWeylEquiv_inl_of_mem_affineWeylGroup, ← map_mul,
        CoxeterSystem.wordProd_cons]
      congr 1
      have hs : cs.simple a =
          affineSimpleRefl (t.rationalRootSystem ht) (t.rationalBase ht) a :=
        affineCoxeterSystem_simple _ _ a
      rw [hs]
    have hle : D.extLength
        ⟨(cs.wordProd tl).1, D.affineWeylGroup_le_extAffineWeylSubgroup (cs.wordProd tl).2⟩ ≤
        D.extLength (D.affineSimpleExt a *
          ⟨(cs.wordProd tl).1,
            D.affineWeylGroup_le_extAffineWeylSubgroup (cs.wordProd tl).2⟩) := by
      rw [hprod_eq, D.extLength_def, D.extLength_def, extendedLength_def, extendedLength_def,
        D.extAffineWeylEquiv_inl_of_mem_affineWeylGroup,
        D.extAffineWeylEquiv_inl_of_mem_affineWeylGroup]
      change cs.length (cs.wordProd tl) ≤ cs.length (cs.wordProd (a :: tl))
      rw [htl.eq, hω.eq, List.length_cons]
      omega
    have hmul := D.iwahoriHeckeBasis_simple_mul_eq F p a hle
    rw [List.map_cons, List.prod_cons, ih htl, neg_mul, mul_smul_comm, hmul, hprod_eq,
      List.length_cons, pow_succ', neg_one_mul, neg_smul]

private theorem iwahoriZeroHecke_hidem (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] [CharP 𝓀[F] p]
    [IsHeckeTriple (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)]
    (a : Option (t.rationalBase ht).support) :
    (-D.iwahoriHeckeBasis F p (D.affineSimpleExt a)) *
        (-D.iwahoriHeckeBasis F p (D.affineSimpleExt a)) =
      -D.iwahoriHeckeBasis F p (D.affineSimpleExt a) := by
  rw [neg_mul_neg, D.iwahoriHeckeBasis_simple_mul_self F p a]

private theorem iwahoriZeroHecke_hbraid (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ)
    [IsHeckeTriple (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)]
    (a b : Option (t.rationalBase ht).support) :
    ((CoxeterSystem.braidWord (affineCoxeterMatrixD t ht) a b).map
        fun i => -D.iwahoriHeckeBasis F p (D.affineSimpleExt i)).prod =
      ((CoxeterSystem.braidWord (affineCoxeterMatrixD t ht) b a).map
        fun i => -D.iwahoriHeckeBasis F p (D.affineSimpleExt i)).prod := by
  let cs := affineCoxeterSystemD t ht
  rw [D.prod_map_neg_iwahoriHeckeBasis_of_isReduced F p (cs.isReduced_braidWord a b),
    D.prod_map_neg_iwahoriHeckeBasis_of_isReduced F p (cs.isReduced_braidWord b a)]
  have hlen : (CoxeterSystem.braidWord (affineCoxeterMatrixD t ht) a b).length =
      (CoxeterSystem.braidWord (affineCoxeterMatrixD t ht) b a).length := by
    simp only [CoxeterSystem.braidWord, CoxeterSystem.length_alternatingWord,
      (affineCoxeterMatrixD t ht).symmetric a b]
  have hwp : cs.wordProd (CoxeterSystem.braidWord (affineCoxeterMatrixD t ht) a b) =
      cs.wordProd (CoxeterSystem.braidWord (affineCoxeterMatrixD t ht) b a) :=
    cs.wordProd_braidWord_eq a b
  rw [hlen, hwp]

/-- `ZMod p`-algebra homomorphism from the affine `0`-Hecke algebra into the mod-`p`
Iwahori–Hecke algebra sending `barPiW cs u ↦ T_u` and `piW cs u ↦ ∑_{v ≤ u} T_v`. -/
noncomputable def iwahoriZeroHeckeHom (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] [CharP 𝓀[F] p]
    [IsHeckeTriple (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)] :
    PaperLib.ZeroHeckeAlgebra (affineCoxeterMatrixD t ht) (ZMod p) →ₐ[ZMod p]
      𝕋 (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (ZMod p) :=
  (PaperLib.ZeroHeckeAlgebra.lift (affineCoxeterMatrixD t ht)
      (fun a => -D.iwahoriHeckeBasis F p (D.affineSimpleExt a))
      (D.iwahoriZeroHecke_hidem F p) (D.iwahoriZeroHecke_hbraid F p)).comp
    (PaperLib.ZeroHeckeAlgebra.complementEquiv (affineCoxeterMatrixD t ht) (ZMod p)).toAlgHom

theorem iwahoriZeroHeckeHom_barPi (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] [CharP 𝓀[F] p]
    [IsHeckeTriple (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)]
    (a : Option (t.rationalBase ht).support) :
    D.iwahoriZeroHeckeHom F p
        (PaperLib.ZeroHeckeAlgebra.barPi (affineCoxeterMatrixD t ht) a) =
      D.iwahoriHeckeBasis F p (D.affineSimpleExt a) := by
  simp only [iwahoriZeroHeckeHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    PaperLib.ZeroHeckeAlgebra.complementEquiv_barPi, map_neg,
    PaperLib.ZeroHeckeAlgebra.lift_pi, neg_neg]

theorem iwahoriZeroHeckeHom_barPiW (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] [CharP 𝓀[F] p]
    [IsHeckeTriple (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)]
    (u : (t.rationalRootSystem ht).affineWeylGroup) :
    D.iwahoriZeroHeckeHom F p
        (PaperLib.ZeroHeckeAlgebra.barPiW (affineCoxeterSystemD t ht) u) =
      D.iwahoriHeckeBasis F p ⟨u.1, D.affineWeylGroup_le_extAffineWeylSubgroup u.2⟩ := by
  let cs := affineCoxeterSystemD t ht
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced u
  rw [PaperLib.ZeroHeckeAlgebra.barPiW_wordProd cs hω, map_list_prod, List.map_map]
  have hfn : (D.iwahoriZeroHeckeHom F p ∘
      PaperLib.ZeroHeckeAlgebra.barPi (affineCoxeterMatrixD t ht) (R := ZMod p)) =
      fun a => D.iwahoriHeckeBasis F p (D.affineSimpleExt a) :=
    funext (D.iwahoriZeroHeckeHom_barPi F p)
  rw [hfn]
  have hneg : (ω.map fun a => -D.iwahoriHeckeBasis F p (D.affineSimpleExt a)).prod =
      (-1 : ZMod p) ^ ω.length •
        (ω.map fun a => D.iwahoriHeckeBasis F p (D.affineSimpleExt a)).prod := by
    clear hω
    induction ω with
    | nil => simp
    | cons a tl ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih, List.length_cons,
        pow_succ', neg_one_mul, neg_mul, mul_smul_comm, neg_smul]
  have hred := D.prod_map_neg_iwahoriHeckeBasis_of_isReduced F p hω
  rw [hneg] at hred
  have hmul := congrArg (fun z => (-1 : ZMod p) ^ ω.length • z) hred
  simpa only [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
    using hmul

theorem iwahoriZeroHeckeHom_piW (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] [CharP 𝓀[F] p]
    [IsHeckeTriple (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)]
    (u : (t.rationalRootSystem ht).affineWeylGroup) :
    D.iwahoriZeroHeckeHom F p (PaperLib.ZeroHeckeAlgebra.piW (affineCoxeterSystemD t ht) u) =
      ∑ v ∈ PaperLib.CoxeterSystem.bruhatIicFinset (affineCoxeterSystemD t ht) u,
        D.iwahoriHeckeBasis F p ⟨v.1, D.affineWeylGroup_le_extAffineWeylSubgroup v.2⟩ := by
  rw [PaperLib.ZeroHeckeAlgebra.piW_eq_sum_bruhatIic_barPiW, map_sum]
  exact Finset.sum_congr rfl fun v _ => D.iwahoriZeroHeckeHom_barPiW F p v

private theorem iwahoriHeckeBasis_alcoveStab_mul_zeroHecke (F : Type u) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime]
    [CharP 𝓀[F] p]
    [IsHeckeTriple (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)]
    (ω : D.alcoveStabSubgroup) (u : (t.rationalRootSystem ht).affineWeylGroup) :
    D.iwahoriHeckeBasis F p ⟨ω.1, D.alcoveStabSubgroup_le_extAffineWeylSubgroup ω.2⟩ *
        D.iwahoriZeroHeckeHom F p
          (PaperLib.ZeroHeckeAlgebra.piW (affineCoxeterSystemD t ht) u) =
      D.iwahoriZeroHeckeHom F p
        (PaperLib.ZeroHeckeAlgebra.piW (affineCoxeterSystemD t ht)
          (diagramAutHom (affineCoxeterSystemD t ht) D.alcoveStabToPerm
            D.isDiagramAutomorphism_alcoveStabToPerm ω u)) *
        D.iwahoriHeckeBasis F p ⟨ω.1, D.alcoveStabSubgroup_le_extAffineWeylSubgroup ω.2⟩ := by
  let cs := affineCoxeterSystemD t ht
  let α := D.alcoveStabToPerm
  let hα := D.isDiagramAutomorphism_alcoveStabToPerm
  rw [D.iwahoriZeroHeckeHom_piW F p u, D.iwahoriZeroHeckeHom_piW F p, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_bij (fun v _ => diagramAutHom cs α hα ω v) ?_ ?_ ?_ ?_
  · intro v hv
    rw [PaperLib.CoxeterSystem.mem_bruhatIicFinset] at hv ⊢
    exact (bruhatLE_diagramAutHom_iff cs α hα ω).mpr hv
  · intro v₁ _ v₂ _ h
    exact (diagramAutHom cs α hα ω).injective h
  · intro w hw
    refine ⟨diagramAutHom cs α hα ω⁻¹ w, ?_, ?_⟩
    · rw [PaperLib.CoxeterSystem.mem_bruhatIicFinset] at hw ⊢
      have h1 := (bruhatLE_diagramAutHom_iff cs α hα ω⁻¹).mpr hw
      have h2 : diagramAutHom cs α hα ω⁻¹ (diagramAutHom cs α hα ω u) = u := by
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
      rwa [h2] at h1
    · rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  · intro v _
    rw [D.iwahoriHeckeBasis_alcoveStab_mul_left F p ω,
      D.iwahoriHeckeBasis_mul_alcoveStab_right F p _ ω]
    congr 1
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul]
    dsimp only [cs, α, hα]
    rw [D.diagramAutHom_alcoveStab_coe]
    group

private noncomputable def extBruhatSliceEmb (x : D.extAffineWeylSubgroup) :
    (t.rationalRootSystem ht).affineWeylGroup ↪ D.extAffineWeylSubgroup where
  toFun v := D.extAffineWeylEquiv.symm ⟨v, (D.extAffineWeylEquiv x).right⟩
  inj' v₁ v₂ h := by
    have h' := congrArg SemidirectProduct.left (D.extAffineWeylEquiv.symm.injective h)
    exact h'

/-- Finite lower Bruhat interval `{y ∈ W_D | y ≤_ext x}` in `D.extAffineWeylSubgroup`. -/
noncomputable def extBruhatIicFinset (x : D.extAffineWeylSubgroup) :
    Finset D.extAffineWeylSubgroup :=
  (PaperLib.CoxeterSystem.bruhatIicFinset (affineCoxeterSystemD t ht)
    (D.extAffineWeylEquiv x).left).map (D.extBruhatSliceEmb x)

@[simp]
theorem mem_extBruhatIicFinset {x y : D.extAffineWeylSubgroup} :
    y ∈ D.extBruhatIicFinset x ↔ D.ExtBruhatLE y x := by
  rw [extBruhatIicFinset, Finset.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    change D.ExtBruhatLE (D.extAffineWeylEquiv.symm ⟨v, (D.extAffineWeylEquiv x).right⟩) x
    rw [D.extBruhatLE_iff, extendedBruhatLE_iff, MulEquiv.apply_symm_apply]
    exact ⟨rfl, (PaperLib.CoxeterSystem.mem_bruhatIicFinset (affineCoxeterSystemD t ht)).mp hv⟩
  · intro hy
    rw [D.extBruhatLE_iff, extendedBruhatLE_iff] at hy
    refine ⟨(D.extAffineWeylEquiv y).left,
      (PaperLib.CoxeterSystem.mem_bruhatIicFinset (affineCoxeterSystemD t ht)).mpr hy.2, ?_⟩
    change D.extAffineWeylEquiv.symm ⟨(D.extAffineWeylEquiv y).left,
      (D.extAffineWeylEquiv x).right⟩ = y
    apply D.extAffineWeylEquiv.injective
    rw [MulEquiv.apply_symm_apply]
    exact SemidirectProduct.ext rfl hy.1.symm

/-- Extended Demazure basis element `D_x = ∑_{y ≤_ext x} T_y ∈ 𝕋 ⊤ I (ZMod p)`. -/
noncomputable def iwahoriDemazureBasis (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ) (x : D.extAffineWeylSubgroup) :
    𝕋 (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (ZMod p) :=
  ∑ y ∈ D.extBruhatIicFinset x, D.iwahoriHeckeBasis F p y

theorem iwahoriDemazureBasis_def (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ) (x : D.extAffineWeylSubgroup) :
    D.iwahoriDemazureBasis F p x =
      ∑ y ∈ D.extBruhatIicFinset x, D.iwahoriHeckeBasis F p y := (rfl)

theorem iwahoriDemazureBasis_eq_zeroHecke_mul (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] [CharP 𝓀[F] p]
    [IsHeckeTriple (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)]
    (x : D.extAffineWeylSubgroup) :
    D.iwahoriDemazureBasis F p x =
      D.iwahoriZeroHeckeHom F p
        (PaperLib.ZeroHeckeAlgebra.piW (affineCoxeterSystemD t ht)
          (D.extAffineWeylEquiv x).left) *
      D.iwahoriHeckeBasis F p
        ⟨(D.extAffineWeylEquiv x).right.1,
          D.alcoveStabSubgroup_le_extAffineWeylSubgroup (D.extAffineWeylEquiv x).right.2⟩ := by
  rw [iwahoriDemazureBasis_def, extBruhatIicFinset, Finset.sum_map, D.iwahoriZeroHeckeHom_piW F p,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [D.iwahoriHeckeBasis_mul_alcoveStab_right F p _ (D.extAffineWeylEquiv x).right]
  congr 1
  change D.extAffineWeylEquiv.symm ⟨v, (D.extAffineWeylEquiv x).right⟩ = _
  apply Subtype.ext
  rw [D.coe_extAffineWeylEquiv_symm, Subgroup.coe_mul]

/-- **Extended Demazure multiplication law in `𝕋 ⊤ I (ZMod p)`**:
`D_x * D_y = D_{x ⋆ y}`. -/
theorem iwahoriDemazureBasis_mul (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] [CharP 𝓀[F] p]
    [IsHeckeTriple (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)]
    (x y : D.extAffineWeylSubgroup) :
    D.iwahoriDemazureBasis F p x * D.iwahoriDemazureBasis F p y =
      D.iwahoriDemazureBasis F p (D.extDemazureMul x y) := by
  let cs := affineCoxeterSystemD t ht
  let α := D.alcoveStabToPerm
  let hα := D.isDiagramAutomorphism_alcoveStabToPerm
  let px := D.extAffineWeylEquiv x
  let py := D.extAffineWeylEquiv y
  rw [D.iwahoriDemazureBasis_eq_zeroHecke_mul F p x,
    D.iwahoriDemazureBasis_eq_zeroHecke_mul F p y,
    D.iwahoriDemazureBasis_eq_zeroHecke_mul F p (D.extDemazureMul x y)]
  calc
    (D.iwahoriZeroHeckeHom F p (PaperLib.ZeroHeckeAlgebra.piW cs px.left) *
        D.iwahoriHeckeBasis F p ⟨px.right.1,
          D.alcoveStabSubgroup_le_extAffineWeylSubgroup px.right.2⟩) *
      (D.iwahoriZeroHeckeHom F p (PaperLib.ZeroHeckeAlgebra.piW cs py.left) *
        D.iwahoriHeckeBasis F p ⟨py.right.1,
          D.alcoveStabSubgroup_le_extAffineWeylSubgroup py.right.2⟩)
      = D.iwahoriZeroHeckeHom F p (PaperLib.ZeroHeckeAlgebra.piW cs px.left) *
        (D.iwahoriHeckeBasis F p ⟨px.right.1,
            D.alcoveStabSubgroup_le_extAffineWeylSubgroup px.right.2⟩ *
          D.iwahoriZeroHeckeHom F p (PaperLib.ZeroHeckeAlgebra.piW cs py.left)) *
        D.iwahoriHeckeBasis F p ⟨py.right.1,
          D.alcoveStabSubgroup_le_extAffineWeylSubgroup py.right.2⟩ := by
        simp only [mul_assoc]
    _ = (D.iwahoriZeroHeckeHom F p (PaperLib.ZeroHeckeAlgebra.piW cs px.left) *
          D.iwahoriZeroHeckeHom F p
            (PaperLib.ZeroHeckeAlgebra.piW cs (diagramAutHom cs α hα px.right py.left))) *
        (D.iwahoriHeckeBasis F p ⟨px.right.1,
            D.alcoveStabSubgroup_le_extAffineWeylSubgroup px.right.2⟩ *
          D.iwahoriHeckeBasis F p ⟨py.right.1,
            D.alcoveStabSubgroup_le_extAffineWeylSubgroup py.right.2⟩) := by
        rw [D.iwahoriHeckeBasis_alcoveStab_mul_zeroHecke F p px.right py.left]
        simp only [mul_assoc]
        rfl
    _ = D.iwahoriZeroHeckeHom F p
          (PaperLib.ZeroHeckeAlgebra.piW cs
            (cs.demazureMul px.left (diagramAutHom cs α hα px.right py.left))) *
        D.iwahoriHeckeBasis F p
          ⟨(px.right * py.right).1,
            D.alcoveStabSubgroup_le_extAffineWeylSubgroup (px.right * py.right).2⟩ := by
        rw [← map_mul, PaperLib.ZeroHeckeAlgebra.piW_mul_piW,
          D.iwahoriHeckeBasis_mul_alcoveStab_right F p _ py.right]
        rfl
    _ = _ := by
        simp only [D.extAffineWeylEquiv_extDemazureMul, extendedDemazureMul_left,
          extendedDemazureMul_right, cs, α, px, py]

end ZeroHeckeLift

end TauCeti.DynkinType.ChevalleyDatum
