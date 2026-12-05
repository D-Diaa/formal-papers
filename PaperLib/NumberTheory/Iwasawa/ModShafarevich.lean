module

public import PaperLib.NumberTheory.Iwasawa.MackeyBrauerCup

import Mathlib.FieldTheory.Normal.Closure
import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Quotient
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Duality.Basic

/-!
# Finite-Level Shafarevich–Tate Groups and Poitou–Tate Annihilation

For a number field $F$, an odd prime $\ell \ne 2$, and finite $S \supseteq S_\ell$, this module
defines the finite-level locally trivial Shafarevich–Tate subgroup
$\Sha^1(\mathcal{O}_{F, S}, (\mathbb{Z} / \ell^n \mathbb{Z})(j))$ and proves unconditionally
from standard Lean axioms that any exponent killing
$H^2_{\mathrm{cont}}(G_{F, S}, (\mathbb{Z} / \ell^n \mathbb{Z})(i))$ kills
$\Sha^1(\mathcal{O}_{F, S}, (\mathbb{Z} / \ell^n \mathbb{Z})(1 - i))$.

## Main declarations
* `Iwasawa.unramifiedOutsideModTateShafarevichStructure`,
  `Iwasawa.unramifiedOutsideModTateShafarevich`,
  `Iwasawa.mem_unramifiedOutsideModTateShafarevich_iff`.
* `Iwasawa.nsmul_sha1_modPadicTateTwist_eq_zero_of_nsmul_h2`.
-/
public section
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti
  TauCeti.ClassFieldTheory TauCeti.ContCohomology
open scoped AdicCompletionExtension IntermediateField NumberField Pointwise Topology
namespace PaperLib.NumberTheory.Iwasawa
universe u

section ModShafarevich
/-- Locally trivial Selmer structure on `ModPadicTateTwist` at all places $v \in S$. -/
@[expose]
def unramifiedOutsideModTateShafarevichStructure (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (j : ℤ) :
    SelmerStructure (unramifiedOutsideGaloisGroup F S)
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n j)
      (fun v : S ↦ Field.absoluteGaloisGroup (v.1.adicCompletion F))
      (fun v : S ↦
        ModPadicTateTwist (continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion F)) n j) where
  groupHom v :=
    (unramifiedOutsideMk F S).comp
      (Field.absoluteGaloisGroup.map (algebraMap F (v.1.adicCompletion F)))
  coeffHom _ :=
    { toFun := fun x ↦ ⟨x.val⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  continuous_coeffHom _ := continuous_of_discreteTopology
  coeffHom_smul v h x := ModPadicTateTwist.ext <| by
    change (((unramifiedOutsideCyclotomicChar ℓ F S hSℓ
      (unramifiedOutsideMk F S
        (Field.absoluteGaloisGroup.map (algebraMap F (v.1.adicCompletion F)) h)) ^ j :
          ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) * x.val =
      (((continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion F) h ^ j : ℤ_[ℓ]ˣ) :
        ℤ_[ℓ]).toZModPow n) * x.val
    rw [unramifiedOutsideCyclotomicChar_mk, localCyclotomicCharacter_map,
      continuousLocalCyclotomicCharacter_apply]
  localCondition _ := ⊥

/-- Every local condition of `unramifiedOutsideModTateShafarevichStructure` is trivial. -/
@[scoped simp]
theorem unramifiedOutsideModTateShafarevichStructure_localCondition (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (j : ℤ) (v : S) :
    (unramifiedOutsideModTateShafarevichStructure ℓ F S hSℓ n j).localCondition v = ⊥ :=
  rfl

/-- Finite-level $S$-ramified Shafarevich–Tate subgroup. -/
@[expose]
def unramifiedOutsideModTateShafarevich (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F]
    [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ)
    (j : ℤ) : AddSubgroup (H1 (unramifiedOutsideGaloisGroup F S)
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n j)) :=
  (unramifiedOutsideModTateShafarevichStructure ℓ F S hSℓ n j).selmerGroup

/-- Membership characterization for `unramifiedOutsideModTateShafarevich`. -/
theorem mem_unramifiedOutsideModTateShafarevich_iff (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (j : ℤ)
    (x : H1 (unramifiedOutsideGaloisGroup F S)
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n j)) :
    x ∈ unramifiedOutsideModTateShafarevich ℓ F S hSℓ n j ↔
      ∀ v : S,
        explicitMap1 (unramifiedOutsideGaloisGroup F S)
          (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n j)
          (Field.absoluteGaloisGroup (v.1.adicCompletion F))
          (ModPadicTateTwist (continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion F)) n j)
          ((unramifiedOutsideMk F S).comp
            (Field.absoluteGaloisGroup.map (algebraMap F (v.1.adicCompletion F))))
          { toFun := fun a ↦ ⟨a.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
          continuous_of_discreteTopology
          (fun h a ↦ ModPadicTateTwist.ext <| by
            change (((unramifiedOutsideCyclotomicChar ℓ F S hSℓ
              (unramifiedOutsideMk F S
                (Field.absoluteGaloisGroup.map (algebraMap F (v.1.adicCompletion F)) h)) ^ j :
                  ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) * a.val =
              (((continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion F) h ^ j : ℤ_[ℓ]ˣ) :
                ℤ_[ℓ]).toZModPow n) * a.val
            rw [unramifiedOutsideCyclotomicChar_mk, localCyclotomicCharacter_map,
              continuousLocalCyclotomicCharacter_apply]) x = 0 := by
  simp only [unramifiedOutsideModTateShafarevich, SelmerStructure.mem_selmerGroup_iff,
    SelmerStructure.localization_eq_explicitMap1]
  rfl
end ModShafarevich

section PoitouTateTransfer
private lemma exists_local_coboundary_of_mem_modSha {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) {n : ℕ} {j : ℤ}
    (c_x : Z1 (unramifiedOutsideGaloisGroup F S)
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n j))
    (hx_sha : (c_x : H1 (unramifiedOutsideGaloisGroup F S) _) ∈
      unramifiedOutsideModTateShafarevich ℓ F S hSℓ n j) (v : S) :
    ∃ a_v : ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n j,
      ∀ h : Field.absoluteGaloisGroup (v.1.adicCompletion F),
        c_x.1 (unramifiedOutsideMk F S
          (Field.absoluteGaloisGroup.map (algebraMap F (v.1.adicCompletion F)) h)) =
          unramifiedOutsideMk F S
            (Field.absoluteGaloisGroup.map (algebraMap F (v.1.adicCompletion F)) h) • a_v -
            a_v := by
  have hv0 := (mem_unramifiedOutsideModTateShafarevich_iff ℓ F S hSℓ n j _).mp hx_sha v
  rw [explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hv0
  obtain ⟨a_loc, ha_loc⟩ := hv0
  refine ⟨⟨a_loc.val⟩, fun h ↦ ModPadicTateTwist.ext ?_⟩
  have hh := congrArg ModPadicTateTwist.val (ha_loc h)
  rw [cocyclesMap1_apply] at hh
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hh
  have hh' : (c_x.1 (unramifiedOutsideMk F S
      (Field.absoluteGaloisGroup.map (algebraMap F (v.1.adicCompletion F)) h))).val =
      (h • a_loc - a_loc).val := hh.symm
  rw [hh', ModPadicTateTwist.val_sub, ModPadicTateTwist.val_sub,
    ModPadicTateTwist.val_smul, ModPadicTateTwist.val_smul]
  dsimp only
  rw [unramifiedOutsideCyclotomicChar_mk, localCyclotomicCharacter_map,
    continuousLocalCyclotomicCharacter_apply]

private theorem exists_coindQuotient_local_lifts_of_modSha {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) {n : ℕ} {j : ℤ}
    (W : Subgroup (unramifiedOutsideGaloisGroup F S))
    (hW_actA : ∀ (w : W) (a : ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n j),
      (w : unramifiedOutsideGaloisGroup F S) • a = a)
    (c_x : Z1 (unramifiedOutsideGaloisGroup F S)
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n j))
    (hcx_W : ∀ w : W, c_x.1 w = 0)
    (hx_sha : (c_x : H1 (unramifiedOutsideGaloisGroup F S) _) ∈
      unramifiedOutsideModTateShafarevich ℓ F S hSℓ n j) :
    ∃ (c_glob : H0 (unramifiedOutsideGaloisGroup F S)
        (CoindQuotient (unramifiedOutsideGaloisGroup F S) W
          (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n j))),
      (coindShortExact (unramifiedOutsideGaloisGroup F S) W
        (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n j)).explicitDelta0
          c_glob = (c_x : H1 (unramifiedOutsideGaloisGroup F S) _) ∧
      ∃ (τ_std : ∀ v : S, SeparableClosure F →ₐ[F] SeparableClosure (v.1.adicCompletion F))
        (b_v : ∀ v : S, H0 (localOutsideRange S (τ_std v))
          (DiscreteCoind (unramifiedOutsideGaloisGroup F S) W
            (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n j))),
        ∀ v : S, (coindShortExact (unramifiedOutsideGaloisGroup F S) W
          (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n j)).proj (b_v v).1 =
            c_glob.1 := by
  let G := unramifiedOutsideGaloisGroup F S
  let A := ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n j
  let ses := coindShortExact G W A
  have hc_x_mul : ∀ g₁ g₂ : G, c_x.1 (g₁ * g₂) = c_x.1 g₁ + g₁ • c_x.1 g₂ := fun g₁ g₂ ↦
    ((mem_Z1_iff.mp c_x.2).2 g₁ g₂).trans (add_comm _ _)
  let f_x : DiscreteCoind G W A := DiscreteCoind.mk G W A c_x.1
    ((IsLocallyConstant.iff_continuous _).mpr (mem_Z1_iff.mp c_x.2).1)
    (fun w y ↦ by rw [hc_x_mul w y, hcx_W w, zero_add, Subgroup.smul_def, hW_actA w (c_x.1 y)])
  have hdf_x : ∀ g : G, g • f_x - f_x = ses.incl (c_x.1 g) := fun g ↦
    DiscreteCoind.ext fun y ↦ by
      rw [DiscreteCoind.coe_sub, Pi.sub_apply, DiscreteCoind.coe_smul, DiscreteCoind.mk_apply,
        DiscreteCoind.mk_apply, coindShortExact_incl]
      change c_x.1 (y * g) - c_x.1 y = DiscreteCoind.unit G W A (c_x.1 g) y
      rw [DiscreteCoind.unit_apply, hc_x_mul y g, add_sub_cancel_left]
  let c_glob : H0 G (CoindQuotient G W A) := ⟨CoindQuotient.mk G W A f_x,
    (FixedPoints.mem_addSubgroup G (CoindQuotient G W A) _).mpr fun g ↦ by
      rw [← CoindQuotient.mk_smul]
      exact sub_eq_zero.mp (by
        rw [← map_sub, hdf_x g, ← coindShortExact_proj, ses.exact]
        exact ⟨c_x.1 g, rfl⟩)⟩
  choose a_loc ha_loc using exists_local_coboundary_of_mem_modSha hSℓ c_x hx_sha
  choose j_map hj_alg hj_comm using fun v : S ↦
    exists_algClosure_lift_map (algebraMap F (v.1.adicCompletion F))
  let τ_std (v : S) : SeparableClosure F →ₐ[F] SeparableClosure (v.1.adicCompletion F) :=
    { toRingHom := (sepEquivAlgClosure (v.1.adicCompletion F)).symm.toRingHom.comp
        ((j_map v).comp (sepEquivAlgClosure F).toRingHom)
      commutes' := fun c ↦ Subtype.ext (hj_alg v c) }
  let ψ_v (v : S) : AbsoluteGaloisGroup (v.1.adicCompletion F) →ₜ* G :=
    (absToOutsideHom F S).comp (absoluteGaloisGroupMap (τ_std v))
  have hψ_eq_map : ∀ (v : S) (h : AbsoluteGaloisGroup (v.1.adicCompletion F)),
      ψ_v v h = unramifiedOutsideMk F S (Field.absoluteGaloisGroup.map
        (algebraMap F (v.1.adicCompletion F))
        ((absoluteGaloisGroupRestrictEquiv (v.1.adicCompletion F)).symm h)) := fun v h ↦ by
    change unramifiedOutsideMk F S ((absoluteGaloisGroupRestrictEquiv F).symm
      (absoluteGaloisGroupMap (τ_std v) h)) = _
    refine congrArg (unramifiedOutsideMk F S) (AlgEquiv.ext fun x ↦ (j_map v).injective ?_)
    have h1 := hj_comm v ((absoluteGaloisGroupRestrictEquiv (v.1.adicCompletion F)).symm h) x
    let xSep : SeparableClosure F := (sepEquivAlgClosure F).symm x
    have ha1 := absoluteGaloisGroupRestrictEquiv_symm_apply_coe F
      (absoluteGaloisGroupMap (τ_std v) h) xSep
    have hτ_val : ((τ_std v (absoluteGaloisGroupMap (τ_std v) h xSep) :
        SeparableClosure (v.1.adicCompletion F)) : AlgebraicClosure (v.1.adicCompletion F)) =
        j_map v ((absoluteGaloisGroupMap (τ_std v) h xSep : SeparableClosure F) :
          AlgebraicClosure F) := rfl
    have ha2 := congrArg Subtype.val (absoluteGaloisGroupMap_commutes (τ_std v) h xSep)
    have ha3 := absoluteGaloisGroupRestrictEquiv_symm_apply_coe (v.1.adicCompletion F) h
      (τ_std v xSep)
    exact ((congrArg (j_map v) ha1).trans (hτ_val.symm.trans (ha2.trans ha3.symm))).trans h1.symm
  let R_v (v : S) : Subgroup G := (ψ_v v : AbsoluteGaloisGroup (v.1.adicCompletion F) →* G).range
  let b_v (v : S) : H0 (R_v v) (DiscreteCoind G W A) := ⟨f_x - DiscreteCoind.unit G W A (a_loc v),
    (FixedPoints.mem_addSubgroup (R_v v) _ _).mpr fun r ↦ DiscreteCoind.ext fun y ↦ by
      obtain ⟨h, hh⟩ := r.2
      have hr : (r : G) = ψ_v v h := hh.symm
      rw [Subgroup.smul_def, DiscreteCoind.coe_smul, DiscreteCoind.coe_sub, Pi.sub_apply,
        Pi.sub_apply, DiscreteCoind.mk_apply, DiscreteCoind.mk_apply, DiscreteCoind.unit_apply,
        DiscreteCoind.unit_apply, hr, hc_x_mul y (ψ_v v h), hψ_eq_map v h, ha_loc v _, smul_sub,
        ← mul_smul, ← hψ_eq_map]
      abel⟩
  refine ⟨c_glob, ses.explicitDelta0_apply c_glob (b := f_x) (by rw [coindShortExact_proj])
    (a := c_x.1) (fun g ↦ (hdf_x g).symm), τ_std, b_v, fun v ↦ ?_⟩
  rw [coindShortExact_proj]
  change CoindQuotient.mk G W A (f_x - DiscreteCoind.unit G W A (a_loc v)) =
    CoindQuotient.mk G W A f_x
  have h0 : CoindQuotient.mk G W A (DiscreteCoind.unit G W A (a_loc v)) = 0 :=
    CoindQuotient.mk_eq_zero_iff.mpr ⟨a_loc v, rfl⟩
  rw [map_sub, h0, sub_zero]

private theorem eq_of_forall_sRamifiedMuToBr_sum_eq_zero {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {L : Type} [Field L] [NumberField L] (T_L : Finset (HeightOneSpectrum (𝓞 L)))
    (hTLℓ : primesAboveSet L ℓ ⊆ (T_L : Set (HeightOneSpectrum (𝓞 L)))) (n : ℕ)
    {M : Type*} (valZMod : M → ZMod (ℓ ^ n)) (hval_inj : Function.Injective valZMod)
    (coeff_TL : T_L → M)
    (hsum_rel : ∀ ξ_L : H2 (unramifiedOutsideGaloisGroup L ↑T_L)
      (SClosureRootsAdd L ↑T_L (ℓ ^ n)),
      ∑ u : T_L, (valZMod (coeff_TL u)).val •
        finiteInvAt L u.1 (sRamifiedMuToBr L ↑T_L (pow_pos hℓ.out.pos n) ξ_L) = 0)
    (u₁ u₂ : T_L) :
    coeff_TL u₁ = coeff_TL u₂ := by
  classical
  have hln_pos : 0 < ℓ ^ n := pow_pos hℓ.out.pos n
  have h_inst1 : NeZero (ℓ ^ n) := ⟨hln_pos.ne'⟩
  by_cases heq : u₁ = u₂
  · exact congrArg coeff_TL heq
  let unitCirc : AddCircle (1 : ℚ) := ((1 : ℚ) / ((ℓ ^ n : ℕ) : ℚ) : AddCircle (1 : ℚ))
  have hunit_tors : (ℓ ^ n) • unitCirc = 0 := by
    rw [← natCast_zsmul]
    exact AddCircle.zsmul_coe_eq_zero (c := 1) <| by
      rw [Int.cast_natCast]
      exact mul_div_cancel₀ 1 (Nat.cast_ne_zero.mpr hln_pos.ne')
  let α : T_L → AddCircle (1 : ℚ) := fun u ↦
    if u = u₁ then unitCirc else if u = u₂ then -unitCirc else 0
  have hα_tors : ∀ u : T_L, (ℓ ^ n) • α u = 0 := fun u ↦ by
    by_cases h1 : u = u₁
    · simp [α, h1, hunit_tors]
    · by_cases h2 : u = u₂
      · simp [α, h2, hunit_tors]
      · simp [α, h1, h2]
  have hα_sum : ∑ u : T_L, α u = 0 := by
    rw [← Finset.add_sum_erase Finset.univ α (Finset.mem_univ u₁),
      ← Finset.add_sum_erase (Finset.univ.erase u₁) α
        (Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ u₂⟩)]
    rw [Finset.sum_eq_zero fun u hu ↦ by
      simp [α, (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1, (Finset.mem_erase.mp hu).1]]
    simp only [α, add_zero, Ne.symm heq, ↓reduceIte, add_neg_cancel]
  obtain ⟨ξ_L, hξ_L⟩ := exists_sRamifiedMuCohomology_of_sum_inv_eq_zero T_L hTLℓ n α
    hα_tors hα_sum
  have hrel := hsum_rel ξ_L
  have hsimp_sum : (∑ u : T_L, (valZMod (coeff_TL u)).val •
      finiteInvAt L u.1 (sRamifiedMuToBr L ↑T_L hln_pos ξ_L)) =
      (valZMod (coeff_TL u₁)).val • unitCirc - (valZMod (coeff_TL u₂)).val • unitCirc := by
    rw [Finset.sum_congr rfl fun u _ ↦ by rw [hξ_L u],
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₁),
      ← Finset.add_sum_erase (Finset.univ.erase u₁) _
        (Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ u₂⟩)]
    rw [Finset.sum_eq_zero fun u hu ↦ by
      simp [α, (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1, (Finset.mem_erase.mp hu).1]]
    simp only [α, add_zero, Ne.symm heq, ↓reduceIte, smul_neg, sub_eq_add_neg]
  rw [hsimp_sum] at hrel
  have hdiff_circ : (((((valZMod (coeff_TL u₁)).val : ℤ) -
      ((valZMod (coeff_TL u₂)).val : ℤ) : ℤ) : ℚ) /
      ((ℓ ^ n : ℕ) : ℚ) : AddCircle (1 : ℚ)) = 0 := by
    have hq : ((((valZMod (coeff_TL u₁)).val : ℤ) -
        ((valZMod (coeff_TL u₂)).val : ℤ) : ℤ) : ℚ) / ((ℓ ^ n : ℕ) : ℚ) =
        ((valZMod (coeff_TL u₁)).val : ℚ) * ((1 : ℚ) / ((ℓ ^ n : ℕ) : ℚ)) -
          ((valZMod (coeff_TL u₂)).val : ℚ) * ((1 : ℚ) / ((ℓ ^ n : ℕ) : ℚ)) := by
      push_cast
      ring
    rw [hq, AddCircle.coe_sub, ← nsmul_eq_mul, ← nsmul_eq_mul, AddCircle.coe_nsmul,
      AddCircle.coe_nsmul]
    exact hrel
  rw [AddCircle.coe_eq_zero_iff_mem_one, Submodule.mem_one] at hdiff_circ
  obtain ⟨k_int, hk_int⟩ := hdiff_circ
  have hdvd_int : ((ℓ ^ n : ℕ) : ℤ) ∣
      ((valZMod (coeff_TL u₁)).val : ℤ) - ((valZMod (coeff_TL u₂)).val : ℤ) := by
    refine ⟨k_int, ?_⟩
    have hmul := congrArg (· * ((ℓ ^ n : ℕ) : ℚ)) hk_int
    rw [eq_intCast, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hln_pos.ne')] at hmul
    exact Int.cast_injective (hmul.symm.trans ((mul_comm (k_int : ℚ) _).trans (by
      push_cast
      rfl)))
  apply hval_inj
  have hzmod := (ZMod.intCast_eq_intCast_iff_dvd_sub ((valZMod (coeff_TL u₂)).val : ℤ)
    ((valZMod (coeff_TL u₁)).val : ℤ) (ℓ ^ n)).mpr hdvd_int
  simpa [ZMod.natCast_zmod_val] using hzmod.symm

private lemma map_sum_nsmul_three {ι A B C D : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [AddCommMonoid C] [AddCommMonoid D] (f : A →+ B) (g : B ≃+ C) (h : C ≃+ D)
    (s : Finset ι) (c : ι → ℕ) (t : ι → A) :
    h (g (f (∑ d ∈ s, c d • t d))) = ∑ d ∈ s, c d • h (g (f (t d))) := by
  rw [map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [map_nsmul, map_nsmul, map_nsmul]

private lemma sum_sigma_eq_sum {ι : Type*} [Fintype ι] {P : ι → Type*} [∀ i, Fintype (P i)]
    {β : Type*} [AddCommMonoid β] (f : (i : ι) → P i → β) (φ : ι → β)
    (hφ : ∀ i : ι, φ i = ∑ d : P i, f i d) :
    (∑ p : (Σ i, P i), f p.1 p.2) = ∑ i : ι, φ i :=
  (Fintype.sum_sigma (fun p : (Σ i, P i) ↦ f p.1 p.2)).trans
    (Finset.sum_congr rfl fun i _ ↦ (hφ i).symm)

private lemma sum_setCoe_eq_sum_finset {α β : Type*} [AddCommMonoid β] (s : Finset α)
    [inst : Fintype (s : Set α)] (φ : α → β) : (∑ v : (s : Set α), φ v.1) = ∑ v ∈ s, φ v := by
  rw [Subsingleton.elim inst (Finset.Subtype.fintype s)]
  exact Finset.sum_attach s φ

private lemma invMap_unitsRepH2Equiv_explicitMap2_eq_sum {K R M : Type}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction R M] [ContinuousSMul R M]
    (φ : AbsoluteGaloisGroup K →ₜ* R) (f : M →+ UnitsCoeff K)
    (hsmul : ∀ (h : AbsoluteGaloisGroup K) (z : M), f (φ h • z) = h • f z)
    {x : H2 R M} {ι : Type*} [Fintype ι] (c : ι → ℕ) (t : ι → H2 R M)
    (hx : x = ∑ d : ι, c d • t d) :
    invMap K (unitsRepH2Equiv K (explicitMap2 R M (AbsoluteGaloisGroup K) (UnitsCoeff K)
      φ f continuous_of_discreteTopology hsmul x)) =
      ∑ d : ι, c d • invMap K (unitsRepH2Equiv K (explicitMap2 R M (AbsoluteGaloisGroup K)
        (UnitsCoeff K) φ f continuous_of_discreteTopology hsmul (t d))) := by
  rw [hx]
  exact map_sum_nsmul_three
    (explicitMap2 R M (AbsoluteGaloisGroup K) (UnitsCoeff K) φ f continuous_of_discreteTopology
      hsmul)
    (unitsRepH2Equiv K) (invMap K) Finset.univ c t

private theorem brBaseChange_sRamifiedMuToBr_eq_explicitMap2_res {F K : Type}
    [Field F] [NumberField F] [Field K] [Algebra F K]
    (S : Set (HeightOneSpectrum (𝓞 F))) {m : ℕ} (hm : 0 < m)
    (τ_std : SeparableClosure F →ₐ[F] SeparableClosure K)
    (w_glob : H2 (unramifiedOutsideGaloisGroup F S) (SClosureRootsAdd F S m)) :
    brBaseChange F K (sRamifiedMuToBr F S hm w_glob) =
      unitsRepH2Equiv K (explicitMap2 (localOutsideRange S τ_std)
        (SClosureRootsAdd F S m) (AbsoluteGaloisGroup K) (UnitsCoeff K)
        (localOutsideRangeRestrict S τ_std) (localRootsToUnitsHom S hm τ_std)
        continuous_of_discreteTopology
        (unitsCoeffBaseChange_sClosureRoots_range_smul S hm τ_std)
        (explicitRes2 (unramifiedOutsideGaloisGroup F S) (SClosureRootsAdd F S m)
          (localOutsideRange S τ_std) w_glob)) := by
  let G := unramifiedOutsideGaloisGroup F S
  let ψ_v : AbsoluteGaloisGroup K →ₜ* G :=
    (absToOutsideHom F S).comp (absoluteGaloisGroupMap τ_std)
  apply (unitsRepH2Equiv K).symm.injective
  rw [brBaseChange_apply F K τ_std, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
    sRamifiedMuToBr_apply, sClosureToBr_apply, AddEquiv.symm_apply_apply]
  induction w_glob using QuotientAddGroup.induction_on with
  | _ cw =>
    rw [explicitCoeff2_mk, explicitCoeff2_mk, explicitMap2_mk, explicitMap2_mk,
      explicitRes2_mk, explicitMap2_mk]
    congr 1
    refine Subtype.ext (funext fun ⟨h₁, h₂⟩ ↦ ?_)
    let γ₁ := ψ_v h₁
    let γ₂ := ψ_v h₂
    let c₁ := cocyclesMap2 G (SClosureRootsAdd F S m) G (SClosureUnitsAdd F S)
      (ContinuousMonoidHom.id G) (sClosureRootsInclHom F S hm) continuous_of_discreteTopology
      (fun g z ↦ (sClosureRootsInclHom F S hm).map_smul g z) cw
    let c₂ := cocyclesMap2 G (SClosureUnitsAdd F S) G (SClosureFieldUnitsAdd F S)
      (ContinuousMonoidHom.id G) (sClosureUnitsInclHom F S) continuous_of_discreteTopology
      (fun g x ↦ (sClosureUnitsInclHom F S).map_smul g x) c₁
    have hm1 := cocyclesMap2_apply G (SClosureUnitsAdd F S) G (SClosureFieldUnitsAdd F S)
      (ContinuousMonoidHom.id G) (sClosureUnitsInclHom F S) continuous_of_discreteTopology
      (fun g x ↦ (sClosureUnitsInclHom F S).map_smul g x) c₁ γ₁ γ₂
    have hm2 := cocyclesMap2_apply G (SClosureRootsAdd F S m) G (SClosureUnitsAdd F S)
      (ContinuousMonoidHom.id G) (sClosureRootsInclHom F S hm) continuous_of_discreteTopology
      (fun g z ↦ (sClosureRootsInclHom F S hm).map_smul g z) cw γ₁ γ₂
    simp only [cocyclesMap2_apply, AddMonoidHom.id_apply]
    have hid : ∀ x : G, ContinuousMonoidHom.id G x = x := fun _ ↦ rfl
    change unitsCoeffBaseChange τ_std (sClosureUnitsCoeffHom F S ((c₂ : _ → _) (γ₁, γ₂))) = _
    rw [hm1, hid, hid, hm2, hid, hid]
    rfl

private theorem finiteInvAt_sRamifiedMuToBr_eq_sum {F : Type} [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) {m : ℕ} (hm : 0 < m)
    (v : HeightOneSpectrum (𝓞 F))
    (τ_std : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (w_glob : H2 (unramifiedOutsideGaloisGroup F S) (SClosureRootsAdd F S m))
    {ι : Type*} [Fintype ι] (c : ι → ℕ)
    (t : ι → H2 (localOutsideRange S τ_std) (SClosureRootsAdd F S m))
    (hres : explicitRes2 (unramifiedOutsideGaloisGroup F S) (SClosureRootsAdd F S m)
      (localOutsideRange S τ_std) w_glob = ∑ d : ι, c d • t d) :
    finiteInvAt F v (sRamifiedMuToBr F S hm w_glob) =
      ∑ d : ι, c d • invMap (v.adicCompletion F) (unitsRepH2Equiv (v.adicCompletion F)
        (explicitMap2 (localOutsideRange S τ_std) (SClosureRootsAdd F S m)
          (AbsoluteGaloisGroup (v.adicCompletion F)) (UnitsCoeff (v.adicCompletion F))
          (localOutsideRangeRestrict S τ_std) (localRootsToUnitsHom S hm τ_std)
          continuous_of_discreteTopology
          (unitsCoeffBaseChange_sClosureRoots_range_smul S hm τ_std) (t d))) := by
  exact ((finiteInvAt_apply F v _).trans
    (congrArg (invMap (v.adicCompletion F))
      (brBaseChange_sRamifiedMuToBr_eq_explicitMap2_res S hm τ_std w_glob))).trans
    (invMap_unitsRepH2Equiv_explicitMap2_eq_sum _ _ _ c t hres)

private theorem exists_w_glob_of_nsmul_h2 {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {W : Subgroup G} [W.FiniteIndex] (hW_open : IsOpen (W : Set G))
    {k : ℕ} {M A N : Type}
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]
    (f : M →+[G] InternalHom G A N) (hf : Function.Bijective f) (e : ℕ)
    (he : ∀ y : H2 G M, e • y = 0)
    (valNat : A → ℕ) (hval_zero : valNat 0 = 0)
    (hval_add : ∀ a₁ a₂ : A, ∃ q : ℕ, valNat a₁ + valNat a₂ = valNat (a₁ + a₂) + k * q)
    (hN_tors : ∀ ζ : N, k • ζ = 0)
    (hW_actA : ∀ (w : W) (a : A), (w : G) • a = a)
    (c_glob : H0 G (CoindQuotient G W A)) (ξ : H2 W N) :
    ∃ w_glob : H2 G N,
      ∀ (R : Subgroup G) [Fintype (DoubleCoset.Quotient (R : Set G) (W : Set G))]
        (r_rep : DoubleCoset.Quotient (R : Set G) (W : Set G) → G),
        (∀ D, DoubleCoset.mk R W (r_rep D) = D) →
        ∀ (b_loc : H0 R (DiscreteCoind G W A)),
        (coindShortExact G W A).proj b_loc.1 = c_glob.1 →
        explicitRes2 G N R w_glob =
          ∑ D : DoubleCoset.Quotient (R : Set G) (W : Set G),
            valNat ((e • b_loc).1 (r_rep D)⁻¹) •
              explicitMackeyTerm2 G N W R hW_open (r_rep D) ξ := by
  let ses := coindShortExact G W A
  let B := DiscreteCoind G W A
  let C := CoindQuotient G W A
  let sesDual := ses.dual N (precomp_coindShortExact_inclDistribMulActionHom_surjective G W A)
  let z_ξ := explicitCoeff2 G _ (DiscreteCoind.toInternalHom W A N)
    continuous_of_discreteTopology ((explicitShapiro2 G W (InternalHom W A N)
      (W.isClosed_of_isOpen hW_open)).symm (explicitCoeff2 W N (trivActionMultHom valNat
        hval_zero hval_add hN_tors hW_actA) continuous_of_discreteTopology ξ))
  let h2Equiv := explicitMap2Equiv G M G (InternalHom G A N) (ContinuousMulEquiv.refl G)
    (AddEquiv.ofBijective f hf) continuous_of_discreteTopology continuous_of_discreteTopology
    (fun g m ↦ f.map_smul g m)
  let pHom := explicitCoeff2 G (InternalHom G B N) sesDual.projDistribMulActionHom
    continuous_of_discreteTopology
  obtain ⟨y₀, hy₀⟩ := h2Equiv.surjective (pHom z_ξ)
  have hpz : e • pHom z_ξ = 0 := by
    rw [← hy₀, ← map_nsmul h2Equiv e y₀, he y₀, h2Equiv.map_zero]
  have hz_ker : e • z_ξ ∈ pHom.ker :=
    AddMonoidHom.mem_ker.mpr ((pHom.map_nsmul e z_ξ).trans hpz)
  rw [← sesDual.explicitLongExact_H2B] at hz_ker
  obtain ⟨w_dual, hw_dual⟩ := hz_ker
  refine ⟨explicitDualityPairing20 G C N w_dual c_glob, fun R _ r_rep hr_rep b_loc hb_proj ↦ ?_⟩
  have hstep1 : explicitRes2 G N R (explicitDualityPairing20 G C N w_dual c_glob) =
      explicitCup20 R (InternalHom G B N) B N (InternalHom.evalPairing G)
        continuous_of_discreteTopology
        (fun u φ f₀ ↦ InternalHom.evalPairing_equivariant (u : G) φ f₀)
        (explicitRes2 G (InternalHom G B N) R
          (explicitCoeff2 G (InternalHom G C N) sesDual.inclDistribMulActionHom
            continuous_of_discreteTopology w_dual)) b_loc := by
    induction w_dual using QuotientAddGroup.induction_on with
    | _ wc =>
      rw [explicitDualityPairing20_def, explicitCup20_mk, explicitRes2_mk, explicitCoeff2_mk,
        explicitRes2_mk, explicitCup20_mk]
      congr 1
      refine Subtype.ext (funext fun ⟨r₁, r₂⟩ ↦ ?_)
      have hc_fix : (r₁.1 * r₂.1) • c_glob.1 = c_glob.1 :=
        (FixedPoints.mem_addSubgroup G C c_glob.1).mp c_glob.2 (r₁.1 * r₂.1)
      have hb_fix : (r₁ * r₂) • b_loc.1 = b_loc.1 :=
        (FixedPoints.mem_addSubgroup R B b_loc.1).mp b_loc.2 (r₁ * r₂)
      have hincl_wc := cocyclesMap2_apply G (InternalHom G C N) G (InternalHom G B N)
        (ContinuousMonoidHom.id G) sesDual.inclDistribMulActionHom continuous_of_discreteTopology
        (fun g m ↦ sesDual.inclDistribMulActionHom.map_smul g m) wc r₁.1 r₂.1
      simp only [cocyclesMap2_apply, AddMonoidHom.id_apply,
        ContinuousMonoidHom.subgroupSubtype_apply]
      rw [hincl_wc]
      change InternalHom.evalPairing G (wc.1 (r₁.1, r₂.1)) ((r₁.1 * r₂.1) • c_glob.1) =
        InternalHom.evalPairing G (sesDual.inclDistribMulActionHom (wc.1 (r₁.1, r₂.1)))
          ((r₁ * r₂) • b_loc.1)
      rw [hc_fix, hb_fix, ← hb_proj, sesDual.inclDistribMulActionHom_apply]
      exact (ses.evalPairing_dual_incl N
        (precomp_coindShortExact_inclDistribMulActionHom_surjective G W A)
        (wc.1 (r₁.1, r₂.1)) b_loc.1).symm
  rw [hstep1, hw_dual, map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply,
    ← (explicitCup20 R (InternalHom G B N) B N (InternalHom.evalPairing G)
      continuous_of_discreteTopology (fun u φ f₀ ↦ InternalHom.evalPairing_equivariant
        (u : G) φ f₀) (explicitRes2 G _ R z_ξ)).map_nsmul]
  exact cup20_shapiro_eq_weighted_mackey hW_open R valNat hval_zero hval_add hN_tors hW_actA
    r_rep hr_rep ξ (e • b_loc)

private def sigmaDoubleCosetEquivPullback {F L : Type} [Field F]
    [Field L] [Algebra F L] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSL_fin : (primesAbovePullback (E := L) S).Finite)
    {P : S → Type*}
    (ePlace : ∀ v : S, P v ≃ {u : HeightOneSpectrum (𝓞 L) // u.asIdeal.LiesOver v.1.asIdeal}) :
    (Σ v : S, P v) ≃ hSL_fin.toFinset :=
  Equiv.ofBijective
    (fun p ↦ ⟨(ePlace p.1 p.2).1, by
      rw [hSL_fin.mem_toFinset]
      change HeightOneSpectrum.mk ((ePlace p.1 p.2).1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)))
        _ _ ∈ S
      convert p.1.2
      exact (ePlace p.1 p.2).2.over.symm⟩)
    ⟨fun ⟨v₁, D₁⟩ ⟨v₂, D₂⟩ h ↦ by
      have hu_eq : (ePlace v₁ D₁).1 = (ePlace v₂ D₂).1 := congrArg Subtype.val h
      have hv_eq : v₁ = v₂ := Subtype.ext <| HeightOneSpectrum.ext <|
        ((ePlace v₁ D₁).2.over.trans (congrArg (fun u : HeightOneSpectrum (𝓞 L) ↦
          u.asIdeal.under (𝓞 F)) hu_eq)).trans (ePlace v₂ D₂).2.over.symm
      subst hv_eq
      exact Sigma.ext rfl (heq_of_eq ((ePlace v₁).injective (Subtype.ext hu_eq))),
     fun ⟨u, hu⟩ ↦ by
      let v_u : S := ⟨u.under (𝓞 F), hSL_fin.mem_toFinset.mp hu⟩
      refine ⟨⟨v_u, (ePlace v_u).symm ⟨u, ⟨rfl⟩⟩⟩, Subtype.ext ?_⟩
      dsimp only
      exact congrArg Subtype.val ((ePlace v_u).apply_symm_apply ⟨u, ⟨rfl⟩⟩)⟩

private lemma sigmaDoubleCosetEquivPullback_coe {F L : Type} [Field F]
    [Field L] [Algebra F L] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSL_fin : (primesAbovePullback (E := L) S).Finite) {P : S → Type*}
    (ePlace : ∀ v : S, P v ≃ {u : HeightOneSpectrum (𝓞 L) // u.asIdeal.LiesOver v.1.asIdeal})
    (p : Σ v : S, P v) :
    (sigmaDoubleCosetEquivPullback hSL_fin ePlace p).1 = (ePlace p.1 p.2).1 := rfl

private theorem eq_constCoind_of_doubleCoset_const {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {W R : Subgroup G} {A : Type*} [AddCommGroup A]
    [DistribMulAction G A]
    (hW_actA : ∀ (w : W) (a : A), (w : G) • a = a)
    (r_rep : DoubleCoset.Quotient (R : Set G) (W : Set G) → G)
    (hr_rep : ∀ D, DoubleCoset.mk R W (r_rep D) = D)
    (b : H0 R (DiscreteCoind G W A))
    (hconst : ∀ D : DoubleCoset.Quotient (R : Set G) (W : Set G),
      b.1 (r_rep D)⁻¹ = b.1 (r_rep (DoubleCoset.mk R W 1))⁻¹) :
    ∃ a₀ : H0 W A, b.1 = constCoind G a₀ := by
  refine ⟨⟨b.1 (r_rep (DoubleCoset.mk R W 1))⁻¹,
    (FixedPoints.mem_addSubgroup W A _).mpr fun w ↦ hW_actA w _⟩, DiscreteCoind.ext fun y ↦ ?_⟩
  let D_y := DoubleCoset.mk R W y⁻¹
  obtain ⟨h_r, hh_r, w_k, hw_k, hy_eq⟩ := DoubleCoset.eq.mp (hr_rep D_y)
  have hy_inv : y = w_k⁻¹ * (r_rep D_y)⁻¹ * h_r⁻¹ := by
    have h1 := congrArg Inv.inv hy_eq
    rw [inv_inv, mul_inv_rev, mul_inv_rev] at h1
    simpa [mul_assoc] using h1
  have hhr_fix := (FixedPoints.mem_addSubgroup R _ _).mp b.2 ⟨h_r⁻¹, R.inv_mem hh_r⟩
  have hval1 : b.1 y = b.1 (r_rep D_y)⁻¹ := by
    rw [hy_inv, mul_assoc, DiscreteCoind.apply_mul _ ⟨w_k⁻¹, W.inv_mem hw_k⟩, Subgroup.smul_def,
      hW_actA]
    exact DFunLike.congr_fun hhr_fix (r_rep D_y)⁻¹
  rw [hval1, hconst D_y, constCoind_apply]

private theorem eq_of_forall_sigma_sRamifiedMuToBr_sum_eq_zero {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
    {S : Set (HeightOneSpectrum (𝓞 F))} [Fintype S] (hSfin : S.Finite)
    (hSℓ : primesAboveSet F ℓ ⊆ S)
    {T : Set (HeightOneSpectrum (𝓞 L))} (hT : T = primesAbovePullback (E := L) S)
    (n : ℕ) {M : Type*} (valZMod : M → ZMod (ℓ ^ n)) (hval_inj : Function.Injective valZMod)
    {P : S → Type*} [∀ v, Fintype (P v)]
    (ePlace : ∀ v : S, P v ≃ {u : HeightOneSpectrum (𝓞 L) // u.asIdeal.LiesOver v.1.asIdeal})
    (f_eval : ∀ v : S, P v → M)
    (hsigma_zero : ∀ ξ_L : H2 (unramifiedOutsideGaloisGroup L T) (SClosureRootsAdd L T (ℓ ^ n)),
      (∑ p : (Σ v : S, P v),
        (valZMod (f_eval p.1 p.2)).val •
          finiteInvAt L (ePlace p.1 p.2).1 (sRamifiedMuToBr L T (pow_pos hℓ.out.pos n) ξ_L)) = 0)
    (v₀ : S) (D₁ D₂ : P v₀) :
    f_eval v₀ D₁ = f_eval v₀ D₂ := by
  have hSL_fin : (primesAbovePullback (E := L) S).Finite := finite_primesAbovePullback hSfin
  let T_L : Finset (HeightOneSpectrum (𝓞 L)) := hSL_fin.toFinset
  have hTLℓ : primesAboveSet L ℓ ⊆ (T_L : Set _) :=
    hSL_fin.coe_toFinset.symm ▸ primesAboveSet_le_primesAbovePullback hSℓ
  let sigmaEquivTL := sigmaDoubleCosetEquivPullback hSL_fin ePlace
  let coeff_TL : T_L → M := fun u ↦ f_eval (sigmaEquivTL.symm u).1 (sigmaEquivTL.symm u).2
  have hTL_eq : (T_L : Set (HeightOneSpectrum (𝓞 L))) = T := hSL_fin.coe_toFinset.trans hT.symm
  have hsum_rel : ∀ ξ_L : H2 (unramifiedOutsideGaloisGroup L ↑T_L)
      (SClosureRootsAdd L ↑T_L (ℓ ^ n)),
      ∑ u : T_L, (valZMod (coeff_TL u)).val •
        finiteInvAt L u.1 (sRamifiedMuToBr L ↑T_L (pow_pos hℓ.out.pos n) ξ_L) = 0 := by
    rw [hTL_eq]
    intro ξ_L
    exact (Fintype.sum_equiv sigmaEquivTL
      (fun p ↦ (valZMod (f_eval p.1 p.2)).val •
        finiteInvAt L (ePlace p.1 p.2).1 (sRamifiedMuToBr L T (pow_pos hℓ.out.pos n) ξ_L))
      (fun u ↦ (valZMod (coeff_TL u)).val •
        finiteInvAt L u.1 (sRamifiedMuToBr L T (pow_pos hℓ.out.pos n) ξ_L))
      fun p ↦ congrArg₂
        (fun (k : ℕ) (u : HeightOneSpectrum (𝓞 L)) ↦
          k • finiteInvAt L u (sRamifiedMuToBr L T (pow_pos hℓ.out.pos n) ξ_L))
        (congrArg (fun q ↦ (valZMod (f_eval q.1 q.2)).val)
          (sigmaEquivTL.symm_apply_apply p)).symm
        (sigmaDoubleCosetEquivPullback_coe hSL_fin ePlace p).symm).symm.trans (hsigma_zero ξ_L)
  have hconst := eq_of_forall_sRamifiedMuToBr_sum_eq_zero T_L hTLℓ n valZMod hval_inj
    coeff_TL hsum_rel (sigmaEquivTL ⟨v₀, D₁⟩) (sigmaEquivTL ⟨v₀, D₂⟩)
  exact ((congrArg (fun q ↦ f_eval q.1 q.2) (sigmaEquivTL.symm_apply_apply ⟨v₀, D₁⟩)).symm.trans
    hconst).trans (congrArg (fun q ↦ f_eval q.1 q.2) (sigmaEquivTL.symm_apply_apply ⟨v₀, D₂⟩))

private theorem nsmul_eq_zero_of_coindQuotient_lift {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {W : Subgroup G}
    {A : Type*} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
    {c_glob : H0 G (CoindQuotient G W A)} {x : H1 G A}
    (hdelta_c : (coindShortExact G W A).explicitDelta0 c_glob = x)
    {b₀ : DiscreteCoind G W A} (hb_proj : (coindShortExact G W A).proj b₀ = c_glob.1)
    {e : ℕ} (β_glob : H0 G (DiscreteCoind G W A)) (hβ_eq : e • b₀ = β_glob.1) :
    e • x = 0 := by
  let ses := coindShortExact G W A
  have he_c : e • c_glob = explicitCoeff0 G _ ses.projDistribMulActionHom β_glob :=
    Subtype.ext <| by
      rw [AddSubgroup.coe_nsmul, coe_explicitCoeff0, ses.projDistribMulActionHom_apply,
        ← hb_proj, ← map_nsmul ses.proj e b₀]
      exact congrArg ses.proj hβ_eq
  rw [← hdelta_c, ← map_nsmul ses.explicitDelta0, he_c]
  have hmem_range : explicitCoeff0 G _ ses.projDistribMulActionHom β_glob ∈
      (explicitCoeff0 G _ ses.projDistribMulActionHom).range := ⟨β_glob, rfl⟩
  rwa [ses.explicitLongExact_H0C] at hmem_range

private lemma val_add_modPadicTateTwist_div {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] {χ : G →ₜ* ℤ_[ℓ]ˣ} {n : ℕ} {k : ℤ}
    (a₁ a₂ : ModPadicTateTwist χ n k) :
    ∃ q : ℕ, a₁.val.val + a₂.val.val = (a₁ + a₂).val.val + ℓ ^ n * q :=
  ⟨(a₁.val.val + a₂.val.val) / ℓ ^ n, by
    rw [ModPadicTateTwist.val_add, ZMod.val_add]
    exact (Nat.mod_add_div (a₁.val.val + a₂.val.val) (ℓ ^ n)).symm⟩

private lemma smul_modPadicTateTwist_eq_self_of_toZModPow {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*}
    [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) {W : Subgroup G} {n : ℕ} (k : ℤ)
    (hW : ∀ w : W, (((χ w : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) = 1) (w : W)
    (a : ModPadicTateTwist χ n k) : (w : G) • a = a :=
  ModPadicTateTwist.ext <| by
    have hu : Units.map (PadicInt.toZModPow n).toMonoidHom (χ w) = 1 := Units.ext (hW w)
    have hz : (((χ w ^ k : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) = 1 := by
      change (Units.map (PadicInt.toZModPow n).toMonoidHom (χ w ^ k) : ZMod (ℓ ^ n)) = 1
      rw [map_zpow, hu, one_zpow, Units.val_one]
    rw [ModPadicTateTwist.val_smul, hz, one_mul]

private lemma sum_sigma_eq_zero_of_finiteInvAt_sRamifiedMuToBr {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) {F : Type} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} [Fintype S] (hSfin : S.Finite) (n : ℕ)
    (w_glob : H2 (unramifiedOutsideGaloisGroup F S) (SClosureRootsAdd F S (ℓ ^ n)))
    {P : S → Type*} [instP : ∀ v, Fintype (P v)]
    (g : (v : S) → P v → AddCircle (1 : ℚ))
    (hloc : ∀ v : S,
      finiteInvAt F v.1 (sRamifiedMuToBr F S (pow_pos hℓ.out.pos n) w_glob) =
        ∑ d : P v, g v d) :
    (∑ p : (Σ v, P v), g p.1 p.2) = 0 := by
  have h1 : (∑ p : (Σ v, P v), g p.1 p.2) =
      ∑ v : S, finiteInvAt F v.1 (sRamifiedMuToBr F S (pow_pos hℓ.out.pos n) w_glob) :=
    sum_sigma_eq_sum _ _ hloc
  rw [h1]
  clear instP P g hloc h1
  obtain ⟨S_fin, rfl⟩ := hSfin.exists_finset_coe
  exact (sum_setCoe_eq_sum_finset S_fin fun v ↦
    finiteInvAt F v (sRamifiedMuToBr F ↑S_fin (pow_pos hℓ.out.pos n) w_glob)).trans
    (sum_finiteInvAt_sRamifiedMuToBr_eq_zero hℓ2 S_fin n w_glob)

private theorem exists_doubleCoset_local_inv_sum {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ)
    (W : Subgroup (unramifiedOutsideGaloisGroup F S)) [W.FiniteIndex]
    (hW_open : IsOpen (W : Set (unramifiedOutsideGaloisGroup F S)))
    (jL : L →ₐ[F] ↥(unramifiedOutsideMaximalField F S))
    (hL_fix : ∀ g : unramifiedOutsideGaloisGroup F S, g ∈ W ↔ ∀ y : L, g (jL y) = jL y)
    (τ_std : ∀ v : S, SeparableClosure F →ₐ[F] SeparableClosure (v.1.adicCompletion F)) :
    ∃ (pullbackH2 : H2 (unramifiedOutsideGaloisGroup L (primesAbovePullback (E := L) S))
        (SClosureRootsAdd L (primesAbovePullback (E := L) S) (ℓ ^ n)) →+
          H2 W (SClosureRootsAdd F S (ℓ ^ n)))
      (ePlace : ∀ v : S, DoubleCoset.Quotient
        (localOutsideRange S (τ_std v) : Set (unramifiedOutsideGaloisGroup F S))
        (W : Set (unramifiedOutsideGaloisGroup F S)) ≃
        {u : HeightOneSpectrum (𝓞 L) // u.asIdeal.LiesOver v.1.asIdeal}),
      ∀ (v : S) [Fintype (DoubleCoset.Quotient
          (localOutsideRange S (τ_std v) : Set (unramifiedOutsideGaloisGroup F S))
          (W : Set (unramifiedOutsideGaloisGroup F S)))]
        (c : DoubleCoset.Quotient
          (localOutsideRange S (τ_std v) : Set (unramifiedOutsideGaloisGroup F S))
          (W : Set (unramifiedOutsideGaloisGroup F S)) → ℕ)
        (w_glob : H2 (unramifiedOutsideGaloisGroup F S) (SClosureRootsAdd F S (ℓ ^ n)))
        (ξ_L : H2 (unramifiedOutsideGaloisGroup L (primesAbovePullback (E := L) S))
          (SClosureRootsAdd L (primesAbovePullback (E := L) S) (ℓ ^ n))),
        explicitRes2 (unramifiedOutsideGaloisGroup F S) (SClosureRootsAdd F S (ℓ ^ n))
          (localOutsideRange S (τ_std v)) w_glob =
          ∑ D : DoubleCoset.Quotient
            (localOutsideRange S (τ_std v) : Set (unramifiedOutsideGaloisGroup F S))
            (W : Set (unramifiedOutsideGaloisGroup F S)),
            c D • explicitMackeyTerm2 (unramifiedOutsideGaloisGroup F S)
              (SClosureRootsAdd F S (ℓ ^ n)) W (localOutsideRange S (τ_std v))
              hW_open (Quotient.out D) (pullbackH2 ξ_L) →
        finiteInvAt F v.1 (sRamifiedMuToBr F S (pow_pos hℓ.out.pos n) w_glob) =
          ∑ D : DoubleCoset.Quotient
            (localOutsideRange S (τ_std v) : Set (unramifiedOutsideGaloisGroup F S))
            (W : Set (unramifiedOutsideGaloisGroup F S)),
            c D • finiteInvAt L (ePlace v D).1
              (sRamifiedMuToBr L (primesAbovePullback (E := L) S) (pow_pos hℓ.out.pos n) ξ_L) := by
  let S_L : Set (HeightOneSpectrum (𝓞 L)) := primesAbovePullback (E := L) S
  let G := unramifiedOutsideGaloisGroup F S
  let G_L := unramifiedOutsideGaloisGroup L S_L
  let N := SClosureRootsAdd F S (ℓ ^ n)
  let N_L := SClosureRootsAdd L S_L (ℓ ^ n)
  let R_v (v : S) : Subgroup G := localOutsideRange S (τ_std v)
  let x_inst2 : Group G := inferInstance
  let x_inst3 : TopologicalSpace G := inferInstance
  let x_inst4 : IsTopologicalGroup G := inferInstance
  let x_inst5 : Group G_L := inferInstance
  let x_inst6 : TopologicalSpace G_L := inferInstance
  let x_inst7 : IsTopologicalGroup G_L := inferInstance
  let x_inst8 : AddCommGroup N := inferInstance
  let x_inst9 : TopologicalSpace N := inferInstance
  let x_inst10 : DiscreteTopology N := inferInstance
  let x_inst11 : DistribMulAction G N := inferInstance
  let x_inst12 : ContinuousSMul G N := inferInstance
  let x_inst13 : DistribMulAction W N := inferInstance
  let x_inst14 : ContinuousSMul W N := inferInstance
  let x_inst15 : AddCommGroup N_L := inferInstance
  let x_inst16 : TopologicalSpace N_L := inferInstance
  let x_inst17 : DiscreteTopology N_L := inferInstance
  let x_inst18 : DistribMulAction G_L N_L := inferInstance
  let x_inst19 : ContinuousSMul G_L N_L := inferInstance
  have hln_pos : 0 < ℓ ^ n := pow_pos hℓ.out.pos n
  obtain ⟨eClos, eGrp, heClos_alg, heGrp_comm⟩ :=
    exists_openSubfield_sClosureEquiv ⟨W, hW_open⟩ jL hL_fix
  choose ePlace hePlace_inv using fun v : S ↦
    local_place_doubleCoset_data hW_open jL hL_fix eClos eGrp heClos_alg heGrp_comm v.1 (τ_std v)
  let pullbackH2 : H2 G_L N_L →+ H2 W N :=
    sClosureRootsPullbackH2 eClos eGrp heGrp_comm (ℓ ^ n)
  refine ⟨pullbackH2, ePlace, fun v _ c w_glob ξ_L hw_res ↦ ?_⟩
  exact (finiteInvAt_sRamifiedMuToBr_eq_sum S hln_pos v.1 (τ_std v) w_glob c _ hw_res).trans
    (Finset.sum_congr rfl fun D _ ↦ congrArg (c D • ·)
      (hePlace_inv v (Quotient.out D) D (DoubleCoset.out_eq' D) (ℓ ^ n) hln_pos ξ_L))

private theorem eq_of_forall_mackey_res_exists {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite)
    (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ)
    (W : Subgroup (unramifiedOutsideGaloisGroup F S)) [W.FiniteIndex]
    (hW_open : IsOpen (W : Set (unramifiedOutsideGaloisGroup F S)))
    (jL : L →ₐ[F] ↥(unramifiedOutsideMaximalField F S))
    (hL_fix : ∀ g : unramifiedOutsideGaloisGroup F S, g ∈ W ↔ ∀ y : L, g (jL y) = jL y)
    (τ_std : ∀ v : S, SeparableClosure F →ₐ[F] SeparableClosure (v.1.adicCompletion F))
    {M : Type*} (valZMod : M → ZMod (ℓ ^ n)) (hval_inj : Function.Injective valZMod)
    [∀ v : S, Fintype (DoubleCoset.Quotient
      (localOutsideRange S (τ_std v) : Set (unramifiedOutsideGaloisGroup F S))
      (W : Set (unramifiedOutsideGaloisGroup F S)))]
    (f_eval : ∀ v : S, DoubleCoset.Quotient
      (localOutsideRange S (τ_std v) : Set (unramifiedOutsideGaloisGroup F S))
      (W : Set (unramifiedOutsideGaloisGroup F S)) → M)
    (hmackey : ∀ ξ : H2 W (SClosureRootsAdd F S (ℓ ^ n)),
      ∃ w_glob : H2 (unramifiedOutsideGaloisGroup F S) (SClosureRootsAdd F S (ℓ ^ n)), ∀ v : S,
        explicitRes2 (unramifiedOutsideGaloisGroup F S) (SClosureRootsAdd F S (ℓ ^ n))
          (localOutsideRange S (τ_std v)) w_glob =
          ∑ D : DoubleCoset.Quotient
            (localOutsideRange S (τ_std v) : Set (unramifiedOutsideGaloisGroup F S))
            (W : Set (unramifiedOutsideGaloisGroup F S)),
            (valZMod (f_eval v D)).val •
              explicitMackeyTerm2 (unramifiedOutsideGaloisGroup F S)
                (SClosureRootsAdd F S (ℓ ^ n)) W (localOutsideRange S (τ_std v))
                hW_open (Quotient.out D) ξ)
    (v₀ : S)
    (D₁ D₂ : DoubleCoset.Quotient
      (localOutsideRange S (τ_std v₀) : Set (unramifiedOutsideGaloisGroup F S))
      (W : Set (unramifiedOutsideGaloisGroup F S))) :
    f_eval v₀ D₁ = f_eval v₀ D₂ := by
  let G := unramifiedOutsideGaloisGroup F S
  let N := SClosureRootsAdd F S (ℓ ^ n)
  let R_v (v : S) : Subgroup G := localOutsideRange S (τ_std v)
  have h_inst20 : Finite S := hSfin
  let x_inst21 : Fintype S := Fintype.ofFinite S
  let S_L : Set (HeightOneSpectrum (𝓞 L)) := primesAbovePullback (E := L) S
  let G_L := unramifiedOutsideGaloisGroup L S_L
  let N_L := SClosureRootsAdd L S_L (ℓ ^ n)
  let x_inst22 : Group G := inferInstance
  let x_inst23 : Group G_L := inferInstance
  let x_inst24 : AddCommGroup N := inferInstance
  let x_inst25 : AddCommGroup N_L := inferInstance
  let x_inst26 : DistribMulAction G N := inferInstance
  let x_inst27 : DistribMulAction G_L N_L := inferInstance
  obtain ⟨pullbackH2, ePlace, hloc_inv_sum⟩ :=
    exists_doubleCoset_local_inv_sum (ℓ := ℓ) S n W hW_open jL hL_fix τ_std
  have hsigma_zero : ∀ ξ_L : H2 G_L N_L,
      (∑ p : (Σ v : S, DoubleCoset.Quotient (R_v v : Set G) (W : Set G)),
        (valZMod (f_eval p.1 p.2)).val •
          finiteInvAt L (ePlace p.1 p.2).1
            (sRamifiedMuToBr L S_L (pow_pos hℓ.out.pos n) ξ_L)) = 0 := fun ξ_L ↦ by
    obtain ⟨w_glob, hw_glob⟩ := hmackey (pullbackH2 ξ_L)
    exact sum_sigma_eq_zero_of_finiteInvAt_sRamifiedMuToBr hℓ2 hSfin n w_glob _ fun v ↦
      hloc_inv_sum v (fun D ↦ (valZMod (f_eval v D)).val) w_glob ξ_L (hw_glob v)
  exact eq_of_forall_sigma_sRamifiedMuToBr_sum_eq_zero hSfin hSℓ rfl n valZMod hval_inj ePlace
    f_eval hsigma_zero v₀ D₁ D₂

private theorem poitouTate_annihilation_of_galoisSubfield {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L] {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite)
    (hSℓ : primesAboveSet F ℓ ⊆ S)
    {n : ℕ} (i : ℤ) (e : ℕ)
    (he : ∀ y : H2 (unramifiedOutsideGaloisGroup F S)
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n i), e • y = 0)
    (W : Subgroup (unramifiedOutsideGaloisGroup F S)) [W.FiniteIndex]
    (hW_open : IsOpen (W : Set (unramifiedOutsideGaloisGroup F S)))
    (jL : L →ₐ[F] ↥(unramifiedOutsideMaximalField F S))
    (hL_fix : ∀ g : unramifiedOutsideGaloisGroup F S, g ∈ W ↔ ∀ y : L, g (jL y) = jL y)
    (hW_triv : ∀ w : W,
      (((unramifiedOutsideCyclotomicChar ℓ F S hSℓ w : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n) = 1)
    (c_x : Z1 (unramifiedOutsideGaloisGroup F S)
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i)))
    (hcx_W : ∀ w : W, c_x.1 w = 0)
    (hx_sha : (c_x : H1 (unramifiedOutsideGaloisGroup F S) _) ∈
      unramifiedOutsideModTateShafarevich ℓ F S hSℓ n (1 - i)) :
    e • (c_x : H1 (unramifiedOutsideGaloisGroup F S)
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i))) = 0 := by
  let G := unramifiedOutsideGaloisGroup F S
  let χ := unramifiedOutsideCyclotomicChar ℓ F S hSℓ
  let A := ModPadicTateTwist χ n (1 - i)
  let N := SClosureRootsAdd F S (ℓ ^ n)
  have h_inst28 : NeZero (ℓ ^ n) := ⟨(pow_pos hℓ.out.pos n).ne'⟩
  let x_inst29 : Group G := inferInstance
  let x_inst30 : AddCommGroup A := inferInstance
  let x_inst31 : AddCommGroup N := inferInstance
  let x_inst32 : DistribMulAction G A := inferInstance
  let x_inst33 : DistribMulAction G N := inferInstance
  let x_inst34 : DistribMulAction W N := inferInstance
  let x_inst35 : ContinuousSMul W N := inferInstance
  have hW_actA : ∀ (w : W) (a : A), (w : G) • a = a :=
    smul_modPadicTateTwist_eq_self_of_toZModPow χ (1 - i) hW_triv
  obtain ⟨c_glob, hdelta_c, τ_std, b_v, hb_proj⟩ :=
    exists_coindQuotient_local_lifts_of_modSha hSℓ W hW_actA c_x hcx_W hx_sha
  let R_v (v : S) : Subgroup G := localOutsideRange S (τ_std v)
  let x_inst36 : ∀ v : S, Fintype (DoubleCoset.Quotient (R_v v : Set G) (W : Set G)) :=
    fun _ ↦ Fintype.ofFinite _
  have hval_add := @val_add_modPadicTateTwist_div ℓ _ G _ _ χ n (1 - i)
  let φ_int := modTateToInternalHom F S hSℓ n i
  have hφ_bij := modTateToInternalHom_bijective F S hSℓ n i
  have hmackey : ∀ ξ : H2 W N, ∃ w_glob : H2 G N, ∀ v : S,
      explicitRes2 G N (R_v v) w_glob =
        ∑ D : DoubleCoset.Quotient (R_v v : Set G) (W : Set G),
          ((e • b_v v).1 (Quotient.out D)⁻¹).val.val •
            explicitMackeyTerm2 G N W (R_v v) hW_open (Quotient.out D) ξ := fun ξ ↦ by
    obtain ⟨w_glob, hw_glob⟩ := exists_w_glob_of_nsmul_h2 hW_open φ_int hφ_bij e he
      (fun a ↦ a.val.val) ZMod.val_zero hval_add SClosureRootsAdd.nsmul_self_eq_zero
      hW_actA c_glob ξ
    exact ⟨w_glob, fun v ↦ hw_glob (R_v v) Quotient.out DoubleCoset.out_eq' (b_v v) (hb_proj v)⟩
  obtain ⟨v₀_raw, hv₀_mem⟩ := nonempty_primesAboveSet (ℓ := ℓ) F
  let v₀ : S := ⟨v₀_raw, hSℓ hv₀_mem⟩
  obtain ⟨a₀, hβ_const⟩ := eq_constCoind_of_doubleCoset_const hW_actA Quotient.out
    DoubleCoset.out_eq' (e • b_v v₀) fun D ↦
      eq_of_forall_mackey_res_exists hℓ2 hSfin hSℓ n W hW_open jL hL_fix τ_std
        ModPadicTateTwist.val (fun _ _ ↦ ModPadicTateTwist.ext)
        (fun v d ↦ (e • b_v v).1 (Quotient.out d)⁻¹) hmackey v₀ D (DoubleCoset.mk (R_v v₀) W 1)
  exact nsmul_eq_zero_of_coindQuotient_lift hdelta_c (hb_proj v₀)
    ⟨constCoind G a₀, constCoind_mem_H0 a₀⟩ hβ_const

private theorem nsmul_sha1_modPadicTateTwist_typeZero {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSfin : S.Finite) (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (i : ℤ) (e : ℕ)
    (he : ∀ y : H2 (unramifiedOutsideGaloisGroup F S)
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n i), e • y = 0)
    {x : H1 (unramifiedOutsideGaloisGroup F S)
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i))}
    (hx : x ∈ unramifiedOutsideModTateShafarevich ℓ F S hSℓ n (1 - i)) :
    e • x = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · exact Subsingleton.elim _ 0
  let G := unramifiedOutsideGaloisGroup F S
  let χ := unramifiedOutsideCyclotomicChar ℓ F S hSℓ
  let A := ModPadicTateTwist χ n (1 - i)
  let x_inst37 : NeZero (ℓ ^ n) := ⟨(pow_pos hℓ.out.pos n).ne'⟩
  let c_x : Z1 G A := Quotient.out x
  have hc_x_class : (c_x : H1 G A) = x := Quotient.out_eq' x
  have hc_x_one : c_x.1 1 = 0 := by
    have hd := congrFun (d1_apply_eq_zero_iff.mpr (mem_Z1_iff.mp c_x.2).2) (1, 1)
    rw [d1_apply, mul_one, one_smul] at hd
    exact eq_of_sub_eq_zero (by
      abel_nf at hd ⊢
      exact hd)
  have hnhds1 : {g : G | c_x.1 g = 0} ∈ 𝓝 (1 : G) :=
    ((isOpen_discrete ({0} : Set A)).preimage (mem_Z1_iff.mp c_x.2).1).mem_nhds hc_x_one
  rw [krullTopology_mem_nhds_one_iff] at hnhds1
  obtain ⟨E₁, _, hE₁_sub⟩ := hnhds1
  have hnhds2 : {g : G | g • (⟨1⟩ : ModPadicTateTwist χ n 1) = ⟨1⟩} ∈ 𝓝 (1 : G) :=
    ((isOpen_discrete ({⟨1⟩} : Set (ModPadicTateTwist χ n 1))).preimage
      (continuous_id.smul continuous_const)).mem_nhds (one_smul G _)
  rw [krullTopology_mem_nhds_one_iff] at hnhds2
  obtain ⟨E₂, _, hE₂_sub⟩ := hnhds2
  let E₁₂ : IntermediateField F (↥(unramifiedOutsideMaximalField F S)) := E₁ ⊔ E₂
  let E := IntermediateField.normalClosure F E₁₂ (↥(unramifiedOutsideMaximalField F S))
  have h_inst38 : FiniteDimensional F E :=
    normalClosure.is_finiteDimensional F E₁₂ (↥(unramifiedOutsideMaximalField F S))
  have h_inst39 : IsGalois F E :=
    { to_isSeparable := Algebra.IsSeparable.of_integral F E
      to_normal := normalClosure.normal F E₁₂ (↥(unramifiedOutsideMaximalField F S)) }
  have h_inst40 : NumberField E := NumberField.of_module_finite F E
  have hE₁_le : E₁ ≤ E := le_sup_left.trans (IntermediateField.le_normalClosure E₁₂)
  have hE₂_le : E₂ ≤ E := le_sup_right.trans (IntermediateField.le_normalClosure E₁₂)
  let W : Subgroup G := E.fixingSubgroup
  have hW_open : IsOpen (W : Set G) := E.fixingSubgroup_isOpen
  have h_inst41 : W.FiniteIndex := ⟨by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index (F := F)]
    exact Module.finrank_pos.ne'⟩
  rw [← hc_x_class]
  exact poitouTate_annihilation_of_galoisSubfield hℓ2 hSfin hSℓ i e he W hW_open E.val
    (fun _ ↦ Iff.rfl) (fun w ↦ by
      have hw := congrArg ModPadicTateTwist.val
        (hE₂_sub (IntermediateField.fixingSubgroup_antitone hE₂_le w.2))
      rwa [ModPadicTateTwist.val_smul, zpow_one, mul_one] at hw)
    c_x (fun w ↦ hE₁_sub (IntermediateField.fixingSubgroup_antitone hE₁_le w.2))
    (hc_x_class.symm ▸ hx)

private theorem exists_shrink_adicCompletion_algClosure_equiv {F₀ : Type} [Field F₀]
    [NumberField F₀] {F : Type u} [Field F] [NumberField F] (eF : F₀ ≃+* F)
    (v₀ : HeightOneSpectrum (𝓞 F₀)) :
    ∃ (eComp : v₀.adicCompletion F₀ ≃+*
        (comapPlaceOfRingEquiv eF.symm v₀).adicCompletion F)
      (eBarComp : AlgebraicClosure (v₀.adicCompletion F₀) ≃+*
        AlgebraicClosure ((comapPlaceOfRingEquiv eF.symm v₀).adicCompletion F)),
      (∀ a₀ : F₀, eComp (algebraMap F₀ (v₀.adicCompletion F₀) a₀) =
        algebraMap F ((comapPlaceOfRingEquiv eF.symm v₀).adicCompletion F) (eF a₀)) ∧
      ∀ z : v₀.adicCompletion F₀,
        eBarComp (algebraMap (v₀.adicCompletion F₀) (AlgebraicClosure (v₀.adicCompletion F₀)) z) =
          algebraMap ((comapPlaceOfRingEquiv eF.symm v₀).adicCompletion F)
            (AlgebraicClosure ((comapPlaceOfRingEquiv eF.symm v₀).adicCompletion F))
            (eComp z) := by
  let v : HeightOneSpectrum (𝓞 F) := comapPlaceOfRingEquiv eF.symm v₀
  have hval_eq : ∀ a₀ : F₀, v.valuation F (eF a₀) = v₀.valuation F₀ a₀ := fun a₀ ↦ by
    have hring : (IsFractionRing.ringEquivOfRingEquiv (RingOfIntegers.mapRingEquiv eF) :
        F₀ ≃+* F) = eF := by
      apply RingEquiv.toRingHom_injective
      refine IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 F₀)) (S := F₀) (RingHom.ext fun _ ↦ ?_)
      simp
    have hideal : v.asIdeal = Ideal.map (RingOfIntegers.mapRingEquiv eF) v₀.asIdeal := by
      ext r
      rw [Ideal.mem_map_iff_of_surjective _ (RingOfIntegers.mapRingEquiv eF).surjective]
      change (RingOfIntegers.mapRingEquiv eF.symm) r ∈ v₀.asIdeal ↔ _
      refine ⟨fun hm ↦ ⟨(RingOfIntegers.mapRingEquiv eF.symm) r, hm,
        RingOfIntegers.ext (eF.apply_symm_apply r.1)⟩, ?_⟩
      rintro ⟨r₀, hr₀, rfl⟩
      rwa [show (RingOfIntegers.mapRingEquiv eF.symm)
        ((RingOfIntegers.mapRingEquiv eF) r₀) = r₀ from
          RingOfIntegers.ext (eF.symm_apply_apply r₀.1)]
    rw [← valuation_ringEquivOfRingEquiv (K := F₀) (K' := F)
      (RingOfIntegers.mapRingEquiv eF) hideal a₀, hring]
  let eComp : v₀.adicCompletion F₀ ≃+* v.adicCompletion F := adicCompletionCongr v₀ v eF hval_eq
  let x_inst42 : Algebra (v₀.adicCompletion F₀) (AlgebraicClosure (v.adicCompletion F)) :=
    ((algebraMap (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F))).comp
      eComp.toRingHom).toAlgebra
  have h_inst43 : Algebra.IsAlgebraic (v₀.adicCompletion F₀) (AlgebraicClosure (v.adicCompletion
      F)) :=
    ⟨fun z ↦ by
      obtain ⟨p, hp_ne, hpz⟩ := Algebra.IsAlgebraic.isAlgebraic (R := v.adicCompletion F) z
      refine ⟨p.map eComp.symm.toRingHom,
        (Polynomial.map_ne_zero_iff eComp.symm.injective).mpr hp_ne, ?_⟩
      have hmap : (p.map eComp.symm.toRingHom).map
          (algebraMap (v₀.adicCompletion F₀) (AlgebraicClosure (v.adicCompletion F))) =
          p.map (algebraMap (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F))) := by
        rw [Polynomial.map_map]
        ext k
        simp only [Polynomial.coeff_map, RingHom.comp_apply]
        change algebraMap (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F))
          (eComp (eComp.symm (p.coeff k))) = _
        rw [eComp.apply_symm_apply]
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hmap,
        ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
      exact hpz⟩
  have h_inst44 : IsAlgClosure (v₀.adicCompletion F₀) (AlgebraicClosure (v.adicCompletion F)) :=
    { isAlgClosed := inferInstance, isAlgebraic := inferInstance }
  let eBarComp := (IsAlgClosure.equiv (v₀.adicCompletion F₀)
    (AlgebraicClosure (v₀.adicCompletion F₀)) (AlgebraicClosure (v.adicCompletion F)))
  exact ⟨eComp, eBarComp.toRingEquiv, fun a₀ ↦ by simp [eComp, v], fun z ↦ eBarComp.commutes z⟩

private theorem exists_shrink_local_conj_map {F₀ : Type} [Field F₀] [NumberField F₀]
    {F : Type u} [Field F] [NumberField F] (eF : F₀ ≃+* F)
    (eBar : AlgebraicClosure F₀ ≃+* AlgebraicClosure F)
    (heBar : ∀ c : F₀, eBar (algebraMap F₀ (AlgebraicClosure F₀) c) =
      algebraMap F (AlgebraicClosure F) (eF c))
    {S₀ : Set (HeightOneSpectrum (𝓞 F₀))} {S : Set (HeightOneSpectrum (𝓞 F))}
    (eG : unramifiedOutsideGaloisGroup F₀ S₀ ≃ₜ* unramifiedOutsideGaloisGroup F S)
    (hlift_abs : ∀ σ₀ : Field.absoluteGaloisGroup F₀, ∃ σ : Field.absoluteGaloisGroup F,
      (∀ z : AlgebraicClosure F₀, eBar ((galAut σ₀) z) = (galAut σ) (eBar z)) ∧
      unramifiedOutsideMk F S σ = eG (unramifiedOutsideMk F₀ S₀ σ₀))
    (v₀ : HeightOneSpectrum (𝓞 F₀)) :
    ∃ g_conj : unramifiedOutsideGaloisGroup F S,
      ∀ h₀ : Field.absoluteGaloisGroup (v₀.adicCompletion F₀),
        ∃ h : Field.absoluteGaloisGroup ((comapPlaceOfRingEquiv eF.symm v₀).adicCompletion F),
          eG (unramifiedOutsideMk F₀ S₀
            (Field.absoluteGaloisGroup.map (algebraMap F₀ (v₀.adicCompletion F₀)) h₀)) =
            g_conj⁻¹ * unramifiedOutsideMk F S
              (Field.absoluteGaloisGroup.map
                (algebraMap F ((comapPlaceOfRingEquiv eF.symm v₀).adicCompletion F)) h) *
                g_conj := by
  let v : HeightOneSpectrum (𝓞 F) := comapPlaceOfRingEquiv eF.symm v₀
  obtain ⟨eComp, eBarComp, heComp_alg, heBarComp⟩ :=
    exists_shrink_adicCompletion_algClosure_equiv eF v₀
  obtain ⟨j₀, hj₀_alg, hj₀_comm⟩ :=
    exists_algClosure_lift_map (algebraMap F₀ (v₀.adicCompletion F₀))
  obtain ⟨j₁, hj₁_alg, hj₁_comm⟩ := exists_algClosure_lift_map (algebraMap F (v.adicCompletion F))
  let x_inst45 : Algebra F₀ (AlgebraicClosure (v.adicCompletion F)) :=
    ((algebraMap F (AlgebraicClosure (v.adicCompletion F))).comp eF.toRingHom).toAlgebra
  let φ₁ : AlgebraicClosure F₀ →ₐ[F₀] AlgebraicClosure (v.adicCompletion F) :=
    { toRingHom := eBarComp.toRingHom.comp j₀
      commutes' := fun c₀ ↦ by
        change eBarComp (j₀ (algebraMap F₀ (AlgebraicClosure F₀) c₀)) =
          algebraMap F (AlgebraicClosure (v.adicCompletion F)) (eF c₀)
        rw [hj₀_alg, heBarComp, heComp_alg, ← IsScalarTower.algebraMap_apply F (v.adicCompletion F)
          (AlgebraicClosure (v.adicCompletion F))] }
  let φ₂ : AlgebraicClosure F₀ →ₐ[F₀] AlgebraicClosure (v.adicCompletion F) :=
    { toRingHom := j₁.comp eBar.toRingHom
      commutes' := fun c₀ ↦ by
        change j₁ (eBar (algebraMap F₀ (AlgebraicClosure F₀) c₀)) =
          algebraMap F (AlgebraicClosure (v.adicCompletion F)) (eF c₀)
        rw [heBar, hj₁_alg, ← IsScalarTower.algebraMap_apply F (v.adicCompletion F)
          (AlgebraicClosure (v.adicCompletion F))] }
  obtain ⟨γ₀, hγ₀⟩ := AlgHom.exists_comp_eq_of_normal φ₂ φ₁
  let γ₀_abs : Field.absoluteGaloisGroup F₀ := γ₀
  let g_conj := eG (unramifiedOutsideMk F₀ S₀ γ₀_abs)
  refine ⟨g_conj, fun h₀ ↦ ?_⟩
  let h : Field.absoluteGaloisGroup (v.adicCompletion F) :=
    { eBarComp.symm.trans ((galAut h₀).toRingEquiv.trans eBarComp) with
      commutes' := fun c ↦ by
        change eBarComp ((galAut h₀) (eBarComp.symm
          (algebraMap (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F)) c))) = _
        have hc0 : eBarComp.symm (algebraMap (v.adicCompletion F)
            (AlgebraicClosure (v.adicCompletion F)) c) =
            algebraMap (v₀.adicCompletion F₀) (AlgebraicClosure (v₀.adicCompletion F₀))
              (eComp.symm c) := eBarComp.injective (by
          rw [eBarComp.apply_symm_apply, heBarComp, eComp.apply_symm_apply])
        rw [hc0, (galAut h₀).commutes, heBarComp, eComp.apply_symm_apply] }
  let σ₀ := Field.absoluteGaloisGroup.map (algebraMap F₀ (v₀.adicCompletion F₀)) h₀
  let σ_h := Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) h
  obtain ⟨σ_lhs, hσ_lhs_comm, hσ_lhs_mk⟩ := hlift_abs (γ₀_abs * σ₀)
  obtain ⟨σ_γ, hσ_γ_comm, hσ_γ_mk⟩ := hlift_abs γ₀_abs
  have hσ_eq : σ_lhs = σ_h * σ_γ := AlgEquiv.ext fun w ↦ j₁.injective <| by
    obtain ⟨z, rfl⟩ := eBar.surjective w
    have hφ_eq : ∀ u : AlgebraicClosure F₀, j₁ (eBar (γ₀ u)) = eBarComp (j₀ u) :=
      fun u ↦ DFunLike.congr_fun hγ₀ u
    have hlhs : j₁ ((galAut σ_lhs) (eBar z)) = eBarComp ((galAut h₀) (j₀ z)) := by
      rw [← hσ_lhs_comm z]
      change j₁ (eBar (γ₀ ((galAut σ₀) z))) = _
      rw [hφ_eq, hj₀_comm h₀ z]
    have hrhs : j₁ ((galAut (σ_h * σ_γ)) (eBar z)) = eBarComp ((galAut h₀) (j₀ z)) := by
      change j₁ ((galAut σ_h) ((galAut σ_γ) (eBar z))) = _
      rw [← hσ_γ_comm z, hj₁_comm h (eBar ((galAut γ₀_abs) z))]
      change eBarComp ((galAut h₀) (eBarComp.symm (j₁ (eBar (γ₀ z))))) = _
      rw [hφ_eq z, eBarComp.symm_apply_apply]
    exact hlhs.trans hrhs.symm
  refine ⟨h, ?_⟩
  rw [mul_assoc]
  refine eq_inv_mul_of_mul_eq ?_
  dsimp only [g_conj]
  rw [← map_mul, ← map_mul, ← hσ_lhs_mk, hσ_eq, map_mul, hσ_γ_mk]

private theorem mem_modSha_shrink_pullback {ℓ : ℕ} [Fact ℓ.Prime] {F₀ : Type} [Field F₀]
    [NumberField F₀] {F : Type u} [Field F] [NumberField F] (eF : F₀ ≃+* F)
    (eBar : AlgebraicClosure F₀ ≃+* AlgebraicClosure F)
    (heBar : ∀ c : F₀, eBar (algebraMap F₀ (AlgebraicClosure F₀) c) =
      algebraMap F (AlgebraicClosure F) (eF c))
    {S₀ : Set (HeightOneSpectrum (𝓞 F₀))} {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS₀ℓ : primesAboveSet F₀ ℓ ⊆ S₀) (hSℓ : primesAboveSet F ℓ ⊆ S)
    (hS_bwd : ∀ v₀ : HeightOneSpectrum (𝓞 F₀), v₀ ∈ S₀ ↔ comapPlaceOfRingEquiv eF.symm v₀ ∈ S)
    (eG : unramifiedOutsideGaloisGroup F₀ S₀ ≃ₜ* unramifiedOutsideGaloisGroup F S)
    (hlift_abs : ∀ σ₀ : Field.absoluteGaloisGroup F₀, ∃ σ : Field.absoluteGaloisGroup F,
      (∀ z : AlgebraicClosure F₀, eBar ((galAut σ₀) z) = (galAut σ) (eBar z)) ∧
      unramifiedOutsideMk F S σ = eG (unramifiedOutsideMk F₀ S₀ σ₀))
    (hχ_eq : ∀ g₀ : unramifiedOutsideGaloisGroup F₀ S₀,
      unramifiedOutsideCyclotomicChar ℓ F S hSℓ (eG g₀) =
        unramifiedOutsideCyclotomicChar ℓ F₀ S₀ hS₀ℓ g₀) (n : ℕ) (j : ℤ)
    {x : H1 (unramifiedOutsideGaloisGroup F S)
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n j)}
    (hx : x ∈ unramifiedOutsideModTateShafarevich ℓ F S hSℓ n j) :
    explicitMap1 (unramifiedOutsideGaloisGroup F S) _ (unramifiedOutsideGaloisGroup F₀ S₀) _
      (ContinuousMonoidHom.toContinuousMonoidHom eG)
      ({ toFun := fun a ↦ ⟨a.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
        ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n j →+
          ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F₀ S₀ hS₀ℓ) n j)
      continuous_of_discreteTopology
      (fun g₀ a ↦ ModPadicTateTwist.ext <| by
        dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [ModPadicTateTwist.val_smul, ModPadicTateTwist.val_smul]
        change (((unramifiedOutsideCyclotomicChar ℓ F S hSℓ (eG g₀) ^ j : ℤ_[ℓ]ˣ) :
            ℤ_[ℓ]).toZModPow n) * a.val = _
        rw [hχ_eq g₀]) x ∈
      unramifiedOutsideModTateShafarevich ℓ F₀ S₀ hS₀ℓ n j := by
  let fModInv : ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n j →+
      ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F₀ S₀ hS₀ℓ) n j :=
    { toFun := fun a ↦ ⟨a.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let G := unramifiedOutsideGaloisGroup F S
  let χ := unramifiedOutsideCyclotomicChar ℓ F S hSℓ
  rw [mem_unramifiedOutsideModTateShafarevich_iff]
  intro ⟨v₀, hv₀⟩
  let v : HeightOneSpectrum (𝓞 F) := comapPlaceOfRingEquiv eF.symm v₀
  obtain ⟨g_conj, hconj_map⟩ := exists_shrink_local_conj_map eF eBar heBar eG hlift_abs v₀
  have hsha_v :=
    (mem_unramifiedOutsideModTateShafarevich_iff ℓ F S hSℓ n j x).mp hx ⟨v, (hS_bwd v₀).mp hv₀⟩
  induction x using QuotientAddGroup.induction_on with
  | _ cx =>
    rw [explicitMap1_mk, explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff]
    rw [explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hsha_v
    obtain ⟨a_v, ha_v⟩ := hsha_v
    have hcx_mul : ∀ g₁ g₂ : G, cx.1 (g₁ * g₂) = cx.1 g₁ + g₁ • cx.1 g₂ := fun g₁ g₂ ↦
      ((mem_Z1_iff.mp cx.2).2 g₁ g₂).trans (add_comm _ _)
    have hcx_inv : ∀ g : G, cx.1 g⁻¹ = -(g⁻¹ • cx.1 g) := fun g ↦ by
      have h1 : cx.1 1 = 0 := by
        have h11 := hcx_mul 1 1
        rw [mul_one, one_smul] at h11
        exact add_eq_left.mp h11.symm
      have h2 := hcx_mul g⁻¹ g
      rw [inv_mul_cancel, h1] at h2
      exact eq_neg_of_add_eq_zero_left h2.symm
    let a_F : ModPadicTateTwist χ n j := ⟨a_v.val⟩
    let b_F : ModPadicTateTwist χ n j := g_conj⁻¹ • (a_F + cx.1 g_conj)
    refine ⟨⟨b_F.val⟩, fun h₀ ↦ ?_⟩
    obtain ⟨h, hconj_eq⟩ := hconj_map h₀
    let σ₀ := Field.absoluteGaloisGroup.map (algebraMap F₀ (v₀.adicCompletion F₀)) h₀
    let σ_h := Field.absoluteGaloisGroup.map (algebraMap F (v.adicCompletion F)) h
    let ψ₀_h₀ : G := eG (unramifiedOutsideMk F₀ S₀ σ₀)
    let ψ_h : G := unramifiedOutsideMk F S σ_h
    have ha_F_eq : cx.1 ψ_h = ψ_h • a_F - a_F := ModPadicTateTwist.ext <| by
      have hh := congrArg ModPadicTateTwist.val (ha_v h)
      rw [cocyclesMap1_apply] at hh
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hh
      have hh' : (cx.1 ψ_h).val = (h • a_v - a_v).val := hh.symm
      rw [hh']
      simp only [ModPadicTateTwist.val_sub, ModPadicTateTwist.val_smul, ψ_h, σ_h,
        unramifiedOutsideCyclotomicChar_mk, localCyclotomicCharacter_map,
        continuousLocalCyclotomicCharacter_apply, a_F]
    have hcomm_inv : g_conj⁻¹ * ψ_h = ψ₀_h₀ * g_conj⁻¹ := by
      dsimp only [ψ₀_h₀, ψ_h, σ₀, σ_h]
      rw [hconj_eq, mul_assoc, mul_inv_cancel, mul_one]
    have hcx_ψ₀ : cx.1 ψ₀_h₀ = ψ₀_h₀ • b_F - b_F := by
      conv_lhs =>
        dsimp only [ψ₀_h₀, σ₀]
        rw [hconj_eq]
      rw [mul_assoc, hcx_mul, hcx_inv, hcx_mul, ha_F_eq, smul_add, smul_sub,
        ← mul_smul, ← mul_smul, hcomm_inv, mul_smul]
      dsimp only [b_F]
      rw [smul_add, smul_add, mul_smul]
      abel
    refine ModPadicTateTwist.ext ?_
    let b_loc : ModPadicTateTwist
        (continuousLocalCyclotomicCharacter ℓ (v₀.adicCompletion F₀)) n j := ⟨b_F.val⟩
    change (h₀ • b_loc - b_loc).val = _
    rw [cocyclesMap1_apply, cocyclesMap1_apply]
    dsimp only [fModInv, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ContinuousMonoidHom.coe_comp,
      Function.comp_apply]
    change (h₀ • b_loc - b_loc).val = (cx.1 ψ₀_h₀).val
    rw [congrArg ModPadicTateTwist.val hcx_ψ₀, ModPadicTateTwist.val_sub,
      ModPadicTateTwist.val_sub, ModPadicTateTwist.val_smul _ n j h₀ b_loc,
      ModPadicTateTwist.val_smul χ n j ψ₀_h₀ b_F]
    dsimp only [ψ₀_h₀, σ₀, b_loc, χ]
    rw [hχ_eq, unramifiedOutsideCyclotomicChar_mk,
      localCyclotomicCharacter_map, continuousLocalCyclotomicCharacter_apply]

/-- **Finite-level Poitou–Tate Shafarevich exponent transfer**: any $e \in \mathbb{N}$ annihilating
$H^2_{\mathrm{cont}}(G_{F, S}, (\mathbb{Z} / \ell^n \mathbb{Z})(i))$ annihilates
$\Sha^1(\mathcal{O}_{F, S}, (\mathbb{Z} / \ell^n \mathbb{Z})(1 - i))$ for odd $\ell \ne 2$. -/
theorem nsmul_sha1_modPadicTateTwist_eq_zero_of_nsmul_h2 {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSfin : S.Finite) (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (i : ℤ) (e : ℕ)
    (he : ∀ y : H2 (unramifiedOutsideGaloisGroup F S)
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n i), e • y = 0)
    {x : H1 (unramifiedOutsideGaloisGroup F S)
      (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n (1 - i))}
    (hx : x ∈ unramifiedOutsideModTateShafarevich ℓ F S hSℓ n (1 - i)) :
    e • x = 0 := by
  obtain ⟨F₀, _, _, eF, eBar, S₀, hS₀ℓ, eG, heBar, hS_bwd, _, hlift_abs, hχ_eq⟩ :=
    exists_shrink_unramifiedOutsideEquiv F S hSℓ
  let G₀ := unramifiedOutsideGaloisGroup F₀ S₀
  let G := unramifiedOutsideGaloisGroup F S
  let χ₀ := unramifiedOutsideCyclotomicChar ℓ F₀ S₀ hS₀ℓ
  let χ := unramifiedOutsideCyclotomicChar ℓ F S hSℓ
  have hS₀_fin : S₀.Finite := by
    refine (hSfin.image (comapPlaceOfRingEquiv eF)).subset fun v₀ hv₀ ↦ ?_
    refine ⟨_, (hS_bwd v₀).mp hv₀, HeightOneSpectrum.ext (Ideal.ext fun r₀ ↦ ?_)⟩
    change (RingOfIntegers.mapRingEquiv eF.symm)
      ((RingOfIntegers.mapRingEquiv eF) r₀) ∈ v₀.asIdeal ↔ r₀ ∈ v₀.asIdeal
    have hr : (RingOfIntegers.mapRingEquiv eF.symm)
        ((RingOfIntegers.mapRingEquiv eF) r₀) = r₀ :=
      RingOfIntegers.ext (eF.symm_apply_apply r₀.1)
    rw [hr]
  let eMod (k : ℤ) : ModPadicTateTwist χ₀ n k ≃+ ModPadicTateTwist χ n k :=
    { toFun := fun a ↦ ⟨a.val⟩, invFun := fun a ↦ ⟨a.val⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hfMod_smul (k : ℤ) : ∀ (g : G) (a : ModPadicTateTwist χ₀ n k),
      eMod k (eG.symm g • a) = g • eMod k a := fun g a ↦ ModPadicTateTwist.ext <| by
    dsimp only [eMod, AddEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [ModPadicTateTwist.val_smul, ModPadicTateTwist.val_smul, ← hχ_eq (eG.symm g),
      eG.apply_symm_apply]
  have hfModInv_smul (k : ℤ) : ∀ (g₀ : G₀) (a : ModPadicTateTwist χ n k),
      (eMod k).symm (eG g₀ • a) = g₀ • (eMod k).symm a := fun g₀ a ↦ ModPadicTateTwist.ext <| by
    change (⟨(eG g₀ • a).val⟩ : ModPadicTateTwist χ₀ n k).val =
      (g₀ • (⟨a.val⟩ : ModPadicTateTwist χ₀ n k)).val
    rw [ModPadicTateTwist.val_smul, ModPadicTateTwist.val_smul, hχ_eq g₀]
  let h2Equiv := explicitMap2Equiv G₀ _ G _ eG.symm (eMod i)
    continuous_of_discreteTopology continuous_of_discreteTopology (hfMod_smul i)
  have he₀ : ∀ y₀ : H2 G₀ (ModPadicTateTwist χ₀ n i), e • y₀ = 0 := fun y₀ ↦
    h2Equiv.injective ((map_nsmul h2Equiv.toAddMonoidHom e y₀).trans
      ((he (h2Equiv y₀)).trans h2Equiv.map_zero.symm))
  let h1Equiv := explicitMap1Equiv G _ G₀ _ eG (eMod (1 - i)).symm
    continuous_of_discreteTopology continuous_of_discreteTopology (hfModInv_smul (1 - i))
  have hx₀_sha : h1Equiv x ∈ unramifiedOutsideModTateShafarevich ℓ F₀ S₀ hS₀ℓ n (1 - i) := by
    rw [explicitMap1Equiv_apply]
    exact mem_modSha_shrink_pullback eF eBar heBar hS₀ℓ hSℓ hS_bwd eG hlift_abs hχ_eq n (1 - i) hx
  exact h1Equiv.injective ((map_nsmul h1Equiv.toAddMonoidHom e x).trans
    ((nsmul_sha1_modPadicTateTwist_typeZero hℓ2 hS₀_fin hS₀ℓ n i e he₀ hx₀_sha).trans
      h1Equiv.map_zero.symm))
end PoitouTateTransfer
end PaperLib.NumberTheory.Iwasawa
end
