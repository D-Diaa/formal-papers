module

public import PaperLib.AlgebraicGeometry.ArtinModuli.VersalAlgebraize
public import PaperLib.AlgebraicGeometry.ArtinModuli.WeierstrassLift

import PaperLib.AlgebraicGeometry.ArtinModuli.NeronDesing

/-!
# Artin's Approximation Theorem Over Henselian Local Polynomial Rings

Proves Artin's (1969) approximation theorem for Henselian local polynomial rings over unramified
discrete valuation rings and deduces the étale-neighbourhood approximation property
`ArtinApproxProp` over unramified Cohen rings.

## Main declarations

- `TauCeti.AlgebraicGeometry.artin_approx_henselPolyRing`: by induction on `n : ℕ`, every finite
  polynomial system over `henselPolyRing V n` admitting a formal power series solution over
  `MvPowerSeries (Fin n) Λ` admits an exact solution in `henselPolyRing V n` congruent modulo
  `maximalIdeal ^ c`.
  - Base case `n = 0`: reduces to a polynomial system over `V` (`reduce_hensel_system_to_poly`),
    applies Néron `p`-desingularization for DVRs (`neron_p_desingularization_dvr`), and lifts via
    `hensel_newton_unit_det`.
  - Inductive step `n → n + 1`: reduces via `reduce_hensel_system_to_poly`, applies
    `neron_p_desingularization_polySeries`, performs a Nagata coordinate change
    (`exists_nagata_weierstrass_regular`) to make the Jacobian minor Weierstrass-regular, applies
    Weierstrass preparation (`PowerSeries.exists_isWeierstrassFactorization`), and lifts via
    `hensel_newton_unit_det` (degree `0`) or `hensel_step_weierstrass_lift` (degree `≥ 1`).
- `TauCeti.AlgebraicGeometry.artinApproxProp_holds`: instantiates `ArtinApproxProp.{u}` by lifting
  a finite-presentation solution from `henselPolyRing C.dvr d` to an étale neighbourhood via
  `TauCeti.Henselization.exists_stage_family` and `henselization_exists_stage_kill_finset`.
-/

@[expose] public section

open IsLocalRing

universe u

namespace TauCeti.AlgebraicGeometry

section ApproxHelpers

private theorem residueField_map_surjective_of_dvr
    {V Λ : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra V Λ]
    [IsLocalHom (algebraMap V Λ)] (ϖ : V) (hϖΛ : Irreducible (algebraMap V Λ ϖ))
    (hres : ∀ b : Λ, ∃ a : V, algebraMap V Λ ϖ ∣ b - algebraMap V Λ a) :
    Function.Surjective (IsLocalRing.ResidueField.map (algebraMap V Λ)) := by
  have hmaxΛ : maximalIdeal Λ = Ideal.span ({algebraMap V Λ ϖ} : Set Λ) :=
    (IsLocalRing.eq_maximalIdeal (PrincipalIdealRing.isMaximal_of_irreducible hϖΛ)).symm
  intro y
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨a, ha⟩ := hres b
  refine ⟨IsLocalRing.residue V a, ?_⟩
  rw [IsLocalRing.ResidueField.map_residue]
  change Ideal.Quotient.mk (maximalIdeal Λ) (algebraMap V Λ a) =
    Ideal.Quotient.mk (maximalIdeal Λ) b
  exact (Ideal.Quotient.eq.mpr (by rw [hmaxΛ]; exact Ideal.mem_span_singleton.mpr ha)).symm

private theorem exists_not_mem_maximalIdeal_pow_of_ne_zero {S : Type*} [CommRing S]
    [IsLocalRing S] [IsHausdorff (maximalIdeal S) S] {x : S} (hx : x ≠ 0) :
    ∃ c₀ : ℕ, x ∉ maximalIdeal S ^ c₀ := by
  by_contra hall
  push Not at hall
  apply hx
  refine IsHausdorff.haus' (I := maximalIdeal S) x fun n ↦ ?_
  rw [SModEq.zero]
  have htop : (maximalIdeal S ^ n • (⊤ : Submodule S S) : Submodule S S) =
      maximalIdeal S ^ n := by
    change (maximalIdeal S ^ n : Ideal S) * (⊤ : Ideal S) = maximalIdeal S ^ n
    exact Ideal.mul_top _
  rw [htop]
  exact hall n

private theorem weierstrass_regular_of_nagata {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {n : ℕ}
    (f : MvPowerSeries (Fin (n + 1)) Λ) (mExp : Fin n → ℕ) (hmExp : ∀ i, 1 ≤ mExp i)
    (hreg : (MvPowerSeries.finSuccEquiv (IsLocalRing.ResidueField Λ) n
        (nagataPowerSeriesEquiv (IsLocalRing.ResidueField Λ) mExp hmExp
          (MvPowerSeries.map (IsLocalRing.residue Λ) f))).map
        MvPowerSeries.constantCoeff ≠ 0) :
    (MvPowerSeries.finSuccEquiv Λ n (nagataPowerSeriesEquiv Λ mExp hmExp f)).map
        (IsLocalRing.residue (MvPowerSeries (Fin n) Λ)) ≠ 0 := by
  let R_n := MvPowerSeries (Fin n) Λ
  let kΛ := IsLocalRing.ResidueField Λ
  let πΛ : Λ →+* kΛ := IsLocalRing.residue Λ
  let ρ : R_n →+* kΛ := πΛ.comp MvPowerSeries.constantCoeff
  have hker : ∀ g ∈ maximalIdeal R_n, ρ g = 0 := by
    intro g hg
    change πΛ (MvPowerSeries.constantCoeff g) = 0
    have hmem : MvPowerSeries.constantCoeff g ∈ maximalIdeal Λ := by
      rw [IsLocalRing.mem_maximalIdeal]
      intro hu
      exact ((IsLocalRing.mem_maximalIdeal _).mp hg)
        (MvPowerSeries.isUnit_iff_constantCoeff.mpr hu)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  let ψ : IsLocalRing.ResidueField R_n →+* kΛ :=
    Ideal.Quotient.lift (maximalIdeal R_n) ρ hker
  have hψ_comp : ∀ g : R_n, ψ (IsLocalRing.residue R_n g) = ρ g := fun _ ↦
    Ideal.Quotient.lift_mk (maximalIdeal R_n) ρ hker
  intro h0
  apply hreg
  apply PowerSeries.ext
  intro j
  rw [PowerSeries.coeff_map, map_zero, ← map_nagataPowerSeriesEquiv Λ πΛ mExp hmExp f,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_coeff_finSuccEquiv,
    MvPowerSeries.coeff_map, ← MvPowerSeries.coeff_coeff_finSuccEquiv,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hj := congrArg (fun p ↦ ψ (PowerSeries.coeff j p)) h0
  rw [PowerSeries.coeff_map, map_zero, map_zero, hψ_comp] at hj
  exact hj

private theorem not_map_residue_eq_zero_of_not_dvd_C
    {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    {ϖΛ : Λ} (hϖΛ : Irreducible ϖΛ) {n : ℕ} {f : MvPowerSeries (Fin n) Λ}
    (hndvd : ¬ MvPowerSeries.C ϖΛ ∣ f) :
    MvPowerSeries.map (IsLocalRing.residue Λ) f ≠ 0 := by
  have hmaxΛ : maximalIdeal Λ = Ideal.span ({ϖΛ} : Set Λ) :=
    (IsLocalRing.eq_maximalIdeal (PrincipalIdealRing.isMaximal_of_irreducible hϖΛ)).symm
  intro h0
  apply hndvd
  have hcoeff : ∀ α : Fin n →₀ ℕ, ϖΛ ∣ MvPowerSeries.coeff α f := fun α ↦ by
    have hα := congrArg (MvPowerSeries.coeff α) h0
    rw [MvPowerSeries.coeff_map, map_zero] at hα
    have hmem : MvPowerSeries.coeff α f ∈ maximalIdeal Λ :=
      Ideal.Quotient.eq_zero_iff_mem.mp hα
    rw [hmaxΛ, Ideal.mem_span_singleton] at hmem
    exact hmem
  choose c hc using hcoeff
  let g : MvPowerSeries (Fin n) Λ := c
  refine ⟨g, ?_⟩
  ext α
  rw [MvPowerSeries.coeff_C_mul]
  exact hc α

end ApproxHelpers

section MainArtinApproximation

/-- **Artin's Approximation Theorem over `henselPolyRing V n`**:
for a local homomorphism `algebraMap V Λ` of discrete valuation rings with `CharZero V`,
`maximalIdeal Λ`-adically complete `Λ`, a uniformizer `ϖ : V` whose image in `Λ` is irreducible,
finite residue field `V ⧸ (ϖ)`, and surjective residue map (`hres`), every finite system of
polynomial equations over `henselPolyRing V n` admitting a formal solution in
`MvPowerSeries (Fin n) Λ` admits an exact solution in `henselPolyRing V n` congruent to the formal
solution modulo `maximalIdeal (MvPowerSeries (Fin n) Λ) ^ c`. -/
theorem artin_approx_henselPolyRing
    {V Λ : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CharZero V]
    [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra V Λ]
    [IsLocalHom (algebraMap V Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    (ϖ : V) (hϖ : Irreducible ϖ) (hϖΛ : Irreducible (algebraMap V Λ ϖ))
    [Finite (V ⧸ Ideal.span ({ϖ} : Set V))]
    (hres : ∀ b : Λ, ∃ a : V, algebraMap V Λ ϖ ∣ b - algebraMap V Λ a)
    (n : ℕ) :
    ArtinApproxAt V Λ n := by
  classical
  have hres_surj : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap V Λ)) :=
    residueField_map_surjective_of_dvr ϖ hϖΛ hres
  induction n with
  | zero =>
    intro m N F yHat hF c
    obtain ⟨M', N', G, zHat, hG_hat, hG_back⟩ := reduce_hensel_system_to_poly F yHat hF
    let eP : MvPolynomial (Fin 0) V ≃+* V := (MvPolynomial.isEmptyAlgEquiv V (Fin 0)).toRingEquiv
    let eS : MvPowerSeries (Fin 0) Λ ≃+* Λ := (MvPowerSeries.isEmptyEquiv (Fin 0) Λ).toRingEquiv
    have heS_poly : ∀ p : MvPolynomial (Fin 0) V,
        eS (polyToSeries V Λ 0 p) = algebraMap V Λ (eP p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C r =>
        rw [polyToSeries_C]
        change MvPowerSeries.isEmptyEquiv (Fin 0) Λ (MvPowerSeries.C (algebraMap V Λ r)) =
          algebraMap V Λ (MvPolynomial.isEmptyAlgEquiv V (Fin 0) (MvPolynomial.C r))
        simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X _ j _ => exact Fin.elim0 j
    have heS_symm_alg : ∀ r : V,
        polyToSeries V Λ 0 (eP.symm r) = eS.symm (algebraMap V Λ r) := fun r ↦ by
      apply eS.injective
      rw [heS_poly, eP.apply_symm_apply, eS.apply_symm_apply]
    let y₀ : Fin (N + N') → Λ := fun ν ↦ eS (Fin.append yHat zHat ν)
    obtain ⟨M, h, hNM, zΛ, σ, gV, tV, hz_cast, hgV, hdetV, htV_unit, htV_loc⟩ :=
      neron_p_desingularization_dvr (algebraMap V Λ) ϖ hϖ hϖΛ hres y₀
    let zS : Fin M → MvPowerSeries (Fin 0) Λ := fun ν ↦ eS.symm (zΛ ν)
    let g : Fin h → MvPolynomial (Fin M) (MvPolynomial (Fin 0) V) :=
      fun i ↦ MvPolynomial.map eP.symm.toRingHom (gV i)
    let t : MvPolynomial (Fin M) (MvPolynomial (Fin 0) V) :=
      MvPolynomial.map eP.symm.toRingHom tV
    have heval_pull : ∀ Q : MvPolynomial (Fin M) V,
        MvPolynomial.eval₂Hom (polyToSeries V Λ 0) zS (MvPolynomial.map eP.symm.toRingHom Q) =
          eS.symm (MvPolynomial.eval₂Hom (algebraMap V Λ) zΛ Q) := by
      intro Q
      change _ = eS.symm.toRingHom _
      rw [MvPolynomial.eval₂Hom_map_hom, hom_eval₂Hom]
      have hcomp : (polyToSeries V Λ 0).comp eP.symm.toRingHom =
          eS.symm.toRingHom.comp (algebraMap V Λ) := RingHom.ext heS_symm_alg
      rw [hcomp]
      rfl
    have hgS : ∀ i : Fin h, MvPolynomial.eval₂Hom (polyToSeries V Λ 0) zS (g i) = 0 := fun i ↦ by
      rw [heval_pull, hgV i, map_zero]
    have hdetS : IsUnit (MvPolynomial.eval₂Hom (polyToSeries V Λ 0) zS
        (Matrix.det (Matrix.of fun i j : Fin h ↦ MvPolynomial.pderiv (σ j) (g i)))) := by
      have hmat : Matrix.det (Matrix.of fun i j : Fin h ↦ MvPolynomial.pderiv (σ j) (g i)) =
          MvPolynomial.map eP.symm.toRingHom
            (Matrix.det (Matrix.of fun i j : Fin h ↦ MvPolynomial.pderiv (σ j) (gV i))) := by
        rw [RingHom.map_det]
        congr 1; ext i j; simp [g, MvPolynomial.pderiv_map]
      rw [hmat, heval_pull]
      exact hdetV.map eS.symm.toRingHom
    have htS_unit : IsUnit (MvPolynomial.eval₂Hom (polyToSeries V Λ 0) zS t) := by
      rw [heval_pull]; exact htV_unit.map eS.symm.toRingHom
    let c' : ℕ := max c 1
    obtain ⟨w, hw_eq, hw_mod⟩ :=
      hensel_newton_unit_det ϖ hϖ hϖΛ hres_surj σ g zS hgS hdetS c'
    have ht_w_unit : IsUnit (MvPolynomial.eval₂Hom (polyToHensel V 0) w t) := by
      have hsub : henselToSeries V Λ 0 (MvPolynomial.eval₂Hom (polyToHensel V 0) w t) -
          MvPolynomial.eval₂Hom (polyToSeries V Λ 0) zS t ∈
          maximalIdeal (MvPowerSeries (Fin 0) Λ) ^ c' := by
        rw [hom_eval₂Hom, henselToSeries_comp_polyToHensel]
        exact eval₂Hom_sub_eval₂Hom_mem_ideal (polyToSeries V Λ 0) _ hw_mod t
      have hser_u : IsUnit (henselToSeries V Λ 0
          (MvPolynomial.eval₂Hom (polyToHensel V 0) w t)) := by
        have hsplit : henselToSeries V Λ 0 (MvPolynomial.eval₂Hom (polyToHensel V 0) w t) =
            MvPolynomial.eval₂Hom (polyToSeries V Λ 0) zS t +
            (henselToSeries V Λ 0 (MvPolynomial.eval₂Hom (polyToHensel V 0) w t) -
              MvPolynomial.eval₂Hom (polyToSeries V Λ 0) zS t) := by ring
        rw [hsplit]
        exact isUnit_add_mem_maximalIdeal htS_unit (Ideal.pow_le_self (by omega) hsub)
      exact isUnit_of_map_unit (henselToSeries V Λ 0) _ hser_u
    let evH : MvPolynomial (Fin M) V →+* henselPolyRing V 0 :=
      MvPolynomial.eval₂Hom ((polyToHensel V 0).comp eP.symm.toRingHom) w
    have hker_gV : Ideal.span (Set.range gV) ≤ RingHom.ker evH := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change MvPolynomial.eval₂Hom ((polyToHensel V 0).comp eP.symm.toRingHom) w (gV i) = 0
      rw [← MvPolynomial.eval₂Hom_map_hom]
      exact hw_eq i
    have hG_kill : ∀ j : Fin M',
        MvPolynomial.eval₂Hom (polyToHensel V 0) (fun k ↦ w (Fin.castLE hNM k)) (G j) = 0 := by
      intro j
      let qj : MvPolynomial (Fin M) V :=
        MvPolynomial.rename (Fin.castLE hNM) (MvPolynomial.map eP.toRingHom (G j))
      have hqj_zΛ : MvPolynomial.eval₂Hom (algebraMap V Λ) zΛ qj = 0 := by
        dsimp only [qj]
        rw [MvPolynomial.eval₂Hom_rename, MvPolynomial.eval₂Hom_map_hom]
        have hcomp : (algebraMap V Λ).comp eP.toRingHom =
            eS.toRingHom.comp (polyToSeries V Λ 0) :=
          RingHom.ext fun p ↦ (heS_poly p).symm
        have hvar : zΛ ∘ Fin.castLE hNM =
            fun k ↦ eS.toRingHom (Fin.append yHat zHat k) :=
          funext fun k ↦ hz_cast k
        rw [hcomp, hvar, ← hom_eval₂Hom, hG_hat j, map_zero]
      have hmem : tV * qj ∈ Ideal.span (Set.range gV) := htV_loc qj hqj_zΛ
      have h0 : evH tV * evH qj = 0 := by
        rw [← map_mul]
        exact RingHom.mem_ker.mp (hker_gV hmem)
      have htV_u : IsUnit (evH tV) := by
        have hEq : evH tV = MvPolynomial.eval₂Hom (polyToHensel V 0) w t :=
          (MvPolynomial.eval₂Hom_map_hom eP.symm.toRingHom w (polyToHensel V 0) tV).symm
        rwa [hEq]
      have hqj_0 : evH qj = 0 := by
        let u := htV_u.unit
        have hu : (u : henselPolyRing V 0) = evH tV := htV_u.unit_spec
        calc evH qj = 1 * evH qj := (one_mul _).symm
          _ = (↑u⁻¹ * ↑u) * evH qj := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          _ = ↑u⁻¹ * (evH tV * evH qj) := by rw [hu]; ring
          _ = 0 := by rw [h0, mul_zero]
      have hqj_eq : evH qj =
          MvPolynomial.eval₂Hom (polyToHensel V 0) (fun k ↦ w (Fin.castLE hNM k)) (G j) := by
        dsimp only [evH, qj]
        rw [MvPolynomial.eval₂Hom_rename, MvPolynomial.eval₂Hom_map_hom]
        have hcomp : ((polyToHensel V 0).comp eP.symm.toRingHom).comp eP.toRingHom =
            polyToHensel V 0 := by
          apply RingHom.ext; intro p; simp
        rw [hcomp]; rfl
      rwa [← hqj_eq]
    let y : Fin N → henselPolyRing V 0 := fun k ↦ w (Fin.castLE hNM (Fin.castAdd N' k))
    let zAux : Fin N' → henselPolyRing V 0 := fun k ↦ w (Fin.castLE hNM (Fin.natAdd N k))
    have happ : Fin.append y zAux = fun k ↦ w (Fin.castLE hNM k) := by
      funext k
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
      · simp [y]
      · simp [zAux]
    refine ⟨y, hG_back y zAux (fun j ↦ by rw [happ]; exact hG_kill j), fun k ↦ ?_⟩
    have h1 := hw_mod (Fin.castLE hNM (Fin.castAdd N' k))
    have hzS_k : zS (Fin.castLE hNM (Fin.castAdd N' k)) = yHat k := by
      dsimp only [zS]
      rw [hz_cast]
      dsimp only [y₀]
      rw [eS.symm_apply_apply, Fin.append_left]
    rw [hzS_k] at h1
    exact Ideal.pow_le_pow_right (le_max_left c 1) h1
  | succ n ih =>
    intro m N F yHat hF c
    let S := MvPowerSeries (Fin (n + 1)) Λ
    let R_n := MvPowerSeries (Fin n) Λ
    let A := henselPolyRing V (n + 1)
    have : IsDomain A := isDomain_henselPolyRing ϖ hϖ hϖΛ hres_surj (n + 1)
    have : IsAdicComplete (maximalIdeal S) S := isAdicComplete_mvPowerSeries_fin (n + 1)
    have : IsAdicComplete (maximalIdeal R_n) R_n := isAdicComplete_mvPowerSeries_fin n
    obtain ⟨M', N', G, zHat, hG_hat, hG_back⟩ := reduce_hensel_system_to_poly F yHat hF
    obtain ⟨M, h, hNM, z, σ, g, s₀, hz_cast, hg_ev, hdet_ndvd, hs₀_ne, hs₀_loc⟩ :=
      neron_p_desingularization_polySeries ϖ hϖ hϖΛ hres (n + 1) (Fin.append yHat zHat)
    let detP : MvPolynomial (Fin M) (MvPolynomial (Fin (n + 1)) V) :=
      Matrix.det (Matrix.of fun i j : Fin h ↦ MvPolynomial.pderiv (σ j) (g i))
    let Δ : S := MvPolynomial.eval₂Hom (polyToSeries V Λ (n + 1)) z detP
    -- Step 1: Make `Δ` Weierstrass-regular via a Nagata coordinate change.
    have hΔbar_ne : MvPowerSeries.map (IsLocalRing.residue Λ) Δ ≠ 0 :=
      not_map_residue_eq_zero_of_not_dvd_C hϖΛ hdet_ndvd
    obtain ⟨mExp, hmExp, hregBar⟩ := exists_nagata_weierstrass_regular (hf := hΔbar_ne)
    let eP := nagataPolyEquiv V mExp
    let eS := nagataPowerSeriesEquiv Λ mExp hmExp
    let eH := nagataHenselEquiv V mExp hmExp
    have heS_poly : ∀ p : MvPolynomial (Fin (n + 1)) V,
        eS (polyToSeries V Λ (n + 1) p) = polyToSeries V Λ (n + 1) (eP p) := fun p ↦ by
      rw [← henselToSeries_polyToHensel V Λ, ← henselToSeries_nagataHenselEquiv V mExp hmExp,
        nagataHenselEquiv_polyToHensel, henselToSeries_polyToHensel]
    let g' : Fin h → MvPolynomial (Fin M) (MvPolynomial (Fin (n + 1)) V) :=
      fun i ↦ MvPolynomial.map eP.toRingHom (g i)
    let s₀' : MvPolynomial (Fin M) (MvPolynomial (Fin (n + 1)) V) :=
      MvPolynomial.map eP.toRingHom s₀
    let z' : Fin M → S := fun ν ↦ eS (z ν)
    have heval_conj : ∀ Q : MvPolynomial (Fin M) (MvPolynomial (Fin (n + 1)) V),
        MvPolynomial.eval₂Hom (polyToSeries V Λ (n + 1)) z' (MvPolynomial.map eP.toRingHom Q) =
          eS (MvPolynomial.eval₂Hom (polyToSeries V Λ (n + 1)) z Q) := by
      intro Q
      change _ = eS.toRingHom _
      rw [MvPolynomial.eval₂Hom_map_hom, hom_eval₂Hom]
      have hcomp : (polyToSeries V Λ (n + 1)).comp eP.toRingHom =
          eS.toRingHom.comp (polyToSeries V Λ (n + 1)) :=
        RingHom.ext fun p ↦ (heS_poly p).symm
      rw [hcomp]; rfl
    have hg'_ev : ∀ i : Fin h, MvPolynomial.eval₂Hom (polyToSeries V Λ (n + 1)) z' (g' i) = 0 :=
      fun i ↦ by rw [heval_conj, hg_ev i, map_zero]
    let detP' : MvPolynomial (Fin M) (MvPolynomial (Fin (n + 1)) V) :=
      Matrix.det (Matrix.of fun i j : Fin h ↦ MvPolynomial.pderiv (σ j) (g' i))
    have hdetP'_eq : detP' = MvPolynomial.map eP.toRingHom detP := by
      dsimp only [detP', detP]
      rw [RingHom.map_det]
      congr 1; ext i j; simp [g', MvPolynomial.pderiv_map]
    have hΔ'_eq : MvPolynomial.eval₂Hom (polyToSeries V Λ (n + 1)) z' detP' = eS Δ := by
      rw [hdetP'_eq, heval_conj]
    have hs₀'_ne : MvPolynomial.eval₂Hom (polyToSeries V Λ (n + 1)) z' s₀' ≠ 0 := by
      rw [heval_conj]
      intro h0
      exact hs₀_ne (eS.injective (by simpa using h0))
    -- Step 2: Choose precision `c'` above both `c` and the vanishing order of `s₀'(z')`.
    obtain ⟨c₀, hc₀⟩ := exists_not_mem_maximalIdeal_pow_of_ne_zero hs₀'_ne
    let c' : ℕ := max (max c c₀) 1
    -- Step 3: Weierstrass preparation on `finSuccEquiv Λ n (eS Δ)` and lift to `w'`.
    have hreg : (MvPowerSeries.finSuccEquiv Λ n (eS Δ)).map (IsLocalRing.residue R_n) ≠ 0 :=
      weierstrass_regular_of_nagata Δ mExp hmExp hregBar
    obtain ⟨ω, u, Hfac⟩ := PowerSeries.exists_isWeierstrassFactorization hreg
    have hw'_ex : ∃ w' : Fin M → A,
        (∀ i : Fin h, MvPolynomial.eval₂Hom (polyToHensel V (n + 1)) w' (g' i) = 0) ∧
        ∀ ν : Fin M, henselToSeries V Λ (n + 1) (w' ν) - z' ν ∈ maximalIdeal S ^ c' := by
      by_cases hdeg : ω.natDegree = 0
      · have hω1 : ω = 1 :=
          Polynomial.eq_one_of_monic_natDegree_zero Hfac.isDistinguishedAt.monic hdeg
        have huΔ₁ : IsUnit (MvPowerSeries.finSuccEquiv Λ n (eS Δ)) := by
          rw [Hfac.eq_mul, hω1, Polynomial.coe_one, one_mul]
          exact Hfac.isUnit
        have huΔ' : IsUnit (MvPolynomial.eval₂Hom (polyToSeries V Λ (n + 1)) z' detP') := by
          rw [hΔ'_eq]
          have h1 := huΔ₁.map (MvPowerSeries.finSuccEquiv Λ n).symm.toRingHom
          simpa using h1
        exact hensel_newton_unit_det ϖ hϖ hϖΛ hres_surj σ g' z' hg'_ev huΔ' c'
      · have hpos : 1 ≤ ω.natDegree := Nat.one_le_iff_ne_zero.mpr hdeg
        have hfac' : MvPowerSeries.finSuccEquiv Λ n
            (MvPolynomial.eval₂Hom (polyToSeries V Λ (n + 1)) z' detP') =
            (ω : PowerSeries R_n) * u := by
          rw [hΔ'_eq]; exact Hfac.eq_mul
        exact hensel_step_weierstrass_lift ϖ hϖ hϖΛ hres_surj ih σ g' z' hg'_ev ω u
          Hfac.isDistinguishedAt hpos Hfac.isUnit hfac' c'
    obtain ⟨w', hw'_eq, hw'_mod⟩ := hw'_ex
    -- Step 4: Conjugate back via `eH.symm` and cancel `s₀(w) ≠ 0`.
    let w : Fin M → A := fun ν ↦ eH.symm (w' ν)
    have heH_eval : ∀ Q : MvPolynomial (Fin M) (MvPolynomial (Fin (n + 1)) V),
        eH (MvPolynomial.eval₂Hom (polyToHensel V (n + 1)) w Q) =
          MvPolynomial.eval₂Hom (polyToHensel V (n + 1)) w' (MvPolynomial.map eP.toRingHom Q) := by
      intro Q
      change eH.toRingHom _ = _
      rw [hom_eval₂Hom, MvPolynomial.eval₂Hom_map_hom]
      have hcomp : eH.toRingHom.comp (polyToHensel V (n + 1)) =
          (polyToHensel V (n + 1)).comp eP.toRingHom :=
        RingHom.ext fun p ↦ nagataHenselEquiv_polyToHensel V mExp hmExp p
      have hvar : (fun ν ↦ eH.toRingHom (w ν)) = w' :=
        funext fun ν ↦ eH.apply_symm_apply (w' ν)
      rw [hcomp, hvar]
    have hw_g : ∀ i : Fin h, MvPolynomial.eval₂Hom (polyToHensel V (n + 1)) w (g i) = 0 :=
      fun i ↦ eH.injective (by rw [heH_eval, map_zero]; exact hw'_eq i)
    have hw_mod : ∀ ν : Fin M, henselToSeries V Λ (n + 1) (w ν) - z ν ∈ maximalIdeal S ^ c' := by
      intro ν
      rw [map_maximalIdeal_pow_ringEquiv eS.toRingEquiv c']
      change eS (henselToSeries V Λ (n + 1) (w ν) - z ν) ∈ maximalIdeal S ^ c'
      rw [map_sub, ← henselToSeries_nagataHenselEquiv V mExp hmExp]
      have h1 : eH (w ν) = w' ν := eH.apply_symm_apply (w' ν)
      change henselToSeries V Λ (n + 1) (eH (w ν)) - z' ν ∈ maximalIdeal S ^ c'
      rw [h1]
      exact hw'_mod ν
    have hs₀_w_ne : MvPolynomial.eval₂Hom (polyToHensel V (n + 1)) w s₀ ≠ 0 := by
      intro h0
      have h0' : MvPolynomial.eval₂Hom (polyToHensel V (n + 1)) w' s₀' = 0 := by
        rw [← heH_eval, h0, map_zero]
      have hsub := eval₂Hom_sub_eval₂Hom_mem_ideal (polyToSeries V Λ (n + 1))
        (maximalIdeal S ^ c') hw'_mod s₀'
      have hser0 : MvPolynomial.eval₂Hom (polyToSeries V Λ (n + 1))
          (fun ν ↦ henselToSeries V Λ (n + 1) (w' ν)) s₀' = 0 := by
        have hc := hom_eval₂Hom (henselToSeries V Λ (n + 1)) (polyToHensel V (n + 1)) w' s₀'
        rw [henselToSeries_comp_polyToHensel] at hc
        rw [← hc, h0', map_zero]
      rw [hser0, zero_sub, neg_mem_iff] at hsub
      exact hc₀ (Ideal.pow_le_pow_right (le_trans (le_max_right c c₀) (le_max_left _ 1)) hsub)
    let evA : MvPolynomial (Fin M) (MvPolynomial (Fin (n + 1)) V) →+* A :=
      MvPolynomial.eval₂Hom (polyToHensel V (n + 1)) w
    have hker_g : Ideal.span (Set.range g) ≤ RingHom.ker evA := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hw_g i
    have hG_kill : ∀ j : Fin M',
        MvPolynomial.eval₂Hom (polyToHensel V (n + 1)) (fun k ↦ w (Fin.castLE hNM k)) (G j) =
          0 := by
      intro j
      let qj := MvPolynomial.rename (Fin.castLE hNM) (G j)
      have hqj_z : MvPolynomial.eval₂Hom (polyToSeries V Λ (n + 1)) z qj = 0 := by
        dsimp only [qj]
        rw [MvPolynomial.eval₂Hom_rename]
        have hvar : z ∘ Fin.castLE hNM = Fin.append yHat zHat := funext hz_cast
        rw [hvar]
        exact hG_hat j
      have h0 : evA s₀ * evA qj = 0 := by
        rw [← map_mul]
        exact RingHom.mem_ker.mp (hker_g (hs₀_loc qj hqj_z))
      have hqj_0 : evA qj = 0 := (mul_eq_zero.mp h0).resolve_left hs₀_w_ne
      dsimp only [evA, qj] at hqj_0
      rw [MvPolynomial.eval₂Hom_rename] at hqj_0
      exact hqj_0
    let y : Fin N → A := fun k ↦ w (Fin.castLE hNM (Fin.castAdd N' k))
    let zAux : Fin N' → A := fun k ↦ w (Fin.castLE hNM (Fin.natAdd N k))
    have happ : Fin.append y zAux = fun k ↦ w (Fin.castLE hNM k) := by
      funext k
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
      · simp [y]
      · simp [zAux]
    refine ⟨y, hG_back y zAux (fun j ↦ by rw [happ]; exact hG_kill j), fun k ↦ ?_⟩
    have h1 := hw_mod (Fin.castLE hNM (Fin.castAdd N' k))
    rw [hz_cast, Fin.append_left] at h1
    exact Ideal.pow_le_pow_right (le_trans (le_max_left c c₀) (le_max_left _ 1)) h1

/-- **Artin's Approximation Theorem over unramified Cohen rings**: `ArtinApproxProp.{u}` holds
unconditionally—for every finite field `k`, unramified Cohen ring `C : FiniteTypeCohenRing k`,
`d N : ℕ`, and finitely presented `MvPolynomial (Fin d) C.base`-algebra `E`, every
`MvPolynomial (Fin d) C.base`-algebra homomorphism `α : E →+* MvPowerSeries (Fin d) C.ring` can be
approximated modulo `maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ N` by a homomorphism into an
étale neighbourhood `B` of `polyLocRing C.dvr d`. -/
theorem artinApproxProp_holds : ArtinApproxProp.{u} := by
  classical
  intro k _ _ C d N E _ _ _ α hα
  let P₁ := MvPolynomial (Fin d) C.base
  let R₀ := polyLocRing C.dvr d
  let A := henselPolyRing C.dvr d
  let S := MvPowerSeries (Fin d) C.ring
  -- 1. Verify the DVR hypotheses for `C.dvr →+* C.ring` with uniformizer `ringChar k`.
  have : CharZero C.dvr := C.charZeroDVR
  have : CharZero C.ring := C.charZero_ring
  let ϖ : C.dvr := (ringChar k : C.dvr)
  have hϖ : Irreducible ϖ := C.irreducible_ringChar_dvr
  have hϖ_map : algebraMap C.dvr C.ring ϖ = (ringChar k : C.ring) := by
    simp [ϖ]
  have hϖΛ : Irreducible (algebraMap C.dvr C.ring ϖ) := by
    rw [hϖ_map]; exact C.irreducible_ringChar
  have hmaxV : maximalIdeal C.dvr = Ideal.span ({ϖ} : Set C.dvr) :=
    (IsLocalRing.eq_maximalIdeal (PrincipalIdealRing.isMaximal_of_irreducible hϖ)).symm
  have hmaxΛ : maximalIdeal C.ring = Ideal.span ({algebraMap C.dvr C.ring ϖ} : Set C.ring) :=
    (IsLocalRing.eq_maximalIdeal (PrincipalIdealRing.isMaximal_of_irreducible hϖΛ)).symm
  have : Finite (C.dvr ⧸ Ideal.span ({ϖ} : Set C.dvr)) := by
    let eV : (C.dvr ⧸ Ideal.span ({ϖ} : Set C.dvr)) ≃+* k :=
      (Ideal.quotEquivOfEq hmaxV.symm).trans C.residueDVR
    exact Finite.of_equiv k eV.symm.toEquiv
  have hres : ∀ b : C.ring,
      ∃ a : C.dvr, algebraMap C.dvr C.ring ϖ ∣ b - algebraMap C.dvr C.ring a :=
    fun b ↦ by
      obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective
        (C.residueDVR.symm (C.residueRing (IsLocalRing.residue C.ring b)))
      refine ⟨a, ?_⟩
      have hEq : IsLocalRing.residue C.ring (algebraMap C.dvr C.ring a) =
          IsLocalRing.residue C.ring b := by
        apply C.residueRing.injective
        rw [C.residueRing_comp a, ha, C.residueDVR.apply_symm_apply]
      have hmem : b - algebraMap C.dvr C.ring a ∈ maximalIdeal C.ring :=
        Ideal.Quotient.eq.mp hEq.symm
      rw [hmaxΛ, Ideal.mem_span_singleton] at hmem
      exact hmem
  -- 2. Take a finite presentation `π : MvPolynomial (Fin r) P₁ →ₐ[P₁] E`.
  obtain ⟨r, π, hπ_surj, hker_fg⟩ := Algebra.FinitePresentation.out (R := P₁) (A := E)
  obtain ⟨Sker, hSker⟩ := hker_fg
  let m := Sker.card
  let eKer : Fin m ≃ Sker := (Fintype.equivFinOfCardEq (Fintype.card_coe Sker)).symm
  let baseToHensel : P₁ →+* A :=
    (polyToHensel C.dvr d).comp (MvPolynomial.map (algebraMap C.base C.dvr))
  have hbase_ser : (henselToSeries C.dvr C.ring d).comp baseToHensel =
      α.comp (algebraMap P₁ E) := by
    dsimp only [baseToHensel]
    rw [← RingHom.comp_assoc, henselToSeries_comp_polyToHensel, hα]
  let F : Fin m → MvPolynomial (Fin r) A :=
    fun i ↦ MvPolynomial.map baseToHensel (eKer i).1
  let yHat : Fin r → S := fun j ↦ α (π (MvPolynomial.X j))
  have hα_π : ∀ q : MvPolynomial (Fin r) P₁,
      α (π q) = MvPolynomial.eval₂Hom (α.comp (algebraMap P₁ E)) yHat q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C p =>
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, ← MvPolynomial.algebraMap_eq,
        AlgHom.commutes]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp => simp only [map_mul, MvPolynomial.eval₂Hom_X', hp, yHat]
  have hF_hat : ∀ i : Fin m, MvPolynomial.eval₂Hom (henselToSeries C.dvr C.ring d) yHat (F i) = 0 :=
    fun i ↦ by
      dsimp only [F]
      rw [MvPolynomial.eval₂Hom_map_hom, hbase_ser, ← hα_π]
      have hker : (eKer i).1 ∈ RingHom.ker π.toRingHom := by
        rw [← hSker]
        exact Ideal.subset_span (eKer i).2
      change α (π.toRingHom (eKer i).1) = 0
      rw [RingHom.mem_ker.mp hker, map_zero]
  -- 3. Apply `artin_approx_henselPolyRing` at `n = d`, precision `N`.
  obtain ⟨z, hz_eq, hz_mod⟩ :=
    artin_approx_henselPolyRing ϖ hϖ hϖΛ hres d F yHat hF_hat N
  -- 4. Lift `z` to an étale neighbourhood `B₁` and refine to `B` killing `Sker`.
  obtain ⟨B₁, bLift, hbLift⟩ :=
    TauCeti.Henselization.exists_stage_family (maximalIdeal R₀) z
  let baseToB₁ : P₁ →+* B₁.obj :=
    (algebraMap R₀ B₁.obj).comp
      ((algebraMap (MvPolynomial (Fin d) C.dvr) R₀).comp
        (MvPolynomial.map (algebraMap C.base C.dvr)))
  have hstage_base :
      (TauCeti.Henselization.stage (maximalIdeal R₀) B₁).toRingHom.comp baseToB₁ =
        baseToHensel := by
    apply RingHom.ext
    intro p
    change TauCeti.Henselization.stage (maximalIdeal R₀) B₁
      (algebraMap R₀ B₁.obj (algebraMap _ R₀ (MvPolynomial.map (algebraMap C.base C.dvr) p))) =
      polyToHensel C.dvr d (MvPolynomial.map (algebraMap C.base C.dvr) p)
    rw [AlgHom.commutes, polyToHensel_apply]
  let ev₁ : MvPolynomial (Fin r) P₁ →+* B₁.obj := MvPolynomial.eval₂Hom baseToB₁ bLift
  have hkill_stage : ∀ x ∈ Sker.image ev₁,
      TauCeti.Henselization.stage (maximalIdeal R₀) B₁ x = 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
    change (TauCeti.Henselization.stage (maximalIdeal R₀) B₁).toRingHom (ev₁ q) = 0
    rw [hom_eval₂Hom, hstage_base]
    have hvar : (fun j ↦ (TauCeti.Henselization.stage (maximalIdeal R₀) B₁).toRingHom (bLift j)) =
        z := funext hbLift
    rw [hvar]
    have h1 := hz_eq (eKer.symm ⟨q, hq⟩)
    dsimp only [F] at h1
    rw [eKer.apply_symm_apply, eval_map_eq_eval₂Hom] at h1
    exact h1
  obtain ⟨B, fB, hfB⟩ :=
    henselization_exists_stage_kill_finset (maximalIdeal R₀) B₁ (Sker.image ev₁) hkill_stage
  let evB : MvPolynomial (Fin r) P₁ →+* B.obj := fB.hom.hom.toRingHom.comp ev₁
  have hker_le : RingHom.ker π.toRingHom ≤ RingHom.ker evB := by
    rw [← hSker, Ideal.span_le]
    intro q hq
    exact hfB (ev₁ q) (Finset.mem_image_of_mem ev₁ hq)
  let eπ : (MvPolynomial (Fin r) P₁ ⧸ RingHom.ker π.toRingHom) ≃+* E :=
    RingHom.quotientKerEquivOfSurjective hπ_surj
  let φ : E →+* B.obj :=
    (Ideal.Quotient.lift (RingHom.ker π.toRingHom) evB
      (fun a ha ↦ RingHom.mem_ker.mp (hker_le ha))).comp eπ.symm.toRingHom
  have hφ_π : ∀ q : MvPolynomial (Fin r) P₁, φ (π q) = evB q := fun q ↦ by
    change Ideal.Quotient.lift (RingHom.ker π.toRingHom) evB
      (fun a ha ↦ RingHom.mem_ker.mp (hker_le ha))
      (eπ.symm (eπ (Ideal.Quotient.mk _ q))) = evB q
    rw [eπ.symm_apply_apply, Ideal.Quotient.lift_mk]
  refine ⟨B, φ, ?_, ?_⟩
  · apply RingHom.ext
    intro p
    have h1 : algebraMap P₁ E p = π (MvPolynomial.C p) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    change φ (algebraMap P₁ E p) = _
    rw [h1, hφ_π]
    change fB.hom.hom (ev₁ (MvPolynomial.C p)) = _
    rw [MvPolynomial.eval₂Hom_C]
    change fB.hom.hom (algebraMap R₀ B₁.obj
      (algebraMap (MvPolynomial (Fin d) C.dvr) R₀ (MvPolynomial.map (algebraMap C.base C.dvr) p))) =
      _
    rw [AlgHom.commutes]
    rfl
  · intro e
    obtain ⟨q, rfl⟩ := hπ_surj e
    have hst : henselToSeries C.dvr C.ring d
        (TauCeti.Henselization.stage (maximalIdeal R₀) B (φ (π q))) =
        MvPolynomial.eval₂Hom (α.comp (algebraMap P₁ E))
          (fun j ↦ henselToSeries C.dvr C.ring d (z j)) q := by
      rw [hφ_π]
      change henselToSeries C.dvr C.ring d
        (TauCeti.Henselization.stage (maximalIdeal R₀) B (fB.hom.hom (ev₁ q))) = _
      rw [TauCeti.Henselization.stage_hom_apply]
      change ((henselToSeries C.dvr C.ring d).comp
        (TauCeti.Henselization.stage (maximalIdeal R₀) B₁).toRingHom) (ev₁ q) = _
      rw [hom_eval₂Hom]
      have hcomp : ((henselToSeries C.dvr C.ring d).comp
          (TauCeti.Henselization.stage (maximalIdeal R₀) B₁).toRingHom).comp baseToB₁ =
          α.comp (algebraMap P₁ E) := by
        rw [RingHom.comp_assoc, hstage_base, hbase_ser]
      have hvar : (fun j ↦ ((henselToSeries C.dvr C.ring d).comp
          (TauCeti.Henselization.stage (maximalIdeal R₀) B₁).toRingHom) (bLift j)) =
          fun j ↦ henselToSeries C.dvr C.ring d (z j) := funext fun j ↦ by
        simp [hbLift j]
      rw [hcomp, hvar]
    rw [hst, hα_π q]
    exact eval₂Hom_sub_eval₂Hom_mem_ideal (α.comp (algebraMap P₁ E))
      (maximalIdeal S ^ N) hz_mod q

end MainArtinApproximation

end TauCeti.AlgebraicGeometry
