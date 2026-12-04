module

public import PaperLib.NumberTheory.LanglandsTrace.NgoSphericalHecke

/-!
# Ngô–Waldspurger–Hales Spherical Hecke Fundamental Lemma and Endoscopic Corollaries

Characteristic-zero consequences of Ngô's unit-element Fundamental Lemma, torus-level factorization
of unramified endoscopic matching under standard Lean axioms, explicit `𝔾_m / 𝒪_{ℚ_3}` base cases
and sharpness counterexamples, the canonical `megatheorem` pillar
`ngo_hales_fundamental_lemma_sphericalHecke` (uniform Satake transfer and Kottwitz transfer factor
with canonical Tate–Nakayama character `endoscopicKappa` across all matching strongly regular pairs
in characteristic zero), and its `@[megatheorem_corollary]` consequences.

## Main declarations
- Unit-element corollaries: `ngo_fundamental_lemma_{inverse_transfer,vanishing_iff,norm_eq,smul,
  norm_le_tsum,exists_hyperspecial_conjugate_of_ne_zero,weylDiscriminant_ne_zero,
  weylDiscriminantFactor_pos,norm_kappa_eq,cocomm_target,cocomm_eval,anisotropic_torus_unit,
  vanishing_of_disjoint_hyperspecial}`.
- Torus factorization & base cases (under standard Lean axioms):
  `IsUnramifiedEndoscopicTorusMatch`, `MatchesAlongTorusIso`,
  `isUnramifiedEndoscopicTorusMatch_iff_exists_datum`,
  `isUnramifiedEndoscopicMatching_iff_exists_torusMatch`,
  `ngo_hales_fundamental_lemma_sphericalHecke_splitTorusGm_{uniform,one}_pure`,
  `ngo_hales_sphericalHecke_splitTorusGm_datum_pure`.
- Pillar & corollaries: `ngo_hales_fundamental_lemma_sphericalHecke`,
  `ngo_hales_sphericalHecke_{of_matching,charZero,unit,transferFactor_ne_zero,mul,conv,pow,
  linear_comb,smul,algebraMap,inverse_transfer,vanishing_iff,norm_eq,norm_kappa_eq,norm_le_tsum,
  cocomm_target,anisotropic_torus,anisotropic_torus_constancy}`.

## References
- B. C. Ngô, *Publ. Math. IHÉS* 111 (2010), 1–169, Thm. 1; T. C. Hales, *Canad. J. Math.* 47(5)
  (1995), 974–994, Thm. 5.1 & *Math. Ann.* 302(2) (1995), 237–252, Thm. 1.2; J.-L. Waldspurger,
  *Compos. Math.* 105(2) (1997), 153–236, Thm. 1.5, *J. Inst. Math. Jussieu* 5(3) (2006), 423–525,
  Thm. 1.5, & *Mem. Amer. Math. Soc.* 194, no. 908 (2008), §4.3; R. E. Kottwitz, *Math. Ann.* 275
  (1986), 365–399, Prop. 7.1; R. P. Langlands & D. Shelstad, *Math. Ann.* 278 (1987), 219–271,
  Thm. 2.6.A & Lem. 3.4.A; T. C. Hales, *Contemp. Math.* 145 (1993), 109–134, §6; T. Kaletha,
  *Amer. J. Math.* 135(2) (2013), 293–343, Prop. 2.2.1.
-/

@[expose] public section

open CategoryTheory MeasureTheory TauCeti ValuativeRel WithConv
open scoped BigOperators ENNReal

namespace AutomorphicForm
universe u

/-! ### 1. Additional `@[megatheorem_corollary]` Consequences of `ngo_fundamental_lemma` -/

section AdditionalFundamentalLemmaCorollaries
variable (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (G H : TauCeti.FiniteTypeCommHopfAlgCat.{0, 0} 𝒪[F])
  (γ : LocalPoints F G) (γH : LocalPoints F H)
  (hG : TauCeti.reductiveCommHopfAlgPropertyOver 𝒪[F] G)
  (hH : TauCeti.reductiveCommHopfAlgPropertyOver 𝒪[F] H)
  (hγ : IsStronglyRegularSemisimple F G γ) (hγH : IsStronglyRegularSemisimple F H γH)
  (hmatch : IsUnramifiedEndoscopicMatching F G H γ γH)
include hG hH hγ hγH hmatch

end AdditionalFundamentalLemmaCorollaries

/-! ### 2. Torus-Level Endoscopic Factorization (under standard Lean axioms) -/

section EndoscopicTorusFactorization
open CommHopfAlgCat Derivation Multiplicative MonoidAlgebra AddEquiv
variable (F : Type u) [Field F] [ValuativeRel F]
  (G H : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F])
section FixedTorus
variable (IG : TauCeti.HopfIdeal F (genericFiber F G).obj)
  (IH : TauCeti.HopfIdeal F (genericFiber F H).obj)
  (e : quotient (genericFiber F G).obj IG ≅ quotient (genericFiber F H).obj IH)

/-- Torus-level unramified endoscopic datum between maximal tori `IG` of $G_F$ and `IH` of $H_F$
linked by `e`: maximality, split-torus trivializations, root/coroot/dual-element `s`, Galois
invariance, and $\dim \mathrm{Lie}(H_F) \le \dim \mathrm{Lie}(G_F)$, independent of
$(\gamma, \gamma_H)$. -/
def IsUnramifiedEndoscopicTorusMatch : Prop :=
  let K := AlgebraicClosure F; let G_F := genericFiber F G; let H_F := genericFiber F H
  let G_K := geomFiber F G; let H_K := geomFiber F H
  HopfIdeal.IsMaximalTorus F G_F.obj IG ∧ HopfIdeal.IsMaximalTorus F H_F.obj IH ∧
  ∃ r : ℕ, let T := MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ))
    ∃ (πG : G_K.obj →ₐc[K] T) (πH : H_K.obj →ₐc[K] T)
      (hπG : Function.Surjective πG) (hπH : Function.Surjective πH)
      (ψG : baseChange (K := K) (quotient G_F.obj IG) →ₐc[K] T)
      (ψH : baseChange (K := K) (quotient H_F.obj IH) →ₐc[K] T)
      (s : Multiplicative (Fin r → ℤ) →* ℂˣ)
      (coroot : nontrivialAdjointWeights πG → Fin r → ℤ),
      Function.Bijective ψG ∧ Function.Bijective ψH ∧
      πG = ψG.comp (baseChangeMap (K := K) (mkQuotient G_F.obj IG)).hom ∧
      πH = ψH.comp (baseChangeMap (K := K) (mkQuotient H_F.obj IH)).hom ∧
      ψH.comp (baseChangeMap (K := K) e.hom).hom = ψG ∧
      RingHom.ker πG.toAlgHom.toRingHom = (baseChangeHopfIdeal (K := K) IG).toIdeal ∧
      RingHom.ker πH.toAlgHom.toRingHom = (baseChangeHopfIdeal (K := K) IH).toIdeal ∧
      nontrivialAdjointWeights πH ⊆ nontrivialAdjointWeights πG ∧
      (∀ α : nontrivialAdjointWeights πG, (∑ i : Fin r, toAdd α.1 i * coroot α i = 2) ∧
        IsNormalizerRootReflection πG hπG α.1 (coroot α) ∧
        (α.1 ∈ nontrivialAdjointWeights πH ↔ s (ofAdd (coroot α)) = 1) ∧
        (α.1 ∈ nontrivialAdjointWeights πH →
          IsNormalizerRootReflection πH hπH α.1 (coroot α))) ∧
      (∀ (σ : K ≃ₐ[F] K) (g : (Fin r →₀ ℤ) ≃+ (Fin r →₀ ℤ)),
        (∀ (c : K) (x : quotient G_F.obj IG) (χ : Multiplicative (Fin r →₀ ℤ)),
          coeffEquiv (ψG (σ c ⊗ₜ[F] x)) (toMultiplicative g χ) =
            σ (coeffEquiv (ψG (c ⊗ₜ[F] x)) χ)) →
        ∀ v : Fin r → ℤ,
          s (ofAdd (fun j ↦ ∑ i, g (Finsupp.single j 1) i * v i)) = s (ofAdd v)) ∧
      lieAlgebraDim F H ≤ lieAlgebraDim F G
/-- Equivalence characterization of `AutomorphicForm.IsUnramifiedEndoscopicTorusMatch`. -/
@[simp, grind =] lemma isUnramifiedEndoscopicTorusMatch_iff :
    IsUnramifiedEndoscopicTorusMatch F G H IG IH e ↔
      let K := AlgebraicClosure F; let G_F := genericFiber F G; let H_F := genericFiber F H
      let G_K := geomFiber F G; let H_K := geomFiber F H
      HopfIdeal.IsMaximalTorus F G_F.obj IG ∧ HopfIdeal.IsMaximalTorus F H_F.obj IH ∧
      ∃ r : ℕ, let T := MonoidAlgebra K (Multiplicative (Fin r →₀ ℤ))
        ∃ (πG : G_K.obj →ₐc[K] T) (πH : H_K.obj →ₐc[K] T)
          (hπG : Function.Surjective πG) (hπH : Function.Surjective πH)
          (ψG : baseChange (K := K) (quotient G_F.obj IG) →ₐc[K] T)
          (ψH : baseChange (K := K) (quotient H_F.obj IH) →ₐc[K] T)
          (s : Multiplicative (Fin r → ℤ) →* ℂˣ)
          (coroot : nontrivialAdjointWeights πG → Fin r → ℤ),
          Function.Bijective ψG ∧ Function.Bijective ψH ∧
          πG = ψG.comp (baseChangeMap (K := K) (mkQuotient G_F.obj IG)).hom ∧
          πH = ψH.comp (baseChangeMap (K := K) (mkQuotient H_F.obj IH)).hom ∧
          ψH.comp (baseChangeMap (K := K) e.hom).hom = ψG ∧
          RingHom.ker πG.toAlgHom.toRingHom = (baseChangeHopfIdeal (K := K) IG).toIdeal ∧
          RingHom.ker πH.toAlgHom.toRingHom = (baseChangeHopfIdeal (K := K) IH).toIdeal ∧
          nontrivialAdjointWeights πH ⊆ nontrivialAdjointWeights πG ∧
          (∀ α : nontrivialAdjointWeights πG,
            (∑ i : Fin r, toAdd α.1 i * coroot α i = 2) ∧
            IsNormalizerRootReflection πG hπG α.1 (coroot α) ∧
            (α.1 ∈ nontrivialAdjointWeights πH ↔ s (ofAdd (coroot α)) = 1) ∧
            (α.1 ∈ nontrivialAdjointWeights πH →
              IsNormalizerRootReflection πH hπH α.1 (coroot α))) ∧
          (∀ (σ : K ≃ₐ[F] K) (g : (Fin r →₀ ℤ) ≃+ (Fin r →₀ ℤ)),
            (∀ (c : K) (x : quotient G_F.obj IG) (χ : Multiplicative (Fin r →₀ ℤ)),
              coeffEquiv (ψG (σ c ⊗ₜ[F] x)) (toMultiplicative g χ) =
                σ (coeffEquiv (ψG (c ⊗ₜ[F] x)) χ)) →
            ∀ v : Fin r → ℤ,
              s (ofAdd (fun j ↦ ∑ i, g (Finsupp.single j 1) i * v i)) = s (ofAdd v)) ∧
          lieAlgebraDim F H ≤ lieAlgebraDim F G := Iff.rfl
/-- Point-level matching of $(\gamma, \gamma_H)$ along a fixed torus isomorphism `e`: the tori
equal the geometric centralizers of $\gamma, \gamma_H$ and `e` sends $\gamma_H \mapsto \gamma$. -/
def MatchesAlongTorusIso (γ : LocalPoints F G) (γH : LocalPoints F H) : Prop :=
  let K := AlgebraicClosure F; let G_F := genericFiber F G; let H_F := genericFiber F H
  quotientPointsSubgroup G_F.obj IG (CommAlgCat.of F K) =
    Subgroup.centralizer {geomPointsInclusion F G γ} ∧
  quotientPointsSubgroup H_F.obj IH (CommAlgCat.of F K) =
    Subgroup.centralizer {geomPointsInclusion F H γH} ∧
  ∃ (tG : HopfAlgebra.points (R := F) (H := quotient G_F.obj IG) (CommAlgCat.of F F))
    (tH : HopfAlgebra.points (R := F) (H := quotient H_F.obj IH) (CommAlgCat.of F F)),
    quotientPointsHom G_F.obj IG (CommAlgCat.of F F) tG = genericFiberPointEquiv F G γ ∧
    quotientPointsHom H_F.obj IH (CommAlgCat.of F F) tH = genericFiberPointEquiv F H γH ∧
    BialgHom.mapDomain e.hom.hom tH = tG
/-- Equivalence characterization of `AutomorphicForm.MatchesAlongTorusIso`. -/
@[simp, grind =] lemma matchesAlongTorusIso_iff (γ : LocalPoints F G) (γH : LocalPoints F H) :
    MatchesAlongTorusIso F G H IG IH e γ γH ↔
      let K := AlgebraicClosure F; let G_F := genericFiber F G; let H_F := genericFiber F H
      quotientPointsSubgroup G_F.obj IG (CommAlgCat.of F K) =
        Subgroup.centralizer {geomPointsInclusion F G γ} ∧
      quotientPointsSubgroup H_F.obj IH (CommAlgCat.of F K) =
        Subgroup.centralizer {geomPointsInclusion F H γH} ∧
      ∃ (tG : HopfAlgebra.points (R := F) (H := quotient G_F.obj IG) (CommAlgCat.of F F))
        (tH : HopfAlgebra.points (R := F) (H := quotient H_F.obj IH) (CommAlgCat.of F F)),
        quotientPointsHom G_F.obj IG (CommAlgCat.of F F) tG = genericFiberPointEquiv F G γ ∧
        quotientPointsHom H_F.obj IH (CommAlgCat.of F F) tH = genericFiberPointEquiv F H γH ∧
        BialgHom.mapDomain e.hom.hom tH = tG := Iff.rfl
end FixedTorus
/-- Exact (under standard Lean axioms) factorization of `IsUnramifiedEndoscopicMatching` into
`IsUnramifiedEndoscopicTorusMatch` plus `MatchesAlongTorusIso`. -/
theorem isUnramifiedEndoscopicMatching_iff_exists_torusMatch
    (γ : LocalPoints F G) (γH : LocalPoints F H) :
    IsUnramifiedEndoscopicMatching F G H γ γH ↔
      ∃ (IG : TauCeti.HopfIdeal F (genericFiber F G).obj)
        (IH : TauCeti.HopfIdeal F (genericFiber F H).obj)
        (e : quotient (genericFiber F G).obj IG ≅ quotient (genericFiber F H).obj IH),
        IsUnramifiedEndoscopicTorusMatch F G H IG IH e ∧
          MatchesAlongTorusIso F G H IG IH e γ γH := by
  refine ⟨?_, ?_⟩
  · rintro ⟨IG, IH, e, hIG, hIH, hcG, hcH, ht, hroot⟩
    exact ⟨IG, IH, e, ⟨hIG, hIH, hroot⟩, ⟨hcG, hcH, ht⟩⟩
  · rintro ⟨IG, IH, e, ⟨hIG, hIH, hroot⟩, ⟨hcG, hcH, ht⟩⟩
    exact ⟨IG, IH, e, hIG, hIH, hcG, hcH, ht, hroot⟩
/-- Equivalence between `IsUnramifiedEndoscopicTorusMatch` and existence of a valid
`UnramifiedEndoscopicTorusDatum` with underlying torus triple `(IG, IH, e)`. -/
theorem isUnramifiedEndoscopicTorusMatch_iff_exists_datum
    (IG : TauCeti.HopfIdeal F (genericFiber F G).obj)
    (IH : TauCeti.HopfIdeal F (genericFiber F H).obj)
    (e : quotient (genericFiber F G).obj IG ≅ quotient (genericFiber F H).obj IH) :
    IsUnramifiedEndoscopicTorusMatch F G H IG IH e ↔
      ∃ D : UnramifiedEndoscopicTorusDatum F G H,
        D.IG = IG ∧ D.IH = IH ∧ HEq D.e e ∧ D.IsValid := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hIG, hIH, r, πG, πH, hπG, hπH, ψG, ψH, s, cr, hbG, hbH, hr⟩
    exact ⟨⟨IG, IH, e, r, πG, πH, ψG, ψH, s, cr⟩, rfl, rfl, HEq.rfl,
      ⟨hIG, hIH, hbG, hbH, hπG, hπH, hr⟩⟩
  · rintro ⟨⟨IG', IH', e', r, πG, πH, ψG, ψH, s, cr⟩, rfl, rfl, he,
      ⟨hIG, hIH, hbG, hbH, hπG, hπH, hr⟩⟩
    cases eq_of_heq he
    exact ⟨hIG, hIH, r, πG, πH, hπG, hπH, ψG, ψH, s, cr, hbG, hbH, hr⟩
end EndoscopicTorusFactorization

/-! ### 3. Base Cases (under standard Lean axioms) & Sharpness Counterexamples for Spherical Hecke
Endoscopy -/

section SphericalHeckeBaseCasesAndSharpness
/-- **Base Case 1 (Commutative Groups, Full Spherical Hecke Algebra)**: proved in Lean with standard
axioms, spherical Hecke
Fundamental Lemma on any commutative group scheme with $D_G(\gamma) = 1$, $\Delta_0 = 1$, and
$b = \mathrm{id}_{\mathcal{H}(G(F), K_G)}$. -/
theorem fundamental_lemma_sphericalHecke_of_isCocomm (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F]) [Coalgebra.IsCocomm 𝒪[F] G.obj]
    (γ : LocalPoints F G) (κ : StableConjClassQuot F G γ → ℂ)
    (hκ : κ (stableConjBasepoint F G γ) = 1) (μG : OrbitMeasureFamily F G γ) :
    let b := AlgHom.id ℂ (SphericalHeckeAlgebra F G)
    weylDiscriminant F G γ = 1 ∧
      ‖(1 : ℂ)‖ = weylDiscriminantFactor F G γ / weylDiscriminantFactor F G γ ∧
      ∀ f : SphericalHeckeAlgebra F G, (1 : ℂ) * kappaOrbitalIntegral F G γ κ f μG =
        stableOrbitalIntegral F G γ (b f) μG := by
  let _ := subsingleton_stableConjClassQuot_of_isCocomm F G γ
  have hD := weylDiscriminant_eq_one_of_isCocomm F G γ
  refine ⟨hD, by simp [hD], fun f ↦ ?_⟩
  rw [one_mul, AlgHom.id_apply, stableOrbitalIntegral_eq_orbitalIntegral_of_subsingleton,
    kappaOrbitalIntegral_def, tsum_eq_single (stableConjBasepoint F G γ)
      fun c hc ↦ absurd (Subsingleton.elim c _) hc, hκ, one_mul]
/-- Local primality fact for $p = 3$ used in $3$-adic torus and $\mathrm{SL}_2$ witnesses. -/
local instance factPrimeThreeEndo : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
/-- Every local point $\gamma \in \mathbb{G}_m(\mathbb{Q}_3)$ is strongly regular semisimple. -/
theorem isStronglyRegularSemisimple_splitTorusGm (γ : LocalPoints ℚ_[3] splitTorusGm) :
    IsStronglyRegularSemisimple ℚ_[3] splitTorusGm γ := by
  obtain ⟨I, hI, hcent⟩ := isStronglyRegularSemisimple_splitTorusGm_one
  exact ⟨I, hI, hcent.trans (by ext x; simp [Subgroup.mem_centralizer_iff, mul_comm])⟩
/-- Every local point $\gamma \in \mathbb{G}_m(\mathbb{Q}_3)$ satisfies unramified self-matching. -/
theorem isUnramifiedEndoscopicMatching_splitTorusGm (γ : LocalPoints ℚ_[3] splitTorusGm) :
    IsUnramifiedEndoscopicMatching ℚ_[3] splitTorusGm splitTorusGm γ γ :=
  isUnramifiedEndoscopicMatching_refl_of_isCocomm ℚ_[3] splitTorusGm
    (isStronglyRegularSemisimple_splitTorusGm γ)
private lemma isMaximalTorus_bot_splitTorusGm :
    TauCeti.HopfIdeal.IsMaximalTorus ℚ_[3] (genericFiber ℚ_[3] splitTorusGm).obj ⊥ := by
  let G_F := genericFiber ℚ_[3] splitTorusGm; rw [TauCeti.HopfIdeal.isMaximalTorus_iff]
  refine ⟨(torusCommHopfAlgProperty ℚ_[3]).prop_of_iso
    (FiniteTypeCommHopfAlgCat.quotientBotIso G_F).symm
    (splitTorusCommHopfAlgProperty.torus ℚ_[3] G_F ?_), fun _ _ _ ↦ bot_le⟩
  rw [splitTorusCommHopfAlgProperty_iff]
  let eChar := AddEquiv.toMultiplicative
    (Finsupp.domCongr (M := ℤ) (α := ULift.{0} (Fin 1)) (β := Fin 1) Equiv.ulift)
  exact ⟨1, ⟨ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk
    (MonoidAlgebra.domCongrBialgEquiv ℚ_[3] ℚ_[3] eChar)) ≪≫
    (DiagonalizableGroup.baseChangeCoordinateRingIso 𝒪[ℚ_[3]] ℚ_[3]
      (SplitTorus.characterGroup (Fin 1))).symm⟩⟩
/-- Under standard Lean axioms, torus-level self-matching witness on $\mathbb{G}_m /
\mathcal{O}_{\mathbb{Q}_3}$
for the canonical maximal torus $(I_G, I_H, e) = (\bot, \bot, \mathrm{id})$. -/
theorem isUnramifiedEndoscopicTorusMatch_splitTorusGm_bot :
    IsUnramifiedEndoscopicTorusMatch ℚ_[3] splitTorusGm splitTorusGm ⊥ ⊥ (Iso.refl _) := by
  obtain ⟨IG, IH, e, htor, -⟩ :=
    (isUnramifiedEndoscopicMatching_iff_exists_torusMatch ℚ_[3] splitTorusGm splitTorusGm 1 1).mp
      isUnramifiedEndoscopicMatching_splitTorusGm_one
  rw [isUnramifiedEndoscopicTorusMatch_iff] at htor
  obtain ⟨hIG, -, r, πG, πH, hπG, hπH, ψG, ψH, s, coroot,
    hbG, -, hπGeq, -, -, hkerG, -, -, hα, -, -⟩ := htor
  have hbot := isMaximalTorus_bot_splitTorusGm
  have hIGbot : IG = ⊥ := le_bot_iff.mp (((TauCeti.HopfIdeal.isMaximalTorus_iff _ _ _).mp hIG).2 ⊥
    ((TauCeti.HopfIdeal.isMaximalTorus_iff _ _ _).mp hbot).1 bot_le)
  have hα' := hα; subst hIGbot
  refine ⟨hbot, hbot, r, πG, πG, hπG, hπG, ψG, ψG, 1, coroot, hbG, hbG, hπGeq, hπGeq, ?_, hkerG,
    hkerG, Set.Subset.refl _, fun α ↦ ⟨(hα' α).1, (hα' α).2.1,
      ⟨fun _ ↦ rfl, fun _ ↦ α.2⟩, fun _ ↦ (hα' α).2.1⟩, fun _ _ _ _ ↦ rfl, le_rfl⟩
  let K := AlgebraicClosure ℚ_[3]
  rw [show CommHopfAlgCat.baseChangeMap (K := K) (Iso.refl _).hom = 𝟙 _ from
    (CommHopfAlgCat.baseChangeFunctor (K := K)).map_id _]; ext x; rfl
private lemma matchesAlongTorusIso_bot_iff_of_isCocomm (F : Type u) [Field F] [ValuativeRel F]
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F]) [Coalgebra.IsCocomm 𝒪[F] G.obj]
    (γ γH : LocalPoints F G) :
    MatchesAlongTorusIso F G G ⊥ ⊥ (Iso.refl _) γ γH ↔ γ = γH := by
  let G_F := genericFiber F G
  let Tbot := CommHopfAlgCat.quotient G_F.obj (⊥ : TauCeti.HopfIdeal F G_F.obj)
  have hid : ∀ t : HopfAlgebra.points (R := F) (H := Tbot) (CommAlgCat.of F F),
      BialgHom.mapDomain (Iso.refl Tbot).hom.hom t = t := fun t ↦
    WithConv.ofConv_injective (AlgHom.ext fun _ ↦ by rw [BialgHom.mapDomain_apply]; rfl)
  constructor
  · rintro ⟨_, _, tG, tH, htG, htH, he⟩
    exact (genericFiberPointEquiv F G).injective
      (htG.symm.trans ((congrArg _ ((hid tH).symm.trans he).symm).trans htH))
  · rintro rfl
    have hcent : CommHopfAlgCat.quotientPointsSubgroup G_F.obj ⊥
          (CommAlgCat.of F (AlgebraicClosure F)) =
        Subgroup.centralizer {geomPointsInclusion F G γ} := by
      rw [CommHopfAlgCat.quotientPointsSubgroup_bot]; ext x
      simp [Subgroup.mem_centralizer_iff, mul_comm]
    obtain ⟨tG, htG⟩ := MonoidHom.mem_range.mp
      (show genericFiberPointEquiv F G γ ∈
          CommHopfAlgCat.quotientPointsSubgroup G_F.obj ⊥ (CommAlgCat.of F F) by
        rw [CommHopfAlgCat.quotientPointsSubgroup_bot]; trivial)
    exact ⟨hcent, hcent, tG, tG, htG, htG, hid tG⟩
/-- Along $(\bot, \bot, \mathrm{id})$ on $\mathbb{G}_m / \mathcal{O}_{\mathbb{Q}_3}$, two local
points $(\gamma, \gamma_H)$ match if and only if $\gamma = \gamma_H$. -/
theorem matchesAlongTorusIso_splitTorusGm_bot_iff (γ γH : LocalPoints ℚ_[3] splitTorusGm) :
    MatchesAlongTorusIso ℚ_[3] splitTorusGm splitTorusGm ⊥ ⊥ (Iso.refl _) γ γH ↔ γ = γH :=
  matchesAlongTorusIso_bot_iff_of_isCocomm ℚ_[3] splitTorusGm γ γH
private lemma isCompatibleWeilOrbitMeasures_splitTorusGm (γ : LocalPoints ℚ_[3] splitTorusGm) :
    IsCompatibleWeilOrbitMeasures ℚ_[3] splitTorusGm splitTorusGm γ γ
      (fun c ↦ @Measure.dirac _ (borel _) (Quotient.mk (QuotientGroup.rightRel
        (centralizerSubgroup ℚ_[3] splitTorusGm (stableConjRep ℚ_[3] splitTorusGm γ c))) 1))
      (fun c ↦ @Measure.dirac _ (borel _) (Quotient.mk (QuotientGroup.rightRel
        (centralizerSubgroup ℚ_[3] splitTorusGm
          (stableConjRep ℚ_[3] splitTorusGm γ c))) 1)) := by
  let _ : MeasurableSpace (LocalPoints ℚ_[3] splitTorusGm) := borel _
  let _ : BorelSpace (LocalPoints ℚ_[3] splitTorusGm) := ⟨rfl⟩
  let _ := subsingleton_stableConjClassQuot_of_isCocomm ℚ_[3] splitTorusGm γ
  have _ : Measure.IsHaarMeasure (hyperspecialHaarMeasure ℚ_[3] splitTorusGm) :=
    Measure.isHaarMeasure_haarMeasure (hyperspecialPositiveCompacts ℚ_[3] splitTorusGm)
  let C (x : LocalPoints ℚ_[3] splitTorusGm) := centralizerSubgroup ℚ_[3] splitTorusGm x
  let eγ : LocalPoints ℚ_[3] splitTorusGm ≃ₜ* C γ :=
    { toFun := fun x ↦ ⟨x, by simp [C, mem_centralizerSubgroup_iff, mul_comm]⟩
      invFun := Subtype.val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl,
      continuous_toFun := continuous_id.subtype_mk
        fun _ ↦ by simp [C, mem_centralizerSubgroup_iff, mul_comm]
      continuous_invFun := continuous_subtype_val }
  let μT := Measure.map eγ (hyperspecialHaarMeasure ℚ_[3] splitTorusGm)
  have hofeq : ∀ {H : Subgroup (LocalPoints ℚ_[3] splitTorusGm)} (hH : H = C 1)
      (e : LocalPoints ℚ_[3] splitTorusGm ≃ₜ* H),
      (∀ x, (e x : LocalPoints ℚ_[3] splitTorusGm) = x) →
      @IsWeilQuotientMeasure (LocalPoints ℚ_[3] splitTorusGm) _ _ H (borel _) (borel _)
        (hyperspecialHaarMeasure ℚ_[3] splitTorusGm)
        (@Measure.map _ _ (borel _) (@Subtype.instMeasurableSpace _ _ (borel _))
          e (hyperspecialHaarMeasure ℚ_[3] splitTorusGm))
        (@Measure.dirac _ (borel _) (Quotient.mk (QuotientGroup.rightRel H) 1)) := by
    rintro _ rfl e he
    have hfe : (e : LocalPoints ℚ_[3] splitTorusGm → C 1) = splitTorusGmCentralizerOneEquiv :=
      funext fun x ↦ Subtype.ext (he x)
    simpa [hfe] using isWeilQuotientMeasure_splitTorusGm_one
  have hW := hofeq (H := C γ) (by ext x; simp [C, mem_centralizerSubgroup_iff, mul_comm]) eγ
    fun _ ↦ rfl
  have hrefl : ∀ {γ'}, γ' = γ → ∃ ψ : C γ ≃ₜ* C γ',
      (∀ t, (ψ t : LocalPoints ℚ_[3] splitTorusGm) = t.1) ∧
      @IsWeilQuotientMeasure (LocalPoints ℚ_[3] splitTorusGm) _ _ (C γ') (borel _) (borel _)
        (hyperspecialHaarMeasure ℚ_[3] splitTorusGm)
        (@Measure.map _ _ (@Subtype.instMeasurableSpace _ _ (borel _))
          (@Subtype.instMeasurableSpace _ _ (borel _)) ψ μT)
        (@Measure.dirac _ (borel _) (Quotient.mk (QuotientGroup.rightRel (C γ')) 1)) := by
    rintro _ rfl; exact ⟨ContinuousMulEquiv.refl _, fun _ ↦ rfl, by simpa using hW⟩
  have hrep : ∀ c : StableConjClassQuot ℚ_[3] splitTorusGm γ,
      stableConjRep ℚ_[3] splitTorusGm γ c = γ := fun c ↦ by
    rw [Subsingleton.elim c (stableConjBasepoint ℚ_[3] splitTorusGm γ), stableConjRep_basepoint]
  refine ⟨μT, eγ.isHaarMeasure_map _, fun c ↦ ?_, fun c ↦ (hrefl (hrep c)).imp fun _ h ↦ h.2⟩
  obtain ⟨φ, hφ, hW'⟩ := hrefl (hrep c)
  exact ⟨φ, 1, by simp [hrep c], fun t ↦ by simp [hφ t], hW'⟩
/-- **Base Case 2a ($\mathbb{G}_m(\mathbb{Q}_3)$ at $\gamma = 1$)**: proved in Lean with standard
axioms, evaluation and
identity-base-change spherical Hecke transfer. -/
theorem fundamental_lemma_sphericalHecke_splitTorusGm_one
    (κ : StableConjClassQuot ℚ_[3] splitTorusGm 1 → ℂ)
    (hκ : κ (stableConjBasepoint ℚ_[3] splitTorusGm 1) = 1)
    (μ₀ : OrbitMeasure ℚ_[3] splitTorusGm 1) (hμ₀ : μ₀ Set.univ = 1)
    (μ : OrbitMeasureFamily ℚ_[3] splitTorusGm 1)
    (hμ : μ (stableConjBasepoint ℚ_[3] splitTorusGm 1) Set.univ = 1) :
    let b := AlgHom.id ℂ (SphericalHeckeAlgebra ℚ_[3] splitTorusGm)
    IsStronglyRegularSemisimple ℚ_[3] splitTorusGm 1 ∧
      IsUnramifiedEndoscopicMatching ℚ_[3] splitTorusGm splitTorusGm 1 1 ∧
      ∀ f : SphericalHeckeAlgebra ℚ_[3] splitTorusGm,
        orbitalIntegral ℚ_[3] splitTorusGm 1 f μ₀ = f 1 ∧
        (1 : ℂ) * kappaOrbitalIntegral ℚ_[3] splitTorusGm 1 κ f μ =
          stableOrbitalIntegral ℚ_[3] splitTorusGm 1 (b f) μ ∧
        stableOrbitalIntegral ℚ_[3] splitTorusGm 1 (b f) μ = f 1 :=
  ⟨isStronglyRegularSemisimple_splitTorusGm_one, isUnramifiedEndoscopicMatching_splitTorusGm_one,
    fun f ↦ ⟨orbitalIntegral_eq_apply_of_isCocomm ℚ_[3] splitTorusGm 1 f μ₀ hμ₀,
      (fundamental_lemma_sphericalHecke_of_isCocomm ℚ_[3] splitTorusGm 1 κ hκ μ).2.2 f, by
        rw [AlgHom.id_apply, stableOrbitalIntegral_eq_apply_of_isCocomm _ _ 1 f μ hμ]⟩⟩
/-- **Base Case 2b ($\mathbb{G}_m(\mathbb{Q}_3)$ at $\gamma = 3$)**: proved in Lean with standard
axioms, evaluation and
identity-base-change spherical Hecke transfer. -/
theorem fundamental_lemma_sphericalHecke_splitTorusGm_three
    (κ : StableConjClassQuot ℚ_[3] splitTorusGm splitTorusGmThree → ℂ)
    (hκ : κ (stableConjBasepoint ℚ_[3] splitTorusGm splitTorusGmThree) = 1)
    (μ₀ : OrbitMeasure ℚ_[3] splitTorusGm splitTorusGmThree) (hμ₀ : μ₀ Set.univ = 1)
    (μ : OrbitMeasureFamily ℚ_[3] splitTorusGm splitTorusGmThree)
    (hμ : μ (stableConjBasepoint ℚ_[3] splitTorusGm splitTorusGmThree) Set.univ = 1) :
    let b := AlgHom.id ℂ (SphericalHeckeAlgebra ℚ_[3] splitTorusGm)
    IsStronglyRegularSemisimple ℚ_[3] splitTorusGm splitTorusGmThree ∧
      IsUnramifiedEndoscopicMatching ℚ_[3] splitTorusGm splitTorusGm
        splitTorusGmThree splitTorusGmThree ∧ ∀ f : SphericalHeckeAlgebra ℚ_[3] splitTorusGm,
        orbitalIntegral ℚ_[3] splitTorusGm splitTorusGmThree f μ₀ = f splitTorusGmThree ∧
        (1 : ℂ) * kappaOrbitalIntegral ℚ_[3] splitTorusGm splitTorusGmThree κ f μ =
          stableOrbitalIntegral ℚ_[3] splitTorusGm splitTorusGmThree (b f) μ ∧
        stableOrbitalIntegral ℚ_[3] splitTorusGm splitTorusGmThree (b f) μ = f splitTorusGmThree :=
  ⟨isStronglyRegularSemisimple_splitTorusGm splitTorusGmThree,
    isUnramifiedEndoscopicMatching_splitTorusGm splitTorusGmThree, fun f ↦
      ⟨orbitalIntegral_eq_apply_of_isCocomm ℚ_[3] splitTorusGm splitTorusGmThree f μ₀ hμ₀,
       (fundamental_lemma_sphericalHecke_of_isCocomm ℚ_[3] splitTorusGm
         splitTorusGmThree κ hκ μ).2.2 f, by
         rw [AlgHom.id_apply, stableOrbitalIntegral_eq_apply_of_isCocomm ℚ_[3] splitTorusGm
           splitTorusGmThree f μ hμ]⟩⟩
/-- **Base Case 3 (Uniform standard Lean axioms Realization on $\mathbb{G}_m /
\mathcal{O}_{\mathbb{Q}_3}$)**:
along `(⊥, ⊥, Iso.refl _)`, `AlgHom.id` witnesses the full uniform existential of
`ngo_hales_fundamental_lemma_sphericalHecke` for all matching `(γ, γH)`. -/
theorem ngo_hales_fundamental_lemma_sphericalHecke_splitTorusGm_uniform_pure :
    IsUnramifiedEndoscopicTorusMatch ℚ_[3] splitTorusGm splitTorusGm ⊥ ⊥ (Iso.refl _) ∧
    MatchesAlongTorusIso ℚ_[3] splitTorusGm splitTorusGm ⊥ ⊥ (Iso.refl _) 1 1 ∧
    MatchesAlongTorusIso ℚ_[3] splitTorusGm splitTorusGm ⊥ ⊥ (Iso.refl _) splitTorusGmThree
      splitTorusGmThree ∧ ∃ b : SphericalHeckeAlgebra ℚ_[3] splitTorusGm →ₐ[ℂ]
        SphericalHeckeAlgebra ℚ_[3] splitTorusGm,
      b = AlgHom.id ℂ (SphericalHeckeAlgebra ℚ_[3] splitTorusGm) ∧
      ∀ (γ γH : LocalPoints ℚ_[3] splitTorusGm), IsStronglyRegularSemisimple ℚ_[3] splitTorusGm γ →
        IsStronglyRegularSemisimple ℚ_[3] splitTorusGm γH →
        MatchesAlongTorusIso ℚ_[3] splitTorusGm splitTorusGm ⊥ ⊥ (Iso.refl _) γ γH →
        ∃ (Δ₀ : ℂ) (κ : StableConjClassQuot ℚ_[3] splitTorusGm γ → ℂ)
          (μG : OrbitMeasureFamily ℚ_[3] splitTorusGm γ)
          (μH : OrbitMeasureFamily ℚ_[3] splitTorusGm γH),
          κ (stableConjBasepoint ℚ_[3] splitTorusGm γ) = 1 ∧ (∀ c, ‖κ c‖ = 1) ∧
          IsCompatibleWeilOrbitMeasures ℚ_[3] splitTorusGm splitTorusGm γ γH μG μH ∧
          weylDiscriminant ℚ_[3] splitTorusGm γ ≠ 0 ∧ weylDiscriminant ℚ_[3] splitTorusGm γH ≠ 0 ∧
          ‖Δ₀‖ = weylDiscriminantFactor ℚ_[3] splitTorusGm γ /
            weylDiscriminantFactor ℚ_[3] splitTorusGm γH ∧
          ∀ f : SphericalHeckeAlgebra ℚ_[3] splitTorusGm,
            Δ₀ * kappaOrbitalIntegral ℚ_[3] splitTorusGm γ κ f μG =
              stableOrbitalIntegral ℚ_[3] splitTorusGm γH (b f) μH := by
  refine ⟨isUnramifiedEndoscopicTorusMatch_splitTorusGm_bot,
    (matchesAlongTorusIso_splitTorusGm_bot_iff 1 1).mpr rfl,
    (matchesAlongTorusIso_splitTorusGm_bot_iff splitTorusGmThree splitTorusGmThree).mpr rfl,
    AlgHom.id ℂ _, rfl, fun γ γH _ _ hm ↦ ?_⟩
  obtain rfl := (matchesAlongTorusIso_splitTorusGm_bot_iff γ γH).mp hm
  let μ : OrbitMeasureFamily ℚ_[3] splitTorusGm γ := fun c ↦ @Measure.dirac _ (borel _)
    (Quotient.mk (QuotientGroup.rightRel
      (centralizerSubgroup ℚ_[3] splitTorusGm (stableConjRep ℚ_[3] splitTorusGm γ c))) 1)
  have hfl := fundamental_lemma_sphericalHecke_of_isCocomm ℚ_[3] splitTorusGm γ (fun _ ↦ 1) rfl μ
  exact ⟨1, fun _ ↦ 1, μ, μ, rfl, fun _ ↦ norm_one, isCompatibleWeilOrbitMeasures_splitTorusGm γ,
    hfl.1.symm ▸ one_ne_zero, hfl.1.symm ▸ one_ne_zero, hfl.2.1, hfl.2.2⟩
/-- Under standard Lean axioms, full existential realization at $\gamma = \gamma_H = 1$ on
$\mathbb{G}_m$. -/
theorem ngo_hales_fundamental_lemma_sphericalHecke_splitTorusGm_one_pure :
    ∃ (b : SphericalHeckeAlgebra ℚ_[3] splitTorusGm →ₐ[ℂ] SphericalHeckeAlgebra ℚ_[3] splitTorusGm)
      (Δ₀ : ℂ) (κ : StableConjClassQuot ℚ_[3] splitTorusGm 1 → ℂ)
      (μG : OrbitMeasureFamily ℚ_[3] splitTorusGm 1) (μH : OrbitMeasureFamily ℚ_[3] splitTorusGm 1),
      κ (stableConjBasepoint ℚ_[3] splitTorusGm 1) = 1 ∧ (∀ c, ‖κ c‖ = 1) ∧
      IsCompatibleWeilOrbitMeasures ℚ_[3] splitTorusGm splitTorusGm 1 1 μG μH ∧
      weylDiscriminant ℚ_[3] splitTorusGm 1 ≠ 0 ∧ weylDiscriminant ℚ_[3] splitTorusGm 1 ≠ 0 ∧
      ‖Δ₀‖ = weylDiscriminantFactor ℚ_[3] splitTorusGm 1 /
        weylDiscriminantFactor ℚ_[3] splitTorusGm 1 ∧
      ∀ f : SphericalHeckeAlgebra ℚ_[3] splitTorusGm,
        Δ₀ * kappaOrbitalIntegral ℚ_[3] splitTorusGm 1 κ f μG =
          stableOrbitalIntegral ℚ_[3] splitTorusGm 1 (b f) μH := by
  obtain ⟨-, h11, -, b, -, hall⟩ :=
    ngo_hales_fundamental_lemma_sphericalHecke_splitTorusGm_uniform_pure
  exact ⟨b, hall 1 1 isStronglyRegularSemisimple_splitTorusGm_one
    isStronglyRegularSemisimple_splitTorusGm_one h11⟩
/-- **Sharpness Counterexample 1 (Non-Triviality of Base Change)**: the zero map violates transfer
at $f = \mathbf{1}_{K_G}$ on $\mathbb{G}_m(\mathbb{Q}_3)$. -/
theorem not_sphericalHecke_transfer_zero_map (κ : StableConjClassQuot ℚ_[3] splitTorusGm 1 → ℂ)
    (hκ : κ (stableConjBasepoint ℚ_[3] splitTorusGm 1) = 1)
    (μ : OrbitMeasureFamily ℚ_[3] splitTorusGm 1)
    (hμ : μ (stableConjBasepoint ℚ_[3] splitTorusGm 1) Set.univ = 1) :
    ¬ ∀ f : SphericalHeckeAlgebra ℚ_[3] splitTorusGm,
      (1 : ℂ) * kappaOrbitalIntegral ℚ_[3] splitTorusGm 1 κ f μ =
        stableOrbitalIntegral ℚ_[3] splitTorusGm 1 (0 : SphericalHeckeAlgebra ℚ_[3] splitTorusGm)
          μ := by
  intro hall; have h1 := hall 1
  rw [(fundamental_lemma_sphericalHecke_of_isCocomm ℚ_[3] splitTorusGm 1 κ hκ μ).2.2 1,
    AlgHom.id_apply, stableOrbitalIntegral_eq_apply_of_isCocomm ℚ_[3] splitTorusGm 1 _ μ hμ,
    SphericalHeckeAlgebra.coe_one, sphericalHeckeUnit_one, SphericalHeckeAlgebra.coe_zero,
    stableOrbitalIntegral_zero] at h1; exact one_ne_zero h1
/-- **Sharpness Counterexample 2 (Unitality of Base Change)**: $f \mapsto 2f$ violates transfer
at $f = \mathbf{1}_{K_G}$ on $\mathbb{G}_m(\mathbb{Q}_3)$. -/
theorem not_sphericalHecke_transfer_two_smul (κ : StableConjClassQuot ℚ_[3] splitTorusGm 1 → ℂ)
    (hκ : κ (stableConjBasepoint ℚ_[3] splitTorusGm 1) = 1)
    (μ : OrbitMeasureFamily ℚ_[3] splitTorusGm 1)
    (hμ : μ (stableConjBasepoint ℚ_[3] splitTorusGm 1) Set.univ = 1) :
    ¬ ∀ f : SphericalHeckeAlgebra ℚ_[3] splitTorusGm,
      (1 : ℂ) * kappaOrbitalIntegral ℚ_[3] splitTorusGm 1 κ f μ =
        stableOrbitalIntegral ℚ_[3] splitTorusGm 1
          ((2 : ℂ) • f : SphericalHeckeAlgebra ℚ_[3] splitTorusGm) μ := by
  intro hall; have h1 := hall 1
  rw [(fundamental_lemma_sphericalHecke_of_isCocomm ℚ_[3] splitTorusGm 1 κ hκ μ).2.2 1,
    AlgHom.id_apply, SphericalHeckeAlgebra.coe_smul, stableOrbitalIntegral_smul,
    stableOrbitalIntegral_eq_apply_of_isCocomm ℚ_[3] splitTorusGm 1 _ μ hμ,
    SphericalHeckeAlgebra.coe_one, sphericalHeckeUnit_one, mul_one] at h1; norm_num at h1
/-- **Sharpness Counterexample 3 (Regularity)**: $1 \in \mathrm{SL}_2(\mathbb{Q}_3)$ fails both
`IsStronglyRegularSemisimple` and `IsUnramifiedEndoscopicMatching` while the Hecke algebra is
nontrivial. -/
theorem not_isUnramifiedEndoscopicMatching_sl2_one_sphericalHecke :
    Nontrivial (SphericalHeckeAlgebra ℚ_[3] sl2Scheme3) ∧
      ¬ IsStronglyRegularSemisimple ℚ_[3] sl2Scheme3 1 ∧
      ¬ IsUnramifiedEndoscopicMatching ℚ_[3] sl2Scheme3 sl2Scheme3 1 1 :=
  ⟨inferInstance, not_isStronglyRegularSemisimple_sl2_one ℚ_[3],
    not_isUnramifiedEndoscopicMatching_sl2_one⟩
/-- Negative `[Nontrivial]` witness for `IsUnramifiedEndoscopicTorusMatch`: `⊥` on
$\mathrm{SL}_2 / \mathcal{O}_{\mathbb{Q}_3}$ is not a maximal torus. -/
theorem not_isUnramifiedEndoscopicTorusMatch_sl2_bot :
    ¬ IsUnramifiedEndoscopicTorusMatch ℚ_[3] sl2Scheme3 sl2Scheme3 ⊥ ⊥ (Iso.refl _) := by
  intro h; refine not_isStronglyRegularSemisimple_sl2_one ℚ_[3] ⟨⊥, h.1, ?_⟩
  rw [CommHopfAlgCat.quotientPointsSubgroup_bot]; ext x; simp [Subgroup.mem_centralizer_iff]
private lemma sphericalHeckeUnit_splitTorusGmThree :
    sphericalHeckeUnit ℚ_[3] splitTorusGm splitTorusGmThree = 0 := by
  let μd : OrbitMeasure ℚ_[3] splitTorusGm splitTorusGmThree := @Measure.dirac _ (borel _)
    (Quotient.mk (QuotientGroup.rightRel (centralizerSubgroup _ _ splitTorusGmThree)) 1)
  have hd : μd Set.univ = 1 := by
    let _ : MeasurableSpace (RightCosetQuotient (centralizerSubgroup _ _ splitTorusGmThree)) :=
      borel _
    exact Measure.dirac_apply_of_mem (Set.mem_univ _)
  rw [← orbitalIntegral_eq_apply_of_isCocomm ℚ_[3] splitTorusGm splitTorusGmThree
    (sphericalHeckeUnit ℚ_[3] splitTorusGm) μd hd]
  exact orbitalIntegral_splitTorusGm_three μd hd
/-- Negative witness for `MatchesAlongTorusIso`: $1 \ne 3$ fail to match along `Iso.refl _`. -/
theorem not_matchesAlongTorusIso_splitTorusGm_one_three :
    ¬ MatchesAlongTorusIso ℚ_[3] splitTorusGm splitTorusGm ⊥ ⊥ (Iso.refl _)
      1 splitTorusGmThree := by
  rw [matchesAlongTorusIso_splitTorusGm_bot_iff]; intro h13
  have h0 := sphericalHeckeUnit_splitTorusGmThree
  rw [← h13, sphericalHeckeUnit_one] at h0; exact one_ne_zero h0
/-- **Sharpness Counterexample 4 (Anisotropy)**: $K_{\mathbb{G}_m} \ne \mathbb{G}_m(\mathbb{Q}_3)$
and $SO_3(\mathbf{1}_{K_{\mathbb{G}_m}}, \mu) = 0 \ne 1$. -/
theorem hyperspecialSubgroup_splitTorusGm_ne_top
    (μ : OrbitMeasureFamily ℚ_[3] splitTorusGm splitTorusGmThree)
    (hμ : μ (stableConjBasepoint ℚ_[3] splitTorusGm splitTorusGmThree) Set.univ = 1) :
    hyperspecialSubgroup ℚ_[3] splitTorusGm ≠ ⊤ ∧
      stableOrbitalIntegral ℚ_[3] splitTorusGm splitTorusGmThree
          (1 : SphericalHeckeAlgebra ℚ_[3] splitTorusGm) μ ≠
        (1 : SphericalHeckeAlgebra ℚ_[3] splitTorusGm) 1 := by
  have h3val := sphericalHeckeUnit_splitTorusGmThree
  refine ⟨fun htop ↦ ?_, ?_⟩
  · have hm : splitTorusGmThree ∈ hyperspecialSubgroup ℚ_[3] splitTorusGm :=
      htop ▸ Subgroup.mem_top _
    rw [sphericalHeckeUnit_apply_of_mem ℚ_[3] splitTorusGm hm] at h3val; exact one_ne_zero h3val
  · rw [stableOrbitalIntegral_eq_apply_of_isCocomm ℚ_[3] splitTorusGm splitTorusGmThree _ μ hμ,
      SphericalHeckeAlgebra.coe_one, h3val, sphericalHeckeUnit_one]; exact zero_ne_one
/-- Explicit self-endoscopy datum `(⊥, ⊥, Iso.refl _, s = 1)` on `𝔾_m / 𝒪_{ℚ_3}` realizing every
clause of `ngo_fundamental_lemma` and `ngo_hales_fundamental_lemma_sphericalHecke` in Lean with
standard axioms (including `b = AlgHom.id`, `Δ₀ = 1`, canonical `endoscopicKappa = 1`, and
datum-anchored `IsCompatibleMeasures`). -/
theorem ngo_hales_sphericalHecke_splitTorusGm_datum_pure :
    ∃ (D : UnramifiedEndoscopicTorusDatum ℚ_[3] splitTorusGm splitTorusGm) (hD : D.IsValid),
      D.s = 1 ∧ D.Matches 1 1 ∧ D.Matches splitTorusGmThree splitTorusGmThree ∧
      ∃ (b : SphericalHeckeAlgebra ℚ_[3] splitTorusGm →ₐ[ℂ]
            SphericalHeckeAlgebra ℚ_[3] splitTorusGm)
        (Δ₀ : LocalPoints ℚ_[3] splitTorusGm → LocalPoints ℚ_[3] splitTorusGm → ℂ),
        b = AlgHom.id ℂ _ ∧
        (∀ γ γ' γH γH', IsRationallyConjugate ℚ_[3] splitTorusGm γ γ' →
          IsStablyConjugate ℚ_[3] splitTorusGm γH γH' → Δ₀ γ' γH' = Δ₀ γ γH) ∧
        ∀ (γ γH : LocalPoints ℚ_[3] splitTorusGm),
          IsStronglyRegularSemisimple ℚ_[3] splitTorusGm γ →
          IsStronglyRegularSemisimple ℚ_[3] splitTorusGm γH → (hm : D.Matches γ γH) →
          weylDiscriminant ℚ_[3] splitTorusGm γ ≠ 0 ∧
          weylDiscriminant ℚ_[3] splitTorusGm γH ≠ 0 ∧
          ‖Δ₀ γ γH‖ = weylDiscriminantFactor ℚ_[3] splitTorusGm γ /
            weylDiscriminantFactor ℚ_[3] splitTorusGm γH ∧
          (γ ∈ hyperspecialSubgroup ℚ_[3] splitTorusGm →
            weylDiscriminantFactor ℚ_[3] splitTorusGm γ = 1 → Δ₀ γ γH = 1) ∧
          (D.s = 1 → Δ₀ γ γH = 1) ∧
          (∀ c : StableConjClassQuot ℚ_[3] splitTorusGm γ,
            Δ₀ (stableConjRep ℚ_[3] splitTorusGm γ c) γH =
              endoscopicKappa ℚ_[3] D hD γ hm.1 c * Δ₀ γ γH) ∧
          ∃ (μG : OrbitMeasureFamily ℚ_[3] splitTorusGm γ)
            (μH : OrbitMeasureFamily ℚ_[3] splitTorusGm γH),
            D.IsCompatibleMeasures γ γH μG μH ∧
            ∀ f : SphericalHeckeAlgebra ℚ_[3] splitTorusGm,
              Δ₀ γ γH * kappaOrbitalIntegral ℚ_[3] splitTorusGm γ
                  (endoscopicKappa ℚ_[3] D hD γ hm.1) f μG =
                stableOrbitalIntegral ℚ_[3] splitTorusGm γH (b f) μH := by
  obtain ⟨D₀, hIG, hIH, he, hD₀⟩ :=
    (isUnramifiedEndoscopicTorusMatch_iff_exists_datum ℚ_[3] splitTorusGm splitTorusGm ⊥ ⊥
      (Iso.refl _)).mp isUnramifiedEndoscopicTorusMatch_splitTorusGm_bot
  rcases D₀ with ⟨IG, IH, e, r, πG, πH, ψG, ψH, s, cr⟩
  dsimp only at hIG hIH he; subst hIG hIH; cases eq_of_heq he
  obtain ⟨hbot, -, hbG, -, hπG, _hπH, hπGeq, -, -, hkerG, -, -, hα, -, -⟩ := hD₀
  let D : UnramifiedEndoscopicTorusDatum ℚ_[3] splitTorusGm splitTorusGm :=
    ⟨⊥, ⊥, Iso.refl _, r, πG, πG, ψG, ψG, 1, cr⟩
  have hD : D.IsValid := ⟨hbot, hbot, hbG, hbG, hπG, hπG, hπGeq, hπGeq, by
      let K := AlgebraicClosure ℚ_[3]
      rw [show CommHopfAlgCat.baseChangeMap (K := K) (Iso.refl _).hom = 𝟙 _ from
        (CommHopfAlgCat.baseChangeFunctor (K := K)).map_id _]; ext x; rfl,
    hkerG, hkerG, Set.Subset.refl _, fun α ↦ ⟨(hα α).1, (hα α).2.1,
      ⟨fun _ ↦ rfl, fun _ ↦ α.2⟩, fun _ ↦ (hα α).2.1⟩, fun _ _ _ _ ↦ rfl, le_rfl⟩
  refine ⟨D, hD, rfl, (matchesAlongTorusIso_splitTorusGm_bot_iff 1 1).mpr rfl,
    (matchesAlongTorusIso_splitTorusGm_bot_iff _ _).mpr rfl,
    AlgHom.id ℂ _, fun _ _ ↦ 1, rfl, fun _ _ _ _ _ _ ↦ rfl, fun γ γH _ _ hm ↦ ?_⟩
  obtain rfl : γ = γH := (matchesAlongTorusIso_splitTorusGm_bot_iff γ γH).mp hm
  let μ : OrbitMeasureFamily ℚ_[3] splitTorusGm γ := fun c ↦ @Measure.dirac _ (borel _)
    (Quotient.mk (QuotientGroup.rightRel
      (centralizerSubgroup ℚ_[3] splitTorusGm (stableConjRep ℚ_[3] splitTorusGm γ c))) 1)
  have hfl := fundamental_lemma_sphericalHecke_of_isCocomm ℚ_[3] splitTorusGm γ
    (endoscopicKappa ℚ_[3] D hD γ hm.1) (endoscopicKappa_basepoint ℚ_[3] D hD γ hm.1) μ
  have hcm : D.IsCompatibleMeasures γ γ μ μ := by
    obtain ⟨μT, hHaar, hG, -⟩ := isCompatibleWeilOrbitMeasures_splitTorusGm γ
    refine ⟨μT, hHaar, hG, fun c ↦ ?_⟩
    obtain ⟨φ, g, hgc, hφt, hW⟩ := hG c
    refine ⟨φ, g, hgc, fun t tG htG ↦ (hφt t).trans ?_, hW⟩
    have hid : BialgHom.mapDomain D.e.inv.hom tG = tG :=
      WithConv.ofConv_injective (AlgHom.ext fun _ ↦ by rw [BialgHom.mapDomain_apply]; rfl)
    rw [hid, show CommHopfAlgCat.quotientPointsHom _ D.IH _ tG = genericFiberPointEquiv _ _ t.1
      from htG]; rfl
  exact ⟨hfl.1.symm ▸ one_ne_zero, hfl.1.symm ▸ one_ne_zero, hfl.2.1, fun _ _ ↦ rfl, fun _ ↦ rfl,
    fun c ↦ by rw [endoscopicKappa_eq_one_of_s_eq_one ℚ_[3] D hD γ hm.1 rfl c, one_mul],
    μ, μ, hcm, hfl.2.2⟩
end SphericalHeckeBaseCasesAndSharpness

/-! ### 4. Canonical Megatheorem Pillar (Uniform Spherical Hecke Fundamental Lemma) -/

section SphericalHeckeFundamentalLemmaPillar
end SphericalHeckeFundamentalLemmaPillar

/-! ### 5. Standard `@[megatheorem_corollary]` Consequences of Spherical Hecke Endoscopy -/

section SphericalHeckeEndoscopyCorollaries
variable (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (G H : TauCeti.FiniteTypeCommHopfAlgCat.{0, 0} 𝒪[F])
  (γ : LocalPoints F G) (γH : LocalPoints F H)
  (hG : TauCeti.reductiveCommHopfAlgPropertyOver 𝒪[F] G)
  (hH : TauCeti.reductiveCommHopfAlgPropertyOver 𝒪[F] H)
  (hγ : IsStronglyRegularSemisimple F G γ) (hγH : IsStronglyRegularSemisimple F H γH)
  (hmatch : IsUnramifiedEndoscopicMatching F G H γ γH)
include hG hH hγ hγH hmatch

end SphericalHeckeEndoscopyCorollaries
end AutomorphicForm
