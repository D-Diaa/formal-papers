module

public import PaperLib.GroupTheory.Finite.UpperPSeries
public import PaperLib.RepresentationTheory.BrauerBlock.BrauerBiorthogonality
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RingTheory.Henselian.Basic

import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
import TauCeti.RingTheory.RootsOfUnity.Henselian

/-!
# Linear Brauer Characters, Henselian Character Lifting, and Projective Cover Twisting

Over a $p$-modular system $(K, R, F)$ for finite $G$, $\mathrm{Hom}(G, F^\times) \simeq^*
\mathrm{LBr}(G) \simeq^* \mathrm{Hom}(G / ([G, G] \sqcup O^{p'}(G)), R^\times)$ via Hensel's lemma;
twisting preserves simple modules, projective covers, and inner products; and $\bigcap_{\lambda}
\ker(\lambda) = [G, G] \sqcup O^{p'}(G)$ when $F[G]$ is Schur-split over $F$.

## Main declarations

* `not_dvd_orderOf_units_of_charP`, `TauCeti.henselianCharLiftEquiv`, `TauCeti.henselianCharLift`,
  `TauCeti.LinearBrauerChar`, `TauCeti.linearBrauerCharEquiv`
* `Representation.charTwistOfModule'SemilinearEquiv`, `Representation.charTwistMap`,
  `TauCeti.charTwistFG`, `TauCeti.charTwistProj`, `TauCeti.brauerCharacter_charTwistFG`,
  `TauCeti.projectiveModuleCharacter_charTwistProj`,
  `TauCeti.ClassFunction.characterPairing_charTwist`,
  `TauCeti.exists_linearEquiv_and_projectiveModuleCharacter_of_brauerCharacter_eq_mul`,
  `TauCeti.LinearBrauerChar.iInf_ker_eq_commutator_sup_piResidual`
-/

public section
open CategoryTheory MonoidAlgebra MonoidalCategory
open scoped MonoidAlgebra TensorProduct IsMulCommutative
universe u v w w'
/-! ### 1. Characteristic-$p$ Linear Characters and Common Kernel Identity -/
private lemma not_dvd_card_quotient_commutator_sup_piResidual (p : ℕ) [Fact p.Prime] (G : Type*)
    [Group G] [Finite G] :
    ¬ p ∣ Nat.card (G ⧸ (commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G)) := fun hdvd ↦
  (isPiGroup_iff_prime_dvd_card.mp
    (Subgroup.isPiGroup_quotient_commutator_sup_piResidual ({p}ᶜ : Set ℕ) G) p Fact.out hdvd)
    (Set.mem_singleton p)
section ModularLinearCharKernel
variable {p : ℕ} {F : Type u} {G : Type v} [Field F] [Fact p.Prime] [CharP F p] [Group G]
private lemma eq_one_of_pow_prime_pow_eq_one {u : Fˣ} {k : ℕ} (h : u ^ p ^ k = 1) : u = 1 := by
  have hsub : ((u : F) - 1) ^ p ^ k = 0 := by
    rw [sub_pow_char_pow, one_pow, ← Units.val_pow_eq_pow_val, h, Units.val_one, sub_self]
  exact Units.ext (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub))

/-- In characteristic $p$, no unit of finite order in $F^\times$ has order divisible by $p$. -/
theorem not_dvd_orderOf_units_of_charP {u : Fˣ} (hu : IsOfFinOrder u) : ¬ p ∣ orderOf u := by
  rintro ⟨k, hk⟩; have hu1 : u ^ k = 1 := eq_one_of_pow_prime_pow_eq_one (p := p) (k := 1)
    (by rw [pow_one, ← pow_mul, mul_comm, ← hk, pow_orderOf_eq_one])
  obtain ⟨m, hm⟩ := orderOf_dvd_of_pow_eq_one hu1
  have hp1 : p * m = 1 := Nat.eq_of_mul_eq_mul_left (orderOf_pos_iff.mpr hu)
    (by calc orderOf u * (p * m) = p * (orderOf u * m) := by ring
      _ = orderOf u * 1 := by rw [← hm, ← hk, mul_one])
  exact (Fact.out : p.Prime).ne_one (Nat.eq_one_of_mul_eq_one_right hp1)

/-- For finite $G$ and $\mathrm{char}(F) = p$, every $\chi : G \to^* F^\times$ has $p'$-order. -/
theorem MonoidHom.not_dvd_orderOf_apply_units [Finite G] (χ : G →* Fˣ) (g : G) :
    ¬ p ∣ orderOf (χ g) :=
  not_dvd_orderOf_units_of_charP <| isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf g,
    orderOf_pos_iff.mpr (isOfFinOrder_of_finite g), by rw [← map_pow, pow_orderOf_eq_one, map_one]⟩

/-- Every $\chi : G \to^* F^\times$ of finite $G$ vanishes on $[G, G] \sqcup O^{p'}(G)$. -/
theorem MonoidHom.commutator_sup_piResidual_le_ker [Finite G] (χ : G →* Fˣ) :
    commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G ≤ χ.ker := by
  refine sup_le (Group.Abelianization.commutator_le_ker χ) ?_
  rw [Subgroup.piResidual_compl_singleton_eq_closure_isPGroup (Fact.out : p.Prime),
    Subgroup.closure_le]; intro g hg; obtain ⟨k, hk⟩ := hg ⟨g, Subgroup.mem_zpowers g⟩
  have hgk : g ^ p ^ k = 1 := congrArg Subtype.val hk
  exact MonoidHom.mem_ker.mpr (eq_one_of_pow_prime_pow_eq_one (by rw [← map_pow, hgk, map_one]))

/-- **Common kernel of characteristic-$p$ linear characters**: when $F[G]$ is Schur-split over $F$,
$\bigcap_{\chi \in \mathrm{Hom}(G, F^\times)} \ker(\chi) = [G, G] \sqcup O^{p'}(G)$. -/
theorem MonoidAlgebra.iInf_ker_monoidHom_units_eq_commutator_sup_piResidual [Finite G]
    [Algebra.IsSchurSplit F F[G]] :
    (⨅ χ : G →* Fˣ, χ.ker) = commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G := by
  let N : Subgroup G := commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G
  refine le_antisymm ?_ (le_iInf fun χ ↦ χ.commutator_sup_piResidual_le_ker)
  have _ := Subgroup.isMulCommutative_quotient_commutator_sup_piResidual ({p}ᶜ : Set ℕ) G
  let instComm : CommGroup (G ⧸ N) :=
    { (inferInstance : Group (G ⧸ N)) with mul_comm := fun a b ↦ mul_comm' a b }
  have hQunit : IsUnit (Nat.card (G ⧸ N) : F) := IsUnit.mk0 _ ((CharP.cast_eq_zero_iff F p _
    ).not.mpr (not_dvd_card_quotient_commutator_sup_piResidual p G))
  have hbot := @MonoidAlgebra.iInf_ker_monoidHom_units F (G ⧸ N) _ instComm _ hQunit inferInstance
  intro g hg; rw [← QuotientGroup.eq_one_iff, ← Subgroup.mem_bot, ← hbot, Subgroup.mem_iInf]
  exact fun ψ ↦ Subgroup.mem_iInf.mp hg (ψ.comp (QuotientGroup.mk' N))
end ModularLinearCharKernel
/-! ### 2. Henselian $p'$-Character Lift and the Group $\mathrm{LBr}(G)$ -/

namespace TauCeti
section HenselianLiftPrelim
variable {p : ℕ} {R : Type u} {F : Type v} [CommRing R] [Field F] [Algebra R F]
private noncomputable def residueFieldRingEquiv [IsLocalRing R]
    (hπ_surj : Function.Surjective (algebraMap R F))
    (hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R) :
    IsLocalRing.ResidueField R ≃+* F :=
  (Ideal.quotEquivOfEq hπ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hπ_surj)

private lemma isUnit_of_not_dvd_charP [IsLocalRing R] [CharP F p]
    (hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R) {m : ℕ} (hm : ¬ p ∣ m) :
    IsUnit (m : R) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← hπ_ker, RingHom.mem_ker, map_natCast]
  exact (CharP.cast_eq_zero_iff F p m).not.mpr hm

private lemma units_eq_of_pow_eq_one_of_algebraMap_eq [HenselianLocalRing R] [CharP F p]
    (hπ_surj : Function.Surjective (algebraMap R F))
    (hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R) {n : ℕ} (hn : ¬ p ∣ n)
    {u₁ u₂ : Rˣ} (h₁ : u₁ ^ n = 1) (h₂ : u₂ ^ n = 1)
    (hF : algebraMap R F (u₁ : R) = algebraMap R F (u₂ : R)) : u₁ = u₂ :=
  Units.ext <| eq_of_residue_eq_of_pow_eq_one (isUnit_of_not_dvd_charP (p := p) hπ_ker hn)
    (by rw [← Units.val_pow_eq_pow_val, h₁, Units.val_one])
    (by rw [← Units.val_pow_eq_pow_val, h₂, Units.val_one])
    ((residueFieldRingEquiv hπ_surj hπ_ker).injective hF)
end HenselianLiftPrelim
section HenselianLift
variable {p : ℕ} {R : Type u} {F : Type v} {G : Type w} [CommRing R] [HenselianLocalRing R]
  [Field F] [Algebra R F] [Fact p.Prime] [CharP F p] [Group G] [Finite G]
  (hπ_surj : Function.Surjective (algebraMap R F))
  (hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R)
/-- **Henselian character-group equivalence**
$\mathrm{Hom}(G / ([G, G] \sqcup O^{p'}(G)), R^\times) \simeq^* \mathrm{Hom}(G, F^\times)$. -/
noncomputable def henselianCharLiftEquiv :
    (G ⧸ (commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G) →* Rˣ) ≃* (G →* Fˣ) :=
  let N : Subgroup G := commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G
  let _ := Fintype.ofFinite (G ⧸ N)
  have hm_ndvd : ¬ p ∣ Nat.card (G ⧸ N) := not_dvd_card_quotient_commutator_sup_piResidual p G
  have hm_unit : IsUnit (Nat.card (G ⧸ N) : R) := isUnit_of_not_dvd_charP (p := p) hπ_ker hm_ndvd
  let eRoots := (rootsOfUnityEquivResidueField hm_unit).trans (MulEquiv.restrictRootsOfUnity
    (residueFieldRingEquiv hπ_surj hπ_ker).toMulEquiv (Nat.card (G ⧸ N)))
  MulEquiv.ofBijective
    ({ toFun := fun ψ ↦ (Units.map (algebraMap R F : R →* F)).comp (ψ.comp (QuotientGroup.mk' N))
       map_one' := MonoidHom.ext fun _ ↦ Units.ext (map_one (algebraMap R F))
       map_mul' := fun _ _ ↦ MonoidHom.ext fun _ ↦ Units.ext (map_mul (algebraMap R F) _ _) } :
      (G ⧸ N →* Rˣ) →* (G →* Fˣ))
    ⟨fun ψ₁ ψ₂ h ↦ MonoidHom.ext fun q ↦ QuotientGroup.induction_on q fun g ↦
        units_eq_of_pow_eq_one_of_algebraMap_eq hπ_surj hπ_ker hm_ndvd
          (by rw [← map_pow, ← Fintype.card_eq_nat_card, pow_card_eq_one, map_one])
          (by rw [← map_pow, ← Fintype.card_eq_nat_card, pow_card_eq_one, map_one])
          (congrArg (fun φ : G →* Fˣ ↦ (φ g : F)) h),
      fun χ ↦ by
        let χQ := QuotientGroup.lift N χ (χ.commutator_sup_piResidual_le_ker (p := p))
        let χμ : G ⧸ N →* rootsOfUnity (Nat.card (G ⧸ N)) F :=
          { toFun := fun q ↦ ⟨χQ q, (mem_rootsOfUnity (Nat.card (G ⧸ N)) (χQ q)).mpr <| by
              rw [← map_pow, ← Fintype.card_eq_nat_card, pow_card_eq_one, map_one]⟩
            map_one' := by ext; simp, map_mul' := fun _ _ ↦ by ext; simp }
        refine ⟨(rootsOfUnity (Nat.card (G ⧸ N)) R).subtype.comp (eRoots.symm.toMonoidHom.comp χμ),
          MonoidHom.ext fun g ↦ Units.ext ?_⟩
        let ζ := eRoots.symm (χμ (QuotientGroup.mk' N g))
        have h1 : algebraMap R F ((ζ : Rˣ) : R) = residueFieldRingEquiv hπ_surj hπ_ker
            ((rootsOfUnityEquivResidueField hm_unit ζ : (IsLocalRing.ResidueField R)ˣ) : _) := by
          rw [coe_rootsOfUnityEquivResidueField]; rfl
        exact h1.trans (congrArg (fun x : rootsOfUnity (Nat.card (G ⧸ N)) F ↦ ((x : Fˣ) : F))
          (eRoots.apply_symm_apply (χμ (QuotientGroup.mk' N g))))⟩

theorem henselianCharLiftEquiv_def
    (ψ : G ⧸ (commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G) →* Rˣ) :
    henselianCharLiftEquiv (p := p) hπ_surj hπ_ker ψ = (Units.map (algebraMap R F : R →* F)).comp
      (ψ.comp (QuotientGroup.mk' (commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G))) := (rfl)

@[simp, grind =] theorem coe_henselianCharLiftEquiv_apply
    (ψ : G ⧸ (commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G) →* Rˣ) (g : G) :
    ((henselianCharLiftEquiv (p := p) hπ_surj hπ_ker ψ g : Fˣ) : F) = algebraMap R F
      ((ψ (QuotientGroup.mk' (commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G) g) : Rˣ) : R) :=
  (rfl)

/-- **Henselian $p'$-character lift** $(G \to^* F^\times) \to^* (G \to^* R^\times)$. -/
noncomputable def henselianCharLift : (G →* Fˣ) →* (G →* Rˣ) where
  toFun χ := ((henselianCharLiftEquiv (p := p) hπ_surj hπ_ker).symm χ).comp
    (QuotientGroup.mk' (commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G))
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

theorem henselianCharLift_def (χ : G →* Fˣ) : henselianCharLift (p := p) hπ_surj hπ_ker χ =
    ((henselianCharLiftEquiv (p := p) hπ_surj hπ_ker).symm χ).comp
      (QuotientGroup.mk' (commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G)) := (rfl)

@[simp, grind =] theorem algebraMap_henselianCharLift (χ : G →* Fˣ) (g : G) :
    algebraMap R F ((henselianCharLift (p := p) hπ_surj hπ_ker χ g : Rˣ) : R) = (χ g : F) :=
  congrArg (fun φ : G →* Fˣ ↦ (φ g : F))
    ((henselianCharLiftEquiv hπ_surj hπ_ker).apply_symm_apply χ)

@[simp, grind =] theorem unitsMap_comp_henselianCharLift (χ : G →* Fˣ) :
    (Units.map (algebraMap R F : R →* F)).comp (henselianCharLift (p := p) hπ_surj hπ_ker χ) = χ :=
  MonoidHom.ext fun g ↦ Units.ext (algebraMap_henselianCharLift hπ_surj hπ_ker χ g)

theorem commutator_sup_piResidual_le_ker_henselianCharLift (χ : G →* Fˣ) : commutator G ⊔
    Subgroup.piResidual ({p}ᶜ : Set ℕ) G ≤ (henselianCharLift (p := p) hπ_surj hπ_ker χ).ker :=
  fun g hg ↦ by rw [MonoidHom.mem_ker, henselianCharLift_def, MonoidHom.comp_apply,
    QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).mpr hg, map_one]

/-- Every value $\hat{\chi}(g) \in R^\times$ of the Henselian lift has $p'$-order. -/
theorem not_dvd_orderOf_henselianCharLift (χ : G →* Fˣ) (g : G) :
    ¬ p ∣ orderOf (henselianCharLift (p := p) hπ_surj hπ_ker χ g) := by
  let Q := G ⧸ (commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G); let _ := Fintype.ofFinite Q
  exact fun hdvd ↦ not_dvd_card_quotient_commutator_sup_piResidual p G
    (hdvd.trans <| orderOf_dvd_of_pow_eq_one <| by rw [henselianCharLift_def, MonoidHom.comp_apply,
      ← map_pow, ← Fintype.card_eq_nat_card, pow_card_eq_one, map_one])

/-- **Uniqueness of the Henselian $p'$-character lift** $G \to^* R^\times$ reducing to $\chi$. -/
theorem eq_henselianCharLift_of_not_dvd_orderOf {χ : G →* Fˣ} {ψ : G →* Rˣ}
    (hord : ∀ g, ¬ p ∣ orderOf (ψ g)) (hred : ∀ g, algebraMap R F ((ψ g : Rˣ) : R) = (χ g : F)) :
    ψ = henselianCharLift (p := p) hπ_surj hπ_ker χ :=
  MonoidHom.ext fun g ↦ units_eq_of_pow_eq_one_of_algebraMap_eq hπ_surj hπ_ker
    (fun hdvd ↦ ((Fact.out : p.Prime).dvd_mul.mp hdvd).elim (hord g)
      (not_dvd_orderOf_henselianCharLift hπ_surj hπ_ker χ g))
    (by rw [pow_mul, pow_orderOf_eq_one, one_pow])
    (by rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]) (by simp [hred g])

include hπ_surj hπ_ker in
/-- Sharp existence and uniqueness of the $p'$-order lift $G \to^* R^\times$ of $\chi$. -/
theorem existsUnique_henselianCharLift (χ : G →* Fˣ) : ∃! ψ : G →* Rˣ,
    (∀ g, ¬ p ∣ orderOf (ψ g)) ∧ ∀ g, algebraMap R F ((ψ g : Rˣ) : R) = (χ g : F) :=
  ⟨henselianCharLift (p := p) hπ_surj hπ_ker χ, ⟨not_dvd_orderOf_henselianCharLift hπ_surj hπ_ker χ,
    algebraMap_henselianCharLift hπ_surj hπ_ker χ⟩,
    fun _ h ↦ eq_henselianCharLift_of_not_dvd_orderOf hπ_surj hπ_ker h.1 h.2⟩

/-- The Henselian lift $\hat{\chi} : G \to^* R^\times$ has the exact same kernel as $\chi$. -/
@[simp, grind =] theorem ker_henselianCharLift (χ : G →* Fˣ) :
    (henselianCharLift (p := p) hπ_surj hπ_ker χ).ker = χ.ker := by
  ext g; simp only [MonoidHom.mem_ker]
  exact ⟨fun h1 ↦ Units.ext (by simp [← algebraMap_henselianCharLift hπ_surj hπ_ker χ g, h1]),
    fun h1 ↦ units_eq_of_pow_eq_one_of_algebraMap_eq hπ_surj hπ_ker
      (not_dvd_orderOf_henselianCharLift hπ_surj hπ_ker χ g) (pow_orderOf_eq_one _) (one_pow _)
      (by simp [h1])⟩
end HenselianLift
section PModularLinear
variable {p : ℕ} {R K F G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field F] [Algebra R F] [Fact p.Prime] [CharP F p] [Group G] [Finite G]
private noncomputable def baseChangeOfLinearCharacterEquiv {A : Type u} [CommRing A] [Algebra R A]
    (ψ : G →* Rˣ) (χA : G →* Aˣ) (hχA : ∀ g, (χA g : A) = algebraMap R A ((ψ g : Rˣ) : R)) :
    (_root_.Representation.baseChange A (_root_.Representation.ofLinearCharacter ψ)).Equiv
      (_root_.Representation.ofLinearCharacter χA) where
  toLinearEquiv := TensorProduct.AlgebraTensorModule.rid R A A
  isIntertwining' g := TensorProduct.AlgebraTensorModule.ext fun a r ↦ by
    simp [_root_.Representation.ofLinearCharacter_apply, LinearMap.baseChange_tmul,
      Algebra.smul_def, hχA g, mul_assoc, mul_left_comm]
section ExplicitSplit
variable (hπ_surj : Function.Surjective (algebraMap R F))
  (hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R)
/-- **Brauer character of $F_\chi$**: $\varphi_{F_\chi}(g) = \iota_K(\hat{\chi}(g))$ on $G^0$. -/
theorem brauerCharacter_ofLinearCharacter (χ : G →* Fˣ) (g : pRegularSet p G) :
    brauerCharacter (p := p) (K := K) hπ_surj hπ_ker
        (asModuleFG (_root_.Representation.ofLinearCharacter χ)) g =
      algebraMap R K ((henselianCharLift (p := p) hπ_surj hπ_ker χ g.1 : Rˣ) : R) := by
  let ψ := henselianCharLift (p := p) hπ_surj hπ_ker χ
  let χK : G →* Kˣ := (Units.map (algebraMap R K : R →* K)).comp ψ
  let _ : Module.Finite F[G] (_root_.Representation.baseChange F
    (_root_.Representation.ofLinearCharacter ψ)).asModule := .of_restrictScalars_finite F F[G] _
  let _ : Module.Finite F[G] (_root_.Representation.ofLinearCharacter χ).asModule :=
    .of_restrictScalars_finite F F[G] _
  have hd : decompositionMapK0 (K := K) hπ_surj hπ_ker
      (ExactK0.of (asModuleFG (_root_.Representation.ofLinearCharacter χK))) =
      ExactK0.of (asModuleFG (_root_.Representation.ofLinearCharacter χ)) := by
    rw [decompositionMapK0_of_lattice hπ_surj hπ_ker (_root_.Representation.ofLinearCharacter χK)
      (_root_.Representation.ofLinearCharacter ψ) (baseChangeOfLinearCharacterEquiv ψ χK
        fun _ ↦ rfl)]
    exact ExactK0.of_congr (Representation.asModuleLinearEquivOfEquiv
      (baseChangeOfLinearCharacterEquiv ψ χ fun x ↦
        (algebraMap_henselianCharLift hπ_surj hπ_ker χ x).symm)).toFGModuleCatIso
  have hK : fdRepK0RingEquiv K G (ExactK0.of (FDRep.ofLinearCharacter χK)) =
      ExactK0.of (asModuleFG (_root_.Representation.ofLinearCharacter χK)) := by
    rw [FDRep.ofLinearCharacter_def, fdRepK0RingEquiv_of]; rfl
  rw [brauerCharacter_def, ← hd, brauerCharacterK0_decompositionMapK0, ← hK,
    groupAlgebraCharacterK0_fdRepK0RingEquiv_of, FDRep.char_ofLinearCharacter]; rfl

/-- Distinct $\chi_1, \chi_2 : G \to^* F^\times$ afford distinct Brauer characters on $G^0$. -/
theorem brauerCharacter_ofLinearCharacter_injective :
    Function.Injective (fun χ : G →* Fˣ ↦ brauerCharacter (p := p) (K := K) hπ_surj hπ_ker
      (asModuleFG (_root_.Representation.ofLinearCharacter χ))) := by
  intro χ₁ χ₂ hEq; ext g; let a := (orderOf g).factorization p
  have hb_ndvd : ¬ p ∣ orderOf g / p ^ a :=
    Nat.not_dvd_ordCompl Fact.out (orderOf_pos_iff.mpr (isOfFinOrder_of_finite g)).ne'
  have hgpa_reg : IsPRegularElem p (g ^ p ^ a) := (isPRegularElem_of_prime_iff Fact.out _).mpr
    ⟨isOfFinOrder_of_finite _, fun hdvd ↦ hb_ndvd (hdvd.trans <| orderOf_dvd_of_pow_eq_one <| by
      rw [← pow_mul, Nat.mul_div_cancel' (Nat.ordProj_dvd (orderOf g) p), pow_orderOf_eq_one])⟩
  have hval := congrFun hEq ⟨g ^ p ^ a, hgpa_reg⟩; dsimp only at hval
  rw [brauerCharacter_ofLinearCharacter, brauerCharacter_ofLinearCharacter] at hval
  have hpa : χ₁ (g ^ p ^ a) = χ₂ (g ^ p ^ a) := Units.ext <| by
    rw [← algebraMap_henselianCharLift (p := p) hπ_surj hπ_ker χ₁,
      ← algebraMap_henselianCharLift (p := p) hπ_surj hπ_ker χ₂, IsFractionRing.injective R K hval]
  exact congrArg Units.val <| mul_inv_eq_one.mp <| eq_one_of_pow_prime_pow_eq_one (p := p) (k := a)
    (by rw [mul_pow, inv_pow, ← map_pow, ← map_pow, hpa, mul_inv_cancel])

variable (p K) in
/-- Predicate characterizing **linear Brauer characters** $\varphi : G^0 \to K$. -/
def IsLinearBrauerChar (φ : pRegularSet p G → K) : Prop :=
  ∃ χ : G →* Fˣ, brauerCharacter (p := p) (K := K) hπ_surj hπ_ker
    (asModuleFG (_root_.Representation.ofLinearCharacter χ)) = φ

theorem isLinearBrauerChar_def (φ : pRegularSet p G → K) :
    IsLinearBrauerChar p K hπ_surj hπ_ker φ = (∃ χ : G →* Fˣ, brauerCharacter (p := p) (K := K)
      hπ_surj hπ_ker (asModuleFG (_root_.Representation.ofLinearCharacter χ)) = φ) := (rfl)

@[simp, grind =] theorem isLinearBrauerChar_iff (φ : pRegularSet p G → K) :
    IsLinearBrauerChar p K hπ_surj hπ_ker φ ↔ ∃ χ : G →* Fˣ, brauerCharacter (p := p) (K := K)
      hπ_surj hπ_ker (asModuleFG (_root_.Representation.ofLinearCharacter χ)) = φ := Iff.rfl

/-- $\varphi$ is a linear Brauer character iff $\varphi = \varphi_V$ with $\dim_F V = 1$. -/
theorem isLinearBrauerChar_iff_exists_finrank_eq_one (φ : pRegularSet p G → K) :
    IsLinearBrauerChar p K hπ_surj hπ_ker φ ↔ ∃ V : FGModuleCat.{u} F[G],
      (let _ : Module F V := Module.restrictScalars F F[G] V; Module.finrank F V = 1) ∧
        brauerCharacter (p := p) (K := K) hπ_surj hπ_ker V = φ := by
  let _ := Fintype.ofFinite G; let _ : Module.Finite F F[G] := .of_basis (MonoidAlgebra.basis G F)
  refine ⟨fun ⟨χ, hχ⟩ ↦ ⟨asModuleFG (_root_.Representation.ofLinearCharacter χ),
    (_root_.Representation.finrank_moduleCat_asModule _).trans (Module.finrank_self F), hχ⟩, ?_⟩
  rintro ⟨V, hfin1, rfl⟩; let _ : Module F V.obj := Module.restrictScalars F F[G] V.obj
  have : IsScalarTower F F[G] V.obj := IsScalarTower.restrictScalars F F[G] V.obj
  have : Module.Finite F[G] V.obj := (ModuleCat.isFG_iff V.obj).mp V.property
  have : Module.Finite F V.obj := .trans F[G] V.obj
  obtain ⟨χ, ⟨e⟩⟩ := (_root_.Representation.finrank_eq_one_iff_exists_equiv_ofLinearCharacter
    (_root_.Representation.ofModule' (k := F) (G := G) V.obj)).mp hfin1
  exact ⟨χ, brauerCharacter_congr hπ_surj hπ_ker ((Representation.asModuleLinearEquivOfEquiv
    e.symm).trans (Representation.ofModule'AsModuleEquiv V.obj))⟩

/-- Over `[CharZero K]`, $\varphi \in \mathrm{LBr}(G)$ iff $\varphi = \varphi_S$ for simple $S$ with
$\varphi(1) = 1$. -/
theorem isLinearBrauerChar_iff_exists_isSimpleModule_and_apply_one_eq_one [CharZero K]
    (φ : pRegularSet p G → K) : IsLinearBrauerChar p K hπ_surj hπ_ker φ ↔
      (∃ S : FGModuleCat.{u} F[G], IsSimpleModule F[G] S ∧
        brauerCharacter (p := p) (K := K) hπ_surj hπ_ker S = φ) ∧ φ 1 = 1 := by
  refine ⟨?_, fun ⟨⟨S, _, hS⟩, h1⟩ ↦ (isLinearBrauerChar_iff_exists_finrank_eq_one hπ_surj
    hπ_ker φ).mpr ⟨S, Nat.cast_eq_one.mp (by rwa [← hS, brauerCharacter_apply_one] at h1), hS⟩⟩
  rintro ⟨χ, rfl⟩; let _ := Fintype.ofFinite G
  exact ⟨⟨asModuleFG (_root_.Representation.ofLinearCharacter χ),
    (_root_.Representation.irreducible_iff_isSimpleModule_asModule _).mp
      (_root_.Representation.isIrreducible_ofLinearCharacter χ), rfl⟩,
    by rw [brauerCharacter_ofLinearCharacter, val_one_pRegularSet, map_one, Units.val_one, map_one]⟩

variable (p K G) in
/-- **The group $\mathrm{LBr}(G)$ of linear Brauer characters** on $G^0$ with values in $K$. -/
structure LinearBrauerChar where
  /-- Underlying function $G^0 \to K$ on $p$-regular elements. -/
  toFun : pRegularSet p G → K
  /-- Proof that `toFun` is afforded by a one-dimensional $F[G]$-representation. -/
  isLinearBrauerChar' : IsLinearBrauerChar p K hπ_surj hπ_ker toFun
end ExplicitSplit

namespace LinearBrauerChar
variable {hπ_surj : Function.Surjective (algebraMap R F)}
  {hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R}
/-- Evaluation coercion for `LinearBrauerChar` as functions $G^0 \to K$. -/
instance instFunLike : FunLike (LinearBrauerChar p K G hπ_surj hπ_ker) (pRegularSet p G) K where
  coe := LinearBrauerChar.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

@[ext] theorem ext {φ ψ : LinearBrauerChar p K G hπ_surj hπ_ker} (h : ∀ g, φ g = ψ g) : φ = ψ :=
  DFunLike.ext φ ψ h

theorem isLinearBrauerChar (φ : LinearBrauerChar p K G hπ_surj hπ_ker) :
    IsLinearBrauerChar p K hπ_surj hπ_ker φ := φ.isLinearBrauerChar'

variable (hπ_surj hπ_ker) in
/-- Canonical constructor sending $\chi : G \to^* F^\times$ to its linear Brauer character. -/
noncomputable def ofLinearCharacter (χ : G →* Fˣ) : LinearBrauerChar p K G hπ_surj hπ_ker :=
  ⟨_, (isLinearBrauerChar_iff hπ_surj hπ_ker _).mpr ⟨χ, rfl⟩⟩

@[simp, grind =] theorem ofLinearCharacter_apply (χ : G →* Fˣ) (g : pRegularSet p G) :
    ofLinearCharacter (p := p) (K := K) (G := G) hπ_surj hπ_ker χ g =
      algebraMap R K ((henselianCharLift (p := p) hπ_surj hπ_ker χ g.1 : Rˣ) : R) :=
  brauerCharacter_ofLinearCharacter hπ_surj hπ_ker χ g

@[simp] theorem coe_ofLinearCharacter (χ : G →* Fˣ) :
    (ofLinearCharacter (p := p) (K := K) (G := G) hπ_surj hπ_ker χ : pRegularSet p G → K) =
      brauerCharacter hπ_surj hπ_ker (asModuleFG (_root_.Representation.ofLinearCharacter χ)) := by
  rfl

/-- Trivial linear Brauer character $1 \in \mathrm{LBr}(G)$. -/
noncomputable instance instOne : One (LinearBrauerChar p K G hπ_surj hπ_ker) :=
  ⟨⟨1, (isLinearBrauerChar_iff hπ_surj hπ_ker _).mpr ⟨1, funext fun _ ↦ by
    rw [brauerCharacter_ofLinearCharacter, map_one, MonoidHom.one_apply, Units.val_one, map_one,
      Pi.one_apply]⟩⟩⟩

/-- Pointwise multiplication on $\mathrm{LBr}(G)$. -/
noncomputable instance instMul : Mul (LinearBrauerChar p K G hπ_surj hπ_ker) :=
  ⟨fun φ ψ ↦ ⟨⇑φ * ⇑ψ, by
    obtain ⟨χ₁, h₁⟩ := (isLinearBrauerChar_iff hπ_surj hπ_ker _).mp φ.isLinearBrauerChar
    obtain ⟨χ₂, h₂⟩ := (isLinearBrauerChar_iff hπ_surj hπ_ker _).mp ψ.isLinearBrauerChar
    refine (isLinearBrauerChar_iff hπ_surj hπ_ker _).mpr ⟨χ₁ * χ₂, funext fun g ↦ ?_⟩
    simp [← congrFun h₁ g, ← congrFun h₂ g, brauerCharacter_ofLinearCharacter]⟩⟩

/-- Inverse $\varphi^{-1}(g) = \varphi(g^{-1})$ on $\mathrm{LBr}(G)$. -/
noncomputable instance instInv : Inv (LinearBrauerChar p K G hπ_surj hπ_ker) :=
  ⟨fun φ ↦ ⟨fun g ↦ φ g⁻¹, by
    obtain ⟨χ, h⟩ := (isLinearBrauerChar_iff hπ_surj hπ_ker _).mp φ.isLinearBrauerChar
    refine (isLinearBrauerChar_iff hπ_surj hπ_ker _).mpr ⟨χ⁻¹, funext fun g ↦ ?_⟩
    rw [← congrFun h g⁻¹, brauerCharacter_ofLinearCharacter, brauerCharacter_ofLinearCharacter,
      map_inv, MonoidHom.inv_apply, ← map_inv, val_inv_pRegularSet]⟩⟩

@[simp, grind =] theorem one_apply (g : pRegularSet p G) :
    (1 : LinearBrauerChar p K G hπ_surj hπ_ker) g = 1 := by rfl

@[simp, grind =] theorem mul_apply (φ ψ : LinearBrauerChar p K G hπ_surj hπ_ker)
    (g : pRegularSet p G) : (φ * ψ) g = φ g * ψ g := by rfl

@[simp, grind =] theorem inv_apply (φ : LinearBrauerChar p K G hπ_surj hπ_ker)
    (g : pRegularSet p G) : φ⁻¹ g = φ g⁻¹ := by rfl

/-- Pointwise commutative group structure on $\mathrm{LBr}(G)$. -/
noncomputable instance instCommGroup : CommGroup (LinearBrauerChar p K G hπ_surj hπ_ker) where
  mul_assoc _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  one_mul _ := ext fun _ ↦ one_mul _
  mul_one _ := ext fun _ ↦ mul_one _
  inv_mul_cancel φ := ext fun g ↦ by
    obtain ⟨χ, hχ⟩ := (isLinearBrauerChar_iff hπ_surj hπ_ker _).mp φ.isLinearBrauerChar
    rw [mul_apply, inv_apply, one_apply, ← congrFun hχ g⁻¹, ← congrFun hχ g,
      brauerCharacter_ofLinearCharacter, brauerCharacter_ofLinearCharacter, val_inv_pRegularSet,
      map_inv, ← map_mul, Units.inv_mul, map_one]
  mul_comm _ _ := ext fun _ ↦ mul_comm _ _

@[simp, grind =] theorem apply_one (φ : LinearBrauerChar p K G hπ_surj hπ_ker) : φ 1 = 1 := by
  obtain ⟨χ, hχ⟩ := (isLinearBrauerChar_iff hπ_surj hπ_ker _).mp φ.isLinearBrauerChar
  rw [← congrFun hχ 1, brauerCharacter_ofLinearCharacter, val_one_pRegularSet, map_one,
    Units.val_one, map_one]

@[simp, grind =] theorem apply_mul_apply_inv (φ : LinearBrauerChar p K G hπ_surj hπ_ker)
    (g : pRegularSet p G) : φ g * φ g⁻¹ = 1 := by
  rw [← inv_apply, ← mul_apply, mul_inv_cancel, one_apply]

variable (hπ_surj hπ_ker) in
/-- Canonical multiplicative isomorphism $\mathrm{LBr}(G) \simeq^* \mathrm{Hom}(G, F^\times)$. -/
noncomputable def _root_.TauCeti.linearBrauerCharEquiv :
    LinearBrauerChar p K G hπ_surj hπ_ker ≃* (G →* Fˣ) :=
  (MulEquiv.ofBijective
    ({ toFun := ofLinearCharacter (p := p) (K := K) (G := G) hπ_surj hπ_ker
       map_one' := ext fun _ ↦ by simp, map_mul' := fun _ _ ↦ ext fun _ ↦ by simp }
      : (G →* Fˣ) →* LinearBrauerChar p K G hπ_surj hπ_ker)
    ⟨fun _ _ h ↦ brauerCharacter_ofLinearCharacter_injective hπ_surj hπ_ker
        (congrArg DFunLike.coe h), fun φ ↦
      let ⟨χ, hχ⟩ := (isLinearBrauerChar_iff hπ_surj hπ_ker _).mp φ.isLinearBrauerChar
      ⟨χ, ext (congrFun hχ)⟩⟩).symm

@[simp, grind =] theorem _root_.TauCeti.linearBrauerCharEquiv_symm_apply (χ : G →* Fˣ) :
    (linearBrauerCharEquiv (p := p) (K := K) (G := G) hπ_surj hπ_ker).symm χ =
      ofLinearCharacter hπ_surj hπ_ker χ := by unfold linearBrauerCharEquiv; rfl

@[simp, grind =] theorem _root_.TauCeti.linearBrauerCharEquiv_ofLinearCharacter (χ : G →* Fˣ) :
    linearBrauerCharEquiv hπ_surj hπ_ker (ofLinearCharacter (p := p) (K := K) hπ_surj hπ_ker χ) =
      χ := by rw [← linearBrauerCharEquiv_symm_apply, MulEquiv.apply_symm_apply]

@[simp, grind =] theorem _root_.TauCeti.ofLinearCharacter_linearBrauerCharEquiv
    (φ : LinearBrauerChar p K G hπ_surj hπ_ker) :
    ofLinearCharacter hπ_surj hπ_ker (linearBrauerCharEquiv hπ_surj hπ_ker φ) = φ := by
  rw [← linearBrauerCharEquiv_symm_apply, MulEquiv.symm_apply_apply]

variable (hπ_surj hπ_ker) in
/-- Composite isomorphism $\mathrm{LBr}(G) \simeq^* \mathrm{Hom}(G / ([G, G] \sqcup O^{p'}(G)),
R^\times)$. -/
noncomputable def _root_.TauCeti.linearBrauerCharEquivQuotientHom :
    LinearBrauerChar p K G hπ_surj hπ_ker ≃*
      (G ⧸ (commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G) →* Rˣ) :=
  (linearBrauerCharEquiv hπ_surj hπ_ker).trans (henselianCharLiftEquiv (p := p) hπ_surj hπ_ker).symm

/-- **Ordinary $p'$-order character lift** $\hat{\lambda} : G \to^* R^\times$. -/
noncomputable def lift (φ : LinearBrauerChar p K G hπ_surj hπ_ker) : G →* Rˣ :=
  henselianCharLift (p := p) hπ_surj hπ_ker (linearBrauerCharEquiv hπ_surj hπ_ker φ)

theorem lift_def (φ : LinearBrauerChar p K G hπ_surj hπ_ker) : φ.lift =
    henselianCharLift (p := p) hπ_surj hπ_ker (linearBrauerCharEquiv hπ_surj hπ_ker φ) := (rfl)

@[simp, grind =] theorem algebraMap_lift_pRegular (φ : LinearBrauerChar p K G hπ_surj hπ_ker)
    (g : pRegularSet p G) : algebraMap R K ((φ.lift g.1 : Rˣ) : R) = φ g := by
  conv_rhs => rw [← ofLinearCharacter_linearBrauerCharEquiv (φ := φ)]
  rw [ofLinearCharacter_apply, lift_def]

@[simp, grind =] theorem lift_ofLinearCharacter (χ : G →* Fˣ) :
    (ofLinearCharacter (p := p) (K := K) (G := G) hπ_surj hπ_ker χ).lift =
      henselianCharLift (p := p) hπ_surj hπ_ker χ := by simp [lift_def]

/-- **Kernel of a linear Brauer character** $\ker(\lambda) \trianglelefteq G$. -/
noncomputable def ker (φ : LinearBrauerChar p K G hπ_surj hπ_ker) : Subgroup G :=
  (linearBrauerCharEquiv hπ_surj hπ_ker φ).ker

theorem ker_def (φ : LinearBrauerChar p K G hπ_surj hπ_ker) :
    φ.ker = (linearBrauerCharEquiv hπ_surj hπ_ker φ).ker := (rfl)

/-- Normality of $\ker(\lambda)$ in $G$. -/
instance instNormalKer (φ : LinearBrauerChar p K G hπ_surj hπ_ker) : φ.ker.Normal :=
  MonoidHom.normal_ker _

@[simp, grind =] theorem ker_ofLinearCharacter (χ : G →* Fˣ) :
    (ofLinearCharacter (p := p) (K := K) (G := G) hπ_surj hπ_ker χ).ker = χ.ker := by simp [ker_def]

/-- $\ker(\lambda)$ equals the representation kernel $\ker(V_\lambda)$. -/
theorem ker_eq_ker_representation (φ : LinearBrauerChar p K G hπ_surj hπ_ker) : φ.ker =
    (_root_.Representation.ofLinearCharacter (linearBrauerCharEquiv hπ_surj hπ_ker φ)).ker := by
  ext g; simp only [ker_def, MonoidHom.mem_ker, LinearMap.ext_iff,
    _root_.Representation.ofLinearCharacter_apply, one_apply_eq_self]
  exact ⟨fun h x ↦ by rw [h, Units.val_one, one_mul], fun h ↦ Units.ext (by simpa using h 1)⟩

@[simp, grind =] theorem ker_lift (φ : LinearBrauerChar p K G hπ_surj hπ_ker) :
    φ.lift.ker = φ.ker := by rw [lift_def, ker_henselianCharLift, ker_def]

theorem commutator_sup_piResidual_le_ker (φ : LinearBrauerChar p K G hπ_surj hπ_ker) :
    commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G ≤ φ.ker :=
  MonoidHom.commutator_sup_piResidual_le_ker (linearBrauerCharEquiv hπ_surj hπ_ker φ)

@[simp, grind =] theorem mem_ker_iff_apply_eq_one (φ : LinearBrauerChar p K G hπ_surj hπ_ker)
    (g : pRegularSet p G) : g.1 ∈ φ.ker ↔ φ g = 1 := by
  rw [← ker_lift, MonoidHom.mem_ker, ← algebraMap_lift_pRegular]
  exact ⟨fun h ↦ by rw [h, Units.val_one, map_one],
    fun h ↦ Units.ext (IsFractionRing.injective R K (h.trans (map_one (algebraMap R K)).symm))⟩

variable (hπ_surj hπ_ker) in
/-- **Common kernel identity for $\mathrm{LBr}(G)$**: when $F[G]$ is Schur-split over $F$,
$\bigcap_{\lambda \in \mathrm{LBr}(G)} \ker(\lambda) = [G, G] \sqcup O^{p'}(G)$. -/
theorem iInf_ker_eq_commutator_sup_piResidual [Algebra.IsSchurSplit F F[G]] :
    (⨅ lam : LinearBrauerChar p K G hπ_surj hπ_ker, lam.ker) =
      commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G := by
  rw [← MonoidAlgebra.iInf_ker_monoidHom_units_eq_commutator_sup_piResidual (p := p) (F := F)]
  exact Equiv.iInf_congr (linearBrauerCharEquiv hπ_surj hπ_ker).toEquiv fun _ ↦ rfl
end LinearBrauerChar
end PModularLinear
end TauCeti
/-! ### 3. Module and Projective Cover Twisting and Pairing Invariance -/

namespace MonoidAlgebra
/-- `MonoidAlgebra.charTwist χ` and its inverse form a `RingHomInvPair`. -/
instance instRingHomInvPairCharTwist {k : Type u} {G : Type v} [CommSemiring k] [Group G]
    (χ : G →* kˣ) : RingHomInvPair ((MonoidAlgebra.charTwist χ).toRingEquiv : k[G] →+* k[G])
      ((MonoidAlgebra.charTwist χ).toRingEquiv.symm : k[G] →+* k[G]) :=
  RingHomInvPair.of_ringEquiv (MonoidAlgebra.charTwist χ).toRingEquiv

/-- Inverse `RingHomInvPair` for `MonoidAlgebra.charTwist χ`. -/
instance instRingHomInvPairCharTwistSymm {k : Type u} {G : Type v} [CommSemiring k] [Group G]
    (χ : G →* kˣ) : RingHomInvPair ((MonoidAlgebra.charTwist χ).toRingEquiv.symm : k[G] →+* k[G])
      ((MonoidAlgebra.charTwist χ).toRingEquiv : k[G] →+* k[G]) :=
  RingHomInvPair.of_ringEquiv_symm (MonoidAlgebra.charTwist χ).toRingEquiv
end MonoidAlgebra

namespace Representation
private noncomputable def balancedExtensionEquivOfSemilinear {A B : Type*} [Ring A] [Ring B]
    {σ : A →+* B} {τ : B →+* A} [RingHomInvPair σ τ] [RingHomInvPair τ σ] {M N : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] (e : M ≃ₛₗ[σ] N) :
    TauCeti.BalancedExtension σ M ≃ₗ[B] N :=
  LinearEquiv.ofLinearMap (TauCeti.BalancedExtension.lift e.toLinearMap)
    { toFun := fun n ↦ TauCeti.BalancedExtension.tmul σ 1 (e.symm n)
      map_add' := fun _ _ ↦ by rw [map_add, TauCeti.BalancedExtension.tmul_add]
      map_smul' := fun _ _ ↦ by simp [map_smulₛₗ e.symm, TauCeti.BalancedExtension.tmul_smul,
        TauCeti.BalancedExtension.smul_tmul] }
    (LinearMap.ext fun n ↦ by
      change TauCeti.BalancedExtension.lift e.toLinearMap (.tmul σ 1 (e.symm n)) = n; simp)
    (TauCeti.BalancedExtension.hom_ext fun m ↦ by
      change TauCeti.BalancedExtension.tmul σ 1
        (e.symm (TauCeti.BalancedExtension.lift e.toLinearMap (.tmul σ 1 m))) = _; simp)
section SingleModuleTwist
variable {k : Type u} {G : Type v} [CommRing k] [Group G] (χ : G →* kˣ) (M : Type w)
  [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
/-- **Semilinear carrier identification** between `(charTwist χ (ofModule' M)).asModule` and `M`. -/
noncomputable def charTwistOfModule'SemilinearEquiv :
    (charTwist χ (ofModule' (k := k) (G := G) M)).asModule
      ≃ₛₗ[((MonoidAlgebra.charTwist χ).toRingEquiv : k[G] →+* k[G])] M where
  toFun := (charTwist χ (ofModule' (k := k) (G := G) M)).asModuleEquiv
  invFun := (charTwist χ (ofModule' (k := k) (G := G) M)).asModuleEquiv.symm
  left_inv := (charTwist χ (ofModule' (k := k) (G := G) M)).asModuleEquiv.left_inv
  right_inv := (charTwist χ (ofModule' (k := k) (G := G) M)).asModuleEquiv.right_inv
  map_add' := (charTwist χ (ofModule' (k := k) (G := G) M)).asModuleEquiv.map_add
  map_smul' r x := by
    rw [asModuleEquiv_map_smul, asAlgebraHom_charTwist, AlgHom.comp_apply,
      TauCeti.Representation.asAlgebraHom_ofModule'_apply]; rfl

/-- Canonical $k[G]$-linear equivalence with `BalancedExtension` along `(charTwist χ).symm`. -/
noncomputable def balancedExtensionEquivCharTwistOfModule' :
    TauCeti.BalancedExtension ((MonoidAlgebra.charTwist χ).toRingEquiv.symm : k[G] →+* k[G]) M
      ≃ₗ[k[G]] (charTwist χ (ofModule' (k := k) (G := G) M)).asModule :=
  balancedExtensionEquivOfSemilinear (charTwistOfModule'SemilinearEquiv χ M).symm

theorem isSimpleModule_charTwist_ofModule'_iff : IsSimpleModule k[G]
    (charTwist χ (ofModule' (k := k) (G := G) M)).asModule ↔ IsSimpleModule k[G] M := by
  rw [isSimpleModule_iff, isSimpleModule_iff]
  exact (Submodule.orderIsoMapComap (charTwistOfModule'SemilinearEquiv χ M)).isSimpleOrder_iff

theorem finite_charTwist_ofModule'_iff : Module.Finite k[G]
    (charTwist χ (ofModule' (k := k) (G := G) M)).asModule ↔ Module.Finite k[G] M :=
  ⟨fun _ ↦ .equiv (balancedExtensionEquivOfSemilinear (charTwistOfModule'SemilinearEquiv χ M)),
    fun _ ↦ .equiv (balancedExtensionEquivCharTwistOfModule' χ M)⟩

theorem projective_charTwist_ofModule'_iff : Module.Projective k[G]
    (charTwist χ (ofModule' (k := k) (G := G) M)).asModule ↔ Module.Projective k[G] M :=
  ⟨fun _ ↦ .of_equiv (charTwistOfModule'SemilinearEquiv χ M),
    fun _ ↦ .of_equiv (charTwistOfModule'SemilinearEquiv χ M).symm⟩

theorem isIndecomposableModule_charTwist_ofModule'_iff :
    TauCeti.IsIndecomposableModule k[G] (charTwist χ (ofModule' (k := k) (G := G) M)).asModule ↔
      TauCeti.IsIndecomposableModule k[G] M :=
  ⟨fun h ↦ h.of_linearEquiv (charTwistOfModule'SemilinearEquiv χ M),
    fun h ↦ h.of_linearEquiv (charTwistOfModule'SemilinearEquiv χ M).symm⟩

/-- Canonical $k[G]$-linear equivalence $V_\chi \otimes_k M \simeq \mathrm{charTwist}\,\chi\,M$. -/
noncomputable def tprodOfModule'LinearEquivCharTwist :
    ((ofLinearCharacter χ).tprod (ofModule' (k := k) (G := G) M)).asModule ≃ₗ[k[G]]
      (charTwist χ (ofModule' (k := k) (G := G) M)).asModule :=
  TauCeti.Representation.asModuleLinearEquivOfEquiv (tprodEquivCharTwist χ (ofModule' M))
end SingleModuleTwist

section MapTwist
variable {k : Type u} {G : Type v} [CommRing k] [Group G] (χ : G →* kˣ) {M : Type w} {N : Type w'}
  [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
  [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N] (f : M →ₗ[k[G]] N)
/-- Functorial action of `charTwist χ` on a $k[G]$-linear homomorphism $f : M \toₗ[k[G]] N$. -/
noncomputable def charTwistMap : (charTwist χ (ofModule' (k := k) (G := G) M)).asModule →ₗ[k[G]]
    (charTwist χ (ofModule' (k := k) (G := G) N)).asModule :=
  (charTwistOfModule'SemilinearEquiv χ N).symm.toLinearMap.comp
    (f.comp (charTwistOfModule'SemilinearEquiv χ M).toLinearMap)

@[simp, grind =] theorem surjective_charTwistMap_iff :
    Function.Surjective (charTwistMap χ f) ↔ Function.Surjective f := by
  let eM := charTwistOfModule'SemilinearEquiv χ M; let eN := charTwistOfModule'SemilinearEquiv χ N
  refine ⟨fun h n ↦ let ⟨x, hx⟩ := h (eN.symm n); ⟨eM x, eN.symm.injective hx⟩, fun h q ↦ ?_⟩
  obtain ⟨m, hm⟩ := h (eN q); refine ⟨eM.symm m, ?_⟩
  change eN.symm (f (eM (eM.symm m))) = q; rw [eM.apply_symm_apply, hm, eN.symm_apply_apply]

@[simp, grind =] theorem injective_charTwistMap_iff :
    Function.Injective (charTwistMap χ f) ↔ Function.Injective f := by
  let eM := charTwistOfModule'SemilinearEquiv χ M; let eN := charTwistOfModule'SemilinearEquiv χ N
  refine ⟨fun h a b hab ↦ ?_, fun h _ _ hab ↦ eM.injective (h (eN.symm.injective hab))⟩
  have h' : charTwistMap χ f (eM.symm a) = charTwistMap χ f (eM.symm b) := by
    change eN.symm (f (eM (eM.symm a))) = eN.symm (f (eM (eM.symm b)))
    rw [eM.apply_symm_apply, eM.apply_symm_apply, hab]
  have h'' := congrArg eM (h h'); rwa [eM.apply_symm_apply, eM.apply_symm_apply] at h''

/-- Twisting by $\chi : G \to^* k^\times$ preserves and reflects projective covers. -/
@[simp, grind =] theorem isProjectiveCover_charTwistMap_iff {P S : Type w} [AddCommGroup P]
    [Module k P] [Module k[G] P] [IsScalarTower k k[G] P] [AddCommGroup S] [Module k S]
    [Module k[G] S] [IsScalarTower k k[G] S] (g : P →ₗ[k[G]] S) :
    TauCeti.IsProjectiveCover (charTwistMap χ g) ↔ TauCeti.IsProjectiveCover g := by
  let eP := charTwistOfModule'SemilinearEquiv χ P; let oP := Submodule.orderIsoMapComap eP
  have hker : oP (LinearMap.ker (charTwistMap χ g)) = LinearMap.ker g := by
    ext p; rw [Submodule.orderIsoMapComap_apply, Submodule.mem_map_equiv, LinearMap.mem_ker,
      LinearMap.mem_ker]; change (charTwistOfModule'SemilinearEquiv χ S).symm (g (eP (eP.symm p))) =
      0 ↔ _; rw [eP.apply_symm_apply, LinearEquiv.map_eq_zero_iff]
  have hsup : TauCeti.IsSuperfluous (LinearMap.ker (charTwistMap χ g)) ↔
      TauCeti.IsSuperfluous (LinearMap.ker g) := by
    rw [TauCeti.isSuperfluous_iff, TauCeti.isSuperfluous_iff, ← hker]
    refine ⟨fun h U hU ↦ by simpa using congrArg oP (h (oP.symm U) (oP.injective (by
        rw [map_sup, oP.apply_symm_apply, hU, map_top]))),
      fun h V hV ↦ oP.injective <| by rw [map_top]; exact h (oP V) (by rw [← map_sup, hV, map_top])⟩
  exact ⟨fun h ↦ ⟨(projective_charTwist_ofModule'_iff χ P).mp h.projective,
      (surjective_charTwistMap_iff χ g).mp h.surjective, hsup.mp h.isSuperfluous_ker⟩,
    fun h ↦ ⟨(projective_charTwist_ofModule'_iff χ P).mpr h.projective,
      (surjective_charTwistMap_iff χ g).mpr h.surjective, hsup.mpr h.isSuperfluous_ker⟩⟩
end MapTwist
end Representation

namespace TauCeti
section ModularTwisting
variable {k G : Type u} [CommRing k] [Group G] (χ : G →* kˣ)
/-- Twist of $M \in \mathrm{FGModuleCat}\,k[G]$ by $\chi : G \to^* k^\times$. -/
noncomputable def charTwistFG (M : FGModuleCat.{u} k[G]) : FGModuleCat.{u} k[G] :=
  let _ : Module k M.obj := Module.restrictScalars k k[G] M.obj
  have : IsScalarTower k k[G] M.obj := IsScalarTower.restrictScalars k k[G] M.obj
  let _ := (_root_.Representation.finite_charTwist_ofModule'_iff χ M.obj).mpr
    ((ModuleCat.isFG_iff M.obj).mp M.property)
  FGModuleCat.of k[G]
    (_root_.Representation.charTwist χ (_root_.Representation.ofModule' M.obj)).asModule

/-- Twist of $P \in (\mathrm{finiteProjectiveModules}\,k[G]).\mathrm{FullSubcategory}$ by $\chi$. -/
noncomputable def charTwistProj (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    (finiteProjectiveModules k[G]).FullSubcategory :=
  let _ : Module k P.obj := Module.restrictScalars k k[G] P.obj
  have : IsScalarTower k k[G] P.obj := IsScalarTower.restrictScalars k k[G] P.obj
  have hP := finiteProjectiveModules_iff.mp P.property
  ⟨ModuleCat.of k[G] (_root_.Representation.charTwist χ
    (_root_.Representation.ofModule' P.obj)).asModule, finiteProjectiveModules_iff.mpr
      ⟨(_root_.Representation.finite_charTwist_ofModule'_iff χ P.obj).mpr hP.1,
        (_root_.Representation.projective_charTwist_ofModule'_iff χ P.obj).mpr hP.2⟩⟩

@[simp] theorem fgModuleCat_of_charTwistProj (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    FGModuleCat.of k[G] (charTwistProj χ P).obj = charTwistFG χ (FGModuleCat.of k[G] P.obj) := by
  unfold charTwistProj charTwistFG; rfl

theorem isSimpleModule_charTwistFG_iff (M : FGModuleCat.{u} k[G]) :
    IsSimpleModule k[G] (charTwistFG χ M) ↔ IsSimpleModule k[G] M := by
  unfold charTwistFG; let _ : Module k M.obj := Module.restrictScalars k k[G] M.obj
  have : IsScalarTower k k[G] M.obj := IsScalarTower.restrictScalars k k[G] M.obj
  exact _root_.Representation.isSimpleModule_charTwist_ofModule'_iff χ M.obj

/-- `IsSimpleModule` instance on `charTwistFG χ M` for simple $M$. -/
instance instIsSimpleModuleCharTwistFG (M : FGModuleCat.{u} k[G]) [IsSimpleModule k[G] M] :
    IsSimpleModule k[G] (charTwistFG χ M) := (isSimpleModule_charTwistFG_iff χ M).mpr inferInstance

theorem isIndecomposableModule_charTwistProj_iff
    (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    IsIndecomposableModule k[G] (charTwistProj χ P).obj ↔ IsIndecomposableModule k[G] P.obj := by
  unfold charTwistProj; let _ : Module k P.obj := Module.restrictScalars k k[G] P.obj
  have : IsScalarTower k k[G] P.obj := IsScalarTower.restrictScalars k k[G] P.obj
  exact _root_.Representation.isIndecomposableModule_charTwist_ofModule'_iff χ P.obj

/-- Canonical $k[G]$-linear isomorphism between $V_\chi \otimes_k M$ and `charTwistFG χ M`. -/
noncomputable def tprodLinearEquivCharTwistFG (M : FGModuleCat.{u} k[G]) :
    (let _ : Module k M.obj := Module.restrictScalars k k[G] M.obj
     have : IsScalarTower k k[G] M.obj := IsScalarTower.restrictScalars k k[G] M.obj
     ((_root_.Representation.ofLinearCharacter χ).tprod
       (_root_.Representation.ofModule' (k := k) (G := G) M.obj)).asModule ≃ₗ[k[G]]
       (charTwistFG χ M : Type u)) := by
  unfold charTwistFG; let _ : Module k M.obj := Module.restrictScalars k k[G] M.obj
  have : IsScalarTower k k[G] M.obj := IsScalarTower.restrictScalars k k[G] M.obj
  exact _root_.Representation.tprodOfModule'LinearEquivCharTwist χ M.obj
end ModularTwisting

section ModularTwistingField
variable {F G : Type u} [Field F] [Group G] [Finite G]
/-- For finite $G$ over a field $F$, `[charTwistFG χ M] = [F_\chi] * [M]` in $G_0(F[G])$. -/
theorem exactK0_of_charTwistFG (χ : G →* Fˣ) (M : FGModuleCat.{u} F[G]) :
    (ExactK0.of (charTwistFG χ M) : ExactK0 (finiteModulesExactStructure F[G])) =
      ExactK0.of (asModuleFG (_root_.Representation.ofLinearCharacter χ)) * ExactK0.of M := by
  let _ := Fintype.ofFinite G; let _ : Module.Finite F F[G] := .of_basis (MonoidAlgebra.basis G F)
  let _ : Module F M.obj := Module.restrictScalars F F[G] M.obj
  have : IsScalarTower F F[G] M.obj := IsScalarTower.restrictScalars F F[G] M.obj
  have : Module.Finite F[G] M.obj := (ModuleCat.isFG_iff M.obj).mp M.property
  have : Module.Finite F M.obj := .trans F[G] M.obj
  let V : FDRep F G := FDRep.of (_root_.Representation.ofLinearCharacter χ)
  let W : FDRep F G := FDRep.of (_root_.Representation.ofModule' (k := F) (G := G) M.obj)
  have fin {U : Type u} [AddCommGroup U] [Module F U] [Module F[G] U] [IsScalarTower F F[G] U]
      [Module.Finite F U] : Module.Finite F[G] U := .of_restrictScalars_finite F F[G] U
  let _ := fin (U := _root_.Representation.asModule V.ρ)
  let _ := fin (U := _root_.Representation.asModule W.ρ)
  let _ := fin (U := _root_.Representation.asModule (V ⊗ W : FDRep F G).ρ)
  let _ := fin (U := ((_root_.Representation.ofLinearCharacter χ).tprod
    (_root_.Representation.ofModule' (k := F) (G := G) M.obj)).asModule)
  have hW : (ExactK0.of (FGModuleCat.of F[G] (_root_.Representation.asModule W.ρ)) :
      ExactK0 (finiteModulesExactStructure F[G])) = ExactK0.of M :=
    ExactK0.of_congr (Representation.ofModule'AsModuleEquiv (k := F) M.obj).toFGModuleCatIso
  exact (ExactK0.of_congr (tprodLinearEquivCharTwistFG χ M).symm.toFGModuleCatIso).trans
    ((of_asModule_mul_of_asModule V W).symm.trans (by rw [hW]; rfl))
end ModularTwistingField

private lemma sum_units_mul_inv {k G : Type*} [CommSemiring k] [Group G] [Fintype G] (ψ : G →* kˣ)
    (f₁ f₂ : G → k) : ∑ g : G, ((ψ g : k) * f₁ g) * ((ψ g⁻¹ : k) * f₂ g⁻¹) = ∑ g, f₁ g * f₂ g⁻¹ :=
  Finset.sum_congr rfl fun g _ ↦ by
    rw [show ((ψ g : k) * f₁ g) * ((ψ g⁻¹ : k) * f₂ g⁻¹) = ((ψ g * ψ g⁻¹ : kˣ) : k) *
      (f₁ g * f₂ g⁻¹) by rw [Units.val_mul]; ac_rfl, ← map_mul, mul_inv_cancel, map_one,
      Units.val_one, one_mul]
section ModularTwistCharacters
variable {p : ℕ} {R K F G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K] [Algebra R K]
  [Field F] [Algebra R F] [Fact p.Prime] [CharP F p] [Group G]
  (hπ_surj : Function.Surjective (algebraMap R F))
  (hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R)
/-- **Brauer character of twisted $M$**: $\varphi_{F_\chi \otimes M} = \hat{\chi}\,\varphi_M$. -/
@[simp, grind =] theorem brauerCharacter_charTwistFG [Finite G] [IsFractionRing R K] (χ : G →* Fˣ)
    (M : FGModuleCat.{u} F[G]) (g : pRegularSet p G) :
    brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (charTwistFG χ M) g =
      algebraMap R K ((henselianCharLift (p := p) hπ_surj hπ_ker χ g.1 : Rˣ) : R) *
        brauerCharacter (p := p) (K := K) hπ_surj hπ_ker M g := by
  rw [brauerCharacter_def, exactK0_of_charTwistFG χ M, map_mul, Pi.mul_apply,
    ← brauerCharacter_def, brauerCharacter_ofLinearCharacter, ← brauerCharacter_def]

/-- **Brauer lift of twisted $P$**: $e_G([F_\chi \otimes P]) = [K_{\hat{\chi}}] \cdot e_G([P])$. -/
theorem brauerLiftK0_charTwistProj [Finite G] (χ : G →* Fˣ)
    (P : (finiteProjectiveModules F[G]).FullSubcategory) :
    brauerLiftK0 (K := K) hπ_surj hπ_ker (ExactK0.of.{u} (charTwistProj χ P)) =
      ExactK0.of (asModuleFG (_root_.Representation.ofLinearCharacter
        ((Units.map (algebraMap R K : R →* K)).comp
          (henselianCharLift (p := p) hπ_surj hπ_ker χ)))) *
        brauerLiftK0 (K := K) hπ_surj hπ_ker (ExactK0.of.{u} P) := by
  let ψ := henselianCharLift (p := p) hπ_surj hπ_ker χ
  let χK : G →* Kˣ := (Units.map (algebraMap R K : R →* K)).comp ψ
  let τF : F[G] →+* F[G] := (MonoidAlgebra.charTwist χ).toRingEquiv.symm
  let τR : R[G] →+* R[G] := (MonoidAlgebra.charTwist ψ).toRingEquiv.symm
  have htw {A : Type u} [CommRing A] (θ : G →* Aˣ)
      (Q : (finiteProjectiveModules A[G]).FullSubcategory) :
      ((MonoidAlgebra.charTwist θ).toRingEquiv.symm : A[G] →+* A[G]).finiteProjectiveModulesK0Extend
        (ExactK0.of.{u} Q) = ExactK0.of.{u} (charTwistProj θ Q) := by
    let _ : Module A Q.obj := Module.restrictScalars A A[G] Q.obj
    have : IsScalarTower A A[G] Q.obj := IsScalarTower.restrictScalars A A[G] Q.obj
    refine RingHom.finiteProjectiveModulesK0Extend_of_linearEquiv _ Q (charTwistProj θ Q) ?_
    unfold charTwistProj; exact _root_.Representation.balancedExtensionEquivCharTwistOfModule' θ _
  have hcomm {A : Type u} [CommRing A] (ρ : R →+* A) (θ : G →* Aˣ)
      (hρθ : ∀ g, (θ g : A) = ρ ((ψ g : Rˣ) : R))
      (Q : (finiteProjectiveModules R[G]).FullSubcategory) :
      (mapRingHom G ρ).finiteProjectiveModulesK0Extend (ExactK0.of.{u} (charTwistProj ψ Q)) =
        ((MonoidAlgebra.charTwist θ).toRingEquiv.symm :
          A[G] →+* A[G]).finiteProjectiveModulesK0Extend
            ((mapRingHom G ρ).finiteProjectiveModulesK0Extend (ExactK0.of.{u} Q)) := by
    have hρθ_inv (g : G) : ρ (((ψ g)⁻¹ : Rˣ) : R) = (((θ g)⁻¹ : Aˣ) : A) := by
      rw [← map_inv ψ, ← hρθ g⁻¹, map_inv θ]
    have hsq : (mapRingHom G ρ).comp τR =
        ((MonoidAlgebra.charTwist θ).toRingEquiv.symm : A[G] →+* A[G]).comp (mapRingHom G ρ) := by
      ext g r <;> simp [τR, hρθ_inv]
    rw [← htw ψ Q, ← AddMonoidHom.comp_apply, ← RingHom.finiteProjectiveModulesK0Extend_comp, hsq,
      RingHom.finiteProjectiveModulesK0Extend_comp, AddMonoidHom.comp_apply]
  obtain ⟨w, hw⟩ := (projReductionK0Equiv hπ_surj hπ_ker).surjective (ExactK0.of.{u} P)
  rw [← htw χ P, ← hw]
  refine DFunLike.congr_fun (ExactK0.hom_ext
    (f := ((brauerLiftK0 (K := K) hπ_surj hπ_ker).comp τF.finiteProjectiveModulesK0Extend).comp
      (projReductionK0Equiv hπ_surj hπ_ker).toAddMonoidHom)
    (g := ((AddMonoidHom.mulLeft (ExactK0.of (asModuleFG
      (_root_.Representation.ofLinearCharacter χK)))).comp
        (brauerLiftK0 (K := K) hπ_surj hπ_ker)).comp
          (projReductionK0Equiv hπ_surj hπ_ker).toAddMonoidHom) fun Q ↦ ?_) w
  let QK := (mapRingHom G (algebraMap R K)).finiteProjectiveModulesExtendScalars.obj Q
  let QKFG : FGModuleCat.{u} K[G] :=
    ⟨QK.obj, (ModuleCat.isFG_iff _).mpr (finiteProjectiveModules_iff.mp QK.property).1⟩
  have hredQ : τF.finiteProjectiveModulesK0Extend
      (projReductionK0Equiv hπ_surj hπ_ker (ExactK0.of.{u} Q)) =
      projReductionK0Equiv hπ_surj hπ_ker (ExactK0.of.{u} (charTwistProj ψ Q)) := by
    rw [projReductionK0Equiv_apply, projReductionK0Equiv_apply,
      hcomm (algebraMap R F) χ fun g ↦ (algebraMap_henselianCharLift hπ_surj hπ_ker χ g).symm]
  have hmapK := (hcomm (algebraMap R K) χK (fun _ ↦ rfl) Q).trans
    (by rw [RingHom.finiteProjectiveModulesK0Extend_of, htw χK QK])
  have htwQK : cartanMap K[G] (ExactK0.of.{u} (charTwistProj χK QK)) =
      ExactK0.of (charTwistFG χK QKFG) := by rw [cartanMap_of]; congr 1
  dsimp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddMonoidHom.mulLeft]
  rw [hredQ, brauerLiftK0_projReductionK0Equiv_of, brauerLiftK0_projReductionK0Equiv_of,
    ← RingHom.finiteProjectiveModulesK0Extend_of, hmapK, htwQK, exactK0_of_charTwistFG,
    cartanMap_of]; rfl

/-- **Projective character of twisted $P$**: $\Phi_{F_\chi \otimes P} = \hat{\chi}\,\Phi_P$. -/
theorem projectiveModuleCharacter_charTwistProj [Finite G] (χ : G →* Fˣ)
    (P : (finiteProjectiveModules F[G]).FullSubcategory) (g : G) :
    projectiveModuleCharacter (K := K) hπ_surj hπ_ker (charTwistProj χ P) g =
      algebraMap R K ((henselianCharLift (p := p) hπ_surj hπ_ker χ g : Rˣ) : R) *
        projectiveModuleCharacter (K := K) hπ_surj hπ_ker P g := by
  let χK : G →* Kˣ := (Units.map (algebraMap R K : R →* K)).comp
    (henselianCharLift (p := p) hπ_surj hπ_ker χ)
  have hK : fdRepK0RingEquiv K G (ExactK0.of (FDRep.ofLinearCharacter χK)) =
      ExactK0.of (asModuleFG (_root_.Representation.ofLinearCharacter χK)) := by
    rw [FDRep.ofLinearCharacter_def, fdRepK0RingEquiv_of]; rfl
  rw [projectiveModuleCharacter_def, projectiveModuleCharacterK0_apply, brauerLiftK0_charTwistProj,
    map_mul,
    Pi.mul_apply, ← hK, groupAlgebraCharacterK0_fdRepK0RingEquiv_of, FDRep.char_ofLinearCharacter,
    ← projectiveModuleCharacterK0_apply, ← projectiveModuleCharacter_def]; rfl

/-- **Full projective-cover twisting theorem**: for $\lambda \in \mathrm{LBr}(G)$, simple
$F[G]$-modules $S, S'$ with $\varphi_{S'} = \lambda \cdot \varphi_S$, and projective covers
$P \twoheadrightarrow S$, $P' \twoheadrightarrow S'$, we have $V_\lambda \otimes_F S \simeq S'$,
$V_\lambda \otimes_F P \simeq P'$, and $\Phi_{P'} = \hat{\lambda} \cdot \Phi_P$ on $G$. -/
theorem exists_linearEquiv_and_projectiveModuleCharacter_of_brauerCharacter_eq_mul [Finite G]
    [IsFractionRing R K] [CharZero K] (lam : LinearBrauerChar p K G hπ_surj hπ_ker)
    {S S' : FGModuleCat.{u} F[G]} [IsSimpleModule F[G] S] [IsSimpleModule F[G] S']
    {P P' : (finiteProjectiveModules F[G]).FullSubcategory}
    {f : P.obj →ₗ[F[G]] S} {f' : P'.obj →ₗ[F[G]] S'} (hf : IsProjectiveCover f)
    (hf' : IsProjectiveCover f') (hφ : brauerCharacter (p := p) (K := K) hπ_surj hπ_ker S' =
      ⇑lam * brauerCharacter (p := p) (K := K) hπ_surj hπ_ker S) :
    let χ := linearBrauerCharEquiv hπ_surj hπ_ker lam
    Nonempty ((charTwistFG χ S : Type u) ≃ₗ[F[G]] S') ∧
      Nonempty (((charTwistProj χ P).obj : Type u) ≃ₗ[F[G]] P'.obj) ∧
      ∀ g : G, projectiveModuleCharacter (K := K) hπ_surj hπ_ker P' g =
        algebraMap R K ((lam.lift g : Rˣ) : R) *
          projectiveModuleCharacter (K := K) hπ_surj hπ_ker P g :=
  by
  intro χ; let _ : Module F S.obj := Module.restrictScalars F F[G] S.obj
  have : IsScalarTower F F[G] S.obj := IsScalarTower.restrictScalars F F[G] S.obj
  let _ : Module F P.obj := Module.restrictScalars F F[G] P.obj
  have : IsScalarTower F F[G] P.obj := IsScalarTower.restrictScalars F F[G] P.obj
  obtain ⟨eS⟩ := (nonempty_linearEquiv_iff_brauerCharacter_eq (p := p) (K := K) hπ_surj hπ_ker
    (charTwistFG χ S) S').mpr <| funext fun g ↦ by
      rw [brauerCharacter_charTwistFG, hφ, Pi.mul_apply, ← lam.lift_def,
        lam.algebraMap_lift_pRegular]
  let eS' : (_root_.Representation.charTwist χ (_root_.Representation.ofModule' S.obj)).asModule
      ≃ₗ[F[G]] S' := eS
  have heS_ker : IsSuperfluous (LinearMap.ker eS'.toLinearMap) := by
    rw [LinearEquiv.ker]; exact isSuperfluous_bot
  obtain ⟨eP, -⟩ := (((_root_.Representation.isProjectiveCover_charTwistMap_iff χ f).mpr hf).comp
    eS'.surjective heS_ker).exists_linearEquiv hf'
  have eP' : ((charTwistProj χ P).obj : Type u) ≃ₗ[F[G]] P'.obj := eP
  refine ⟨⟨eS⟩, ⟨eP'⟩, fun g ↦ ?_⟩
  rw [projectiveModuleCharacter_def, ← ExactK0.of_congr.{u}
    (E := finiteProjectiveModulesExactStructure F[G]) (ObjectProperty.isoMk _ eP'.toModuleIso),
    ← projectiveModuleCharacter_def,
    projectiveModuleCharacter_charTwistProj (p := p) hπ_surj hπ_ker χ P g, lam.lift_def]

/-- Twisting by $\hat{\chi}$ preserves $(\hat{\chi} f_1, \hat{\chi} f_2)_G = (f_1, f_2)_G$. -/
theorem sum_henselianCharLift_mul_inv [Fintype G] (χ : G →* Fˣ) (f₁ f₂ : G → K) :
    (Nat.card G : K)⁻¹ * ∑ g : G,
        (algebraMap R K ((henselianCharLift (p := p) hπ_surj hπ_ker χ g : Rˣ) : R) * f₁ g) *
          (algebraMap R K ((henselianCharLift (p := p) hπ_surj hπ_ker χ g⁻¹ : Rˣ) : R) * f₂ g⁻¹) =
      (Nat.card G : K)⁻¹ * ∑ g : G, f₁ g * f₂ g⁻¹ :=
  congrArg (_ * ·) (sum_units_mul_inv ((Units.map (algebraMap R K : R →* K)).comp
    (henselianCharLift (p := p) hπ_surj hπ_ker χ)) f₁ f₂)

/-- **$p$-regular pairing invariance**: $(\lambda h_1, \lambda h_2)_{G^0} = (h_1, h_2)_{G^0}$. -/
@[simp, grind =] theorem pRegularPairing_linearBrauerChar_mul [Fintype G] [IsFractionRing R K]
    (lam : LinearBrauerChar p K G hπ_surj hπ_ker) (h₁ h₂ : pRegularSet p G → K) :
    pRegularPairing p K G (⇑lam * h₁) (⇑lam * h₂) = pRegularPairing p K G h₁ h₂ :=
  pRegularPairing_mul_of_mul_inv_eq_one lam.apply_mul_apply_inv h₁ h₂
end ModularTwistCharacters

namespace ClassFunction
/-- Pointwise twist of $f \in \mathrm{ClassFunction}\,k\,G$ by $\psi : G \to^* k^\times$. -/
def charTwist {k G : Type*} [CommSemiring k] [Group G] (ψ : G →* kˣ) (f : ClassFunction k G) :
    ClassFunction k G := ⟨fun g ↦ (ψ g : k) * f.1 g, mem_iff.mpr fun g h ↦ by
  rw [show ψ (h * g * h⁻¹) = ψ g by
    rw [map_mul, map_mul, map_inv, mul_comm (ψ h), mul_assoc, mul_inv_cancel, mul_one],
    mem_iff.mp f.2 g h]⟩

@[simp, grind =] theorem charTwist_apply {k G : Type*} [CommSemiring k] [Group G] (ψ : G →* kˣ)
    (f : ClassFunction k G) (g : G) : (charTwist ψ f).1 g = (ψ g : k) * f.1 g := (rfl)

/-- **Ordinary character-pairing invariance**: $(\psi f_1, \psi f_2)_G = (f_1, f_2)_G$. -/
@[simp, grind =] theorem characterPairing_charTwist {k G : Type*} [Semifield k] [Group G]
    [Fintype G] (ψ : G →* kˣ) (f₁ f₂ : ClassFunction k G) :
    characterPairing (charTwist ψ f₁) (charTwist ψ f₂) = characterPairing f₁ f₂ := by
  rw [characterPairing_apply, characterPairing_apply]
  exact congrArg (_ * ·) (sum_units_mul_inv ψ f₁.1 f₂.1)
end ClassFunction
/-! ### 4. Concrete `[Nontrivial]` Characteristic-$2$ vs. Characteristic-$3$ Separation Witness -/

section CyclicTwoTwistWitness
/-- Canonical `ℤ_[2]`-algebra structure on `ZMod 2` via `PadicInt.toZMod`. -/
noncomputable local instance instAlgebraPadicIntTwoZModTwoTwist : Algebra ℤ_[2] (ZMod 2) :=
  (PadicInt.toZMod (p := 2)).toAlgebra

/-- Canonical `ℤ_[3]`-algebra structure on `ZMod 3` via `PadicInt.toZMod`. -/
noncomputable local instance instAlgebraPadicIntThreeZModThreeTwist : Algebra ℤ_[3] (ZMod 3) :=
  (PadicInt.toZMod (p := 3)).toAlgebra

/-- Sign character $C_2 \to^* \mathbb{F}_3^\times$ sending the generator to $-1$. -/
def cyclicTwoSignZModThree : Multiplicative (ZMod 2) →* (ZMod 3)ˣ where
  toFun g := if g = 1 then 1 else -1
  map_one' := rfl
  map_mul' x y := by revert x y; decide

private lemma isSchurSplit_cyclicTwo_zmodThree :
    Algebra.IsSchurSplit (ZMod 3) ((ZMod 3)[Multiplicative (ZMod 2)]) where
  isSchurSplit_quotient 𝔪 h𝔪 := by
    let G := Multiplicative (ZMod 2); let A := (ZMod 3)[G]; have : IsSimpleModule A (A ⧸ 𝔪) := h𝔪
    let q₁ : A ⧸ 𝔪 := Submodule.Quotient.mk 1
    have hmk (a : A) : (Submodule.Quotient.mk a : A ⧸ 𝔪) = a • q₁ := by
      change Submodule.Quotient.mk a = Submodule.Quotient.mk (a * 1); rw [mul_one]
    let g1 : G := Multiplicative.ofAdd (1 : ZMod 2); let s : A := single g1 1
    have hg_cases : ∀ g : G, g = 1 ∨ g = g1 := by decide
    have hsq : (s - 1) * (s + 1) = 0 := (by ring : (s - 1) * (s + 1) = s * s - 1).trans <| by
      rw [single_mul_single, show g1 * g1 = 1 by decide, mul_one, one_def, sub_self]
    let mulSub : A ⧸ 𝔪 →ₗ[A] A ⧸ 𝔪 :=
      { toFun x := (s - 1) • x
        map_add' := smul_add (s - 1)
        map_smul' r x := by rw [RingHom.id_apply, smul_smul, mul_comm, ← smul_smul] }
    have ⟨ε, hε⟩ : ∃ ε : ZMod 3, s • q₁ = ε • q₁ := by
      rcases eq_bot_or_eq_top (LinearMap.ker mulSub) with hbot | htop
      · have h0 : mulSub ((s + 1) • q₁) = 0 := by
          change (s - 1) • ((s + 1) • q₁) = 0; rw [← mul_smul, hsq, zero_smul]
        have hker : (s + 1) • q₁ = 0 := (Submodule.mem_bot A).mp (hbot ▸ LinearMap.mem_ker.mpr h0)
        rw [add_smul, one_smul, add_eq_zero_iff_eq_neg] at hker; exact ⟨-1, by simpa using hker⟩
      · have h0 : (s - 1) • q₁ = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
        rw [sub_smul, one_smul, sub_eq_zero] at h0; exact ⟨1, by simpa using h0⟩
    have hspan (x : A ⧸ 𝔪) : ∃ c : ZMod 3, x = c • q₁ := by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective 𝔪 x; rw [hmk a]
      induction a using MonoidAlgebra.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add _ _ hu hv =>
        rcases hu, hv with ⟨⟨cu, hcu⟩, ⟨cv, hcv⟩⟩
        exact ⟨cu + cv, by rw [add_smul, hcu, hcv, ← add_smul]⟩
      | single g d =>
        rcases hg_cases g with rfl | rfl
        · exact ⟨d, by rw [show single (1 : G) d = d • (1 : A) by
            rw [one_def, smul_single, smul_eq_mul, mul_one], smul_assoc, one_smul]⟩
        · exact ⟨d * ε, by change single g1 d • q₁ = _; rw [show single g1 d = d • s by
            rw [smul_single, smul_eq_mul, mul_one], smul_assoc, hε, smul_smul]⟩
    refine Module.isSchurSplit_iff_forall_exists_smul.mpr ⟨h𝔪, fun φ ↦ ?_⟩
    obtain ⟨c, hc⟩ := hspan (φ q₁); refine ⟨c, fun x ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective 𝔪 x
    rw [hmk a, φ.map_smul, hc, ← algebraMap_smul A c q₁, ← algebraMap_smul A c (a • q₁),
      smul_smul, ← Algebra.commutes, ← smul_smul]

/-- **Dyadic vs. triadic $C_2$ separation witness**: $\mathrm{LBr}_{\mathbb{F}_2}(C_2)$ has kernel
$\top$, while $\mathrm{LBr}_{\mathbb{F}_3}(C_2)$ is `[Nontrivial]` with lift $-1$, kernel $\bot$. -/
theorem dyadic_vs_triadic_cyclicTwo_linearBrauerChar_witness :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      IsLinearBrauerChar 2 ℚ_[2] (ZMod.ringHom_surjective (PadicInt.toZMod (p := 2)))
        PadicInt.ker_toZMod (1 : pRegularSet 2 (Multiplicative (ZMod 2)) → ℚ_[2]) ∧
      ¬ IsLinearBrauerChar 2 ℚ_[2] (ZMod.ringHom_surjective (PadicInt.toZMod (p := 2)))
        PadicInt.ker_toZMod (fun _ : pRegularSet 2 (Multiplicative (ZMod 2)) ↦ (2 : ℚ_[2])) ∧
      (⨅ lam : LinearBrauerChar 2 ℚ_[2] (Multiplicative (ZMod 2))
          (ZMod.ringHom_surjective (PadicInt.toZMod (p := 2))) PadicInt.ker_toZMod, lam.ker) = ⊤ ∧
      Nontrivial (LinearBrauerChar 3 ℚ_[3] (Multiplicative (ZMod 2))
        (ZMod.ringHom_surjective (PadicInt.toZMod (p := 3))) PadicInt.ker_toZMod) ∧
      ((henselianCharLift (p := 3) (R := ℤ_[3]) (ZMod.ringHom_surjective (PadicInt.toZMod (p := 3)))
          PadicInt.ker_toZMod cyclicTwoSignZModThree (Multiplicative.ofAdd (1 : ZMod 2)) :
          ℤ_[3]ˣ) : ℤ_[3]) = -1 ∧
      (⨅ lam : LinearBrauerChar 3 ℚ_[3] (Multiplicative (ZMod 2))
          (ZMod.ringHom_surjective (PadicInt.toZMod (p := 3))) PadicInt.ker_toZMod, lam.ker) = ⊥ :=
  by
  let G := Multiplicative (ZMod 2); let g1 : G := Multiplicative.ofAdd (1 : ZMod 2)
  have hg1 : g1 ≠ 1 := by decide
  have hsurj2 : Function.Surjective (algebraMap ℤ_[2] _) := ZMod.ringHom_surjective PadicInt.toZMod
  have hker2 : RingHom.ker (algebraMap ℤ_[2] (ZMod 2)) = _ := PadicInt.ker_toZMod
  have hsurj3 : Function.Surjective (algebraMap ℤ_[3] _) := ZMod.ringHom_surjective PadicInt.toZMod
  have hker3 : RingHom.ker (algebraMap ℤ_[3] (ZMod 3)) = _ := PadicInt.ker_toZMod
  have hnot2 : ¬ IsLinearBrauerChar 2 ℚ_[2] hsurj2 hker2 (fun _ : pRegularSet 2 G ↦ 2) := fun h ↦ by
    have h1 := ((isLinearBrauerChar_iff_exists_isSimpleModule_and_apply_one_eq_one hsurj2 hker2 _
      ).mp h).2; norm_num at h1
  have hsign_ne : cyclicTwoSignZModThree ≠ 1 := fun h ↦ by
    have hval := congrArg (fun χ : G →* (ZMod 3)ˣ ↦ (χ g1 : ZMod 3)) h; revert hval; decide
  have : Nontrivial (G →* (ZMod 3)ˣ) := ⟨⟨1, cyclicTwoSignZModThree, hsign_ne.symm⟩⟩
  have hlift_neg1 : ((henselianCharLift (p := 3) (R := ℤ_[3]) hsurj3 hker3
      cyclicTwoSignZModThree g1 : ℤ_[3]ˣ) : ℤ_[3]) = -1 := by
    let u := henselianCharLift (p := 3) (R := ℤ_[3]) hsurj3 hker3 cyclicTwoSignZModThree g1
    have hu2 : (u : ℤ_[3]) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, show g1 ^ 2 = 1 by decide, map_one, Units.val_one]
    refine (sq_eq_one_iff.mp hu2).resolve_left fun h1 ↦ ?_
    have hred := algebraMap_henselianCharLift (p := 3) hsurj3 hker3 cyclicTwoSignZModThree g1
    rw [h1, map_one, show (cyclicTwoSignZModThree g1 : ZMod 3) = -1 by decide] at hred
    exact absurd hred (by decide)
  have : Algebra.IsSchurSplit (ZMod 3) ((ZMod 3)[G]) := isSchurSplit_cyclicTwo_zmodThree
  have hker_bot : (⨅ lam : LinearBrauerChar 3 ℚ_[3] G hsurj3 hker3, lam.ker) = ⊥ := by
    rw [LinearBrauerChar.iInf_ker_eq_commutator_sup_piResidual (p := 3) (K := ℚ_[3]) hsurj3 hker3]
    have hpi : IsPiGroup ({3}ᶜ : Set ℕ) G := isPiGroup_iff_prime_dvd_card.mpr fun q hq hdvd ↦ by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at hdvd
      exact ((Nat.dvd_prime Nat.prime_two).mp hdvd).elim (fun h1 ↦ absurd h1 hq.ne_one)
        (by rintro rfl; decide)
    rw [eq_bot_iff.mpr (Group.Abelianization.commutator_le_ker (MonoidHom.id G)),
      Subgroup.piResidual_eq_bot_iff.mpr hpi, bot_sup_eq]
  exact ⟨⟨⟨1, g1, hg1.symm⟩⟩, (1 : LinearBrauerChar 2 ℚ_[2] G hsurj2 hker2).isLinearBrauerChar',
    hnot2, eq_top_iff.mpr fun _ _ ↦ Subgroup.mem_iInf.mpr fun _ ↦
      MonoidHom.mem_ker.mpr (Subsingleton.elim _ _),
    (linearBrauerCharEquiv (p := 3) (K := ℚ_[3]) (G := G) hsurj3 hker3).symm.injective.nontrivial,
    hlift_neg1, hker_bot⟩
end CyclicTwoTwistWitness
end TauCeti

end
