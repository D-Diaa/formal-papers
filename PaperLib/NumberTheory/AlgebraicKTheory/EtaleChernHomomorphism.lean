module

public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PaperLib.NumberTheory.AlgebraicKTheory.ChernTransferProduct
public import PaperLib.NumberTheory.AlgebraicKTheory.CompletedChernLimit
public import PaperLib.NumberTheory.AlgebraicKTheory.ModPrimeTate
public import PaperLib.NumberTheory.AlgebraicKTheory.ProjectiveTateLimit
public import PaperLib.NumberTheory.AlgebraicKTheory.SouleChernTower
public import PaperLib.NumberTheory.AlgebraicKTheory.UniversalLinearChern

/-!
# Dwyer–Friedlander–Soulé $p$-Adic Étale Chern Class Homomorphisms

This module constructs and analyzes the higher $p$-adic étale Chern class homomorphisms
$c_{i, 1} : K_{2i-1}(\mathcal{O}_F[1/p]) \to H^1_{\mathrm{ét}}(\mathcal{O}_F[1/p], \mathbb{Z}_p(i))$
for odd primes $p$ and weights $i \ge 2$ as inverse limits of universal $\mathrm{GL}_N$-stable
mod-$p^m$ Chern classes, following C. Soulé, *Invent. Math.* **55** (1979), 251–295, and
W. G. Dwyer and E. M. Friedlander, *Trans. Amer. Math. Soc.* **292** (1985), 247–280, under
standard Lean axioms.

## Main declarations

1. **Stabilized $\mathrm{GL}_\infty$ Representation $K$-Groups**:
   `mapGL`, `mapGL_blockDirectSumGL`, `mapGL_stabilizeGL`, `mapRep`, `StabilizedWhitneyRel`,
   `stabilizedWhitneySubgroup`, `StabilizedRepKGroup`, `repClass`, `liftStabilizedRepKGroup`, and
   `mapStabilizedRepKGroup`.
2. **Universal Mod-$p^m$ Chern Towers and Assembled $p$-Adic Étale Chern Homomorphisms**:
   `stableClassInModPrimeTateH1`, `UniversalChernTower`,
   `UniversalChernTower.ofEquivariantCocycleTower`, `UniversalChernTower.comapRing`,
   `UniversalChernTower.levelEtaleChernHom`, `UniversalChernTower.etaleChernHom`,
   `UniversalChernTower.etaleChernRep`,
   `UniversalChernTower.etaleChernRep_stabilize_and_directSum`, and
   `UniversalChernTower.ofEquivariantCocycleTower_gaugeTwistUpper`.
3. **$\mathbb{Z}_p$-Completed Étale Chern Maps, Naturality, Transfer, and End-to-End Synthesis**:
   `UniversalChernTower.completedEtaleChernMap`,
   `UniversalChernTower.etaleChernHom_comapRing`,
   `UniversalChernTower.completedEtaleChernMap_comapRing`,
   `UniversalChernTower.etaleChernHom_pullback_naturality`,
   `UniversalChernTower.completedEtaleChernMap_pullback_naturality`,
   `UniversalChernTower.toEtaleChernCharacter`,
   `UniversalChernTower.surjective_and_borel_isomorphism_via_carrier`,
   `UniversalChernTower.adams_annihilation_and_smallWeight_surjectivity`,
   `tateCharacterOfTower`, `modPrimeTateH1EquivTwistH1`,
   `UniversalChernTower.cup_projection_and_galois_descent`, and
   `UniversalChernTower.transfer_and_primeToP_splitting`.
4. **Concrete $\mathrm{GL}_2(\mathbb{Q})$ / $\mathrm{GL}_3(\mathbb{Q})$ Producers and Sharpness**:
   `kummerDetUniversalChernTower`, `ratShearUniversalChernThree`, `ratUpperTriUniversalChernFive`,
   `regularDihedralUniversalChernThree`, `regularDihedralUniversalChernFive`,
   `concrete_weightTwo_gl2_gl3_etaleChern_nontrivial`,
   `concrete_regularWeightThree_dihedral_etaleChern_nontrivial`,
   `concrete_gl_twistH1_and_transfer_nontrivial`,
   `sharpness_dyadic_gl2_chern_h0_obstruction`,
   `sharpness_fermatWeight_gl_chern_h0_obstruction`, and
   `sharpness_factorialThreshold_gl2_no_etaleChernCharacter`.

Corresponds 1-to-1.
-/

@[expose] public noncomputable section

open NumberTheory.AlgebraicKTheory
open scoped BigOperators Matrix TensorProduct
open scoped ChernTransferProduct ChernTransferProduct.PullbackRootGroup CompletedChernLimit
open scoped KummerUnitClass KummerUnitClass.TwistedCocycle KummerUnitClass.PadicKummerH1
open scoped KummerUnitClass.ShearModule KummerUnitClass.DihedralKummerGroup LodayTwistPairing
open scoped ModPrimeTate ModPrimeTate.CyclotomicTowerCharacter ModPrimeTate.TwistedOneCocycle
open scoped ProjectiveTateLimit ProjectiveTateLimit.ProjectiveModTower
open scoped ProjectiveTateLimit.ProjectiveTowerHom ProjectiveTateLimit.PadicTwistedCocycle
open scoped SouleChernTower SouleChernTower.ChernLevelTower SouleChernTower.AdamsChernTower
open scoped UniversalLinearChern UniversalLinearChern.TwistedOneCocycle
open scoped UniversalLinearChern.KummerCocycleHom UniversalLinearChern.EquivariantChernCocycle
open scoped UniversalLinearChern.StableChernClassHom
open scoped CorestrictionNormTransfer SubgroupRestrictionMap TransferCupFormula
namespace NumberTheory.AlgebraicKTheory.EtaleChernHomomorphism
universe u v w
/-! ### Section 1: Stabilized Representation $K$-Groups -/
section StabilizedRepKGroup
/-- Entrywise pushforward $\mathrm{GL}_N(R) \to \mathrm{GL}_N(S)$ along $\varphi : R \to+* S$. -/
def mapGL {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S) (N : ℕ) :
    GL (Fin N) R →* GL (Fin N) S :=
  Units.map (RingHom.mapMatrix φ).toMonoidHom
@[scoped simp]
theorem val_mapGL {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S) (N : ℕ)
    (A : GL (Fin N) R) : (mapGL φ N A).val = A.val.map φ := rfl

/-- Determinant compatibility of `mapGL`. -/
theorem det_mapGL {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S) (N : ℕ)
    (A : GL (Fin N) R) :
    Matrix.GeneralLinearGroup.det (mapGL φ N A) =
      Units.map φ.toMonoidHom (Matrix.GeneralLinearGroup.det A) :=
  Units.ext (RingHom.map_det φ A.val).symm

/-- `mapGL` commutes with `UniversalLinearChern.blockDirectSumGL`. -/
theorem mapGL_blockDirectSumGL {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (M N : ℕ) (A : GL (Fin M) R) (B : GL (Fin N) R) :
    mapGL φ (M + N) (UniversalLinearChern.blockDirectSumGL M N (A, B)) =
      UniversalLinearChern.blockDirectSumGL M N (mapGL φ M A, mapGL φ N B) := by
  refine Units.ext (Matrix.ext fun r s => ?_)
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective r
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective s
  simp only [val_mapGL, UniversalLinearChern.val_blockDirectSumGL, Matrix.map_apply,
    UniversalLinearChern.blockDirectSumRingHom_apply_finSumFinEquiv]
  exact x.casesOn (fun _ => y.casesOn (fun _ => rfl) fun _ => map_zero φ)
    fun _ => y.casesOn (fun _ => map_zero φ) fun _ => rfl

/-- `mapGL` commutes with upper-left matrix stabilization `UniversalLinearChern.stabilizeGL`. -/
theorem mapGL_stabilizeGL {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (N : ℕ) (A : GL (Fin N) R) :
    mapGL φ (N + 1) (UniversalLinearChern.stabilizeGL N A) =
      UniversalLinearChern.stabilizeGL N (mapGL φ N A) := by
  change mapGL φ (N + 1) (UniversalLinearChern.blockDirectSumGL N 1 (A, 1)) =
    UniversalLinearChern.blockDirectSumGL N 1 (mapGL φ N A, 1)
  rw [mapGL_blockDirectSumGL, map_one]

/-- Pushforward of a representation $\rho : G \to \mathrm{GL}_N(R)$ along $\varphi : R \to+* S$. -/
def mapRep {G : Type u} {R : Type v} {S : Type w} [Group G] [CommRing R] [CommRing S]
    (φ : R →+* S) {N : ℕ} (ρ : G →* GL (Fin N) R) : G →* GL (Fin N) S :=
  (mapGL φ N).comp ρ

/-- Elementary Stabilization–Conjugation–Whitney relation generators on representations. -/
inductive StabilizedWhitneyRel (G : Type u) [Group G] (R : Type v) [CommRing R] :
    FreeAbelianGroup (Σ N : ℕ, G →* GL (Fin N) R) → Prop
  | trivial (N : ℕ) : StabilizedWhitneyRel G R (FreeAbelianGroup.of ⟨N, 1⟩)
  | stabilize (N : ℕ) (ρ : G →* GL (Fin N) R) :
      StabilizedWhitneyRel G R
        (FreeAbelianGroup.of ⟨N + 1, UniversalLinearChern.stabilizeRep N ρ⟩ -
          FreeAbelianGroup.of ⟨N, ρ⟩)
  | conj {N : ℕ} (P : GL (Fin N) R) (ρ : G →* GL (Fin N) R) :
      StabilizedWhitneyRel G R
        (FreeAbelianGroup.of ⟨N, UniversalLinearChern.conjRep P ρ⟩ -
          FreeAbelianGroup.of ⟨N, ρ⟩)
  | directSum {M N : ℕ} (ρ₁ : G →* GL (Fin M) R) (ρ₂ : G →* GL (Fin N) R) :
      StabilizedWhitneyRel G R
        (FreeAbelianGroup.of ⟨M + N, UniversalLinearChern.directSumRep ρ₁ ρ₂⟩ -
          (FreeAbelianGroup.of ⟨M, ρ₁⟩ + FreeAbelianGroup.of ⟨N, ρ₂⟩))

/-- Defining relation subgroup for stabilized $\mathrm{GL}_\infty(R)$-representations. -/
def stabilizedWhitneySubgroup (G : Type u) [Group G] (R : Type v) [CommRing R] :
    AddSubgroup (FreeAbelianGroup (Σ N : ℕ, G →* GL (Fin N) R)) :=
  AddSubgroup.closure {z | StabilizedWhitneyRel G R z}

/-- Grothendieck–Quillen stabilized representation $K$-group $\mathcal{K}_{\mathrm{GL}}(G, R)$. -/
def StabilizedRepKGroup (G : Type u) [Group G] (R : Type v) [CommRing R] : Type (max u v) :=
  FreeAbelianGroup (Σ N : ℕ, G →* GL (Fin N) R) ⧸ stabilizedWhitneySubgroup G R

/-- Canonical additive commutative group structure on `StabilizedRepKGroup G R`. -/
scoped instance instAddCommGroupStabilizedRepKGroup (G : Type u) [Group G]
    (R : Type v) [CommRing R] : AddCommGroup (StabilizedRepKGroup G R) :=
  QuotientAddGroup.Quotient.addCommGroup (stabilizedWhitneySubgroup G R)

/-- Class $[\rho]_K \in \mathcal{K}_{\mathrm{GL}}(G, R)$ of $\rho : G \to \mathrm{GL}_N(R)$. -/
def repClass {G : Type u} [Group G] {R : Type v} [CommRing R] (N : ℕ)
    (ρ : G →* GL (Fin N) R) : StabilizedRepKGroup G R :=
  QuotientAddGroup.mk (FreeAbelianGroup.of ⟨N, ρ⟩)

private lemma mk_eq_of_rel {G : Type u} [Group G] {R : Type v} [CommRing R]
    {x y : FreeAbelianGroup (Σ N : ℕ, G →* GL (Fin N) R)}
    (h : StabilizedWhitneyRel G R (x - y)) :
    (QuotientAddGroup.mk x : StabilizedRepKGroup G R) = QuotientAddGroup.mk y :=
  (QuotientAddGroup.eq_iff_sub_mem (N := stabilizedWhitneySubgroup G R)).mpr
    (AddSubgroup.subset_closure h)

@[scoped simp]
theorem repClass_one {G : Type u} [Group G] {R : Type v} [CommRing R] (N : ℕ) :
    repClass (G := G) (R := R) N 1 = 0 :=
  (QuotientAddGroup.eq_zero_iff (N := stabilizedWhitneySubgroup G R) _).mpr
    (AddSubgroup.subset_closure (StabilizedWhitneyRel.trivial N))

@[scoped simp]
theorem repClass_stabilizeRep {G : Type u} [Group G] {R : Type v} [CommRing R] (N : ℕ)
    (ρ : G →* GL (Fin N) R) :
    repClass (N + 1) (UniversalLinearChern.stabilizeRep N ρ) = repClass N ρ :=
  mk_eq_of_rel (StabilizedWhitneyRel.stabilize N ρ)

@[scoped simp]
theorem repClass_stabilizeRepIter {G : Type u} [Group G] {R : Type v} [CommRing R] (N k : ℕ)
    (ρ : G →* GL (Fin N) R) :
    repClass (N + k) (UniversalLinearChern.stabilizeRepIter N k ρ) = repClass N ρ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hcomp : UniversalLinearChern.stabilizeRepIter N (k + 1) ρ =
        UniversalLinearChern.stabilizeRep (N + k) (UniversalLinearChern.stabilizeRepIter N k ρ) :=
      MonoidHom.ext fun _ => rfl
    change repClass ((N + k) + 1) (UniversalLinearChern.stabilizeRepIter N (k + 1) ρ) = repClass N ρ
    rw [hcomp, repClass_stabilizeRep, ih]

/-- Whitney block-direct-sum additivity in `StabilizedRepKGroup G R`. -/
theorem repClass_directSumRep {G : Type u} [Group G] {R : Type v} [CommRing R] {M N : ℕ}
    (ρ₁ : G →* GL (Fin M) R) (ρ₂ : G →* GL (Fin N) R) :
    repClass (M + N) (UniversalLinearChern.directSumRep ρ₁ ρ₂) =
      repClass M ρ₁ + repClass N ρ₂ :=
  mk_eq_of_rel (StabilizedWhitneyRel.directSum ρ₁ ρ₂)

@[scoped simp]
theorem repClass_conjRep {G : Type u} [Group G] {R : Type v} [CommRing R] {N : ℕ}
    (P : GL (Fin N) R) (ρ : G →* GL (Fin N) R) :
    repClass N (UniversalLinearChern.conjRep P ρ) = repClass N ρ :=
  mk_eq_of_rel (StabilizedWhitneyRel.conj P ρ)

/-- Universal property descent of a stabilization-, conjugation-, and direct-sum-compatible
invariant on representations to an additive homomorphism out of `StabilizedRepKGroup G R`. -/
def liftStabilizedRepKGroup {G : Type u} [Group G] {R : Type v} [CommRing R]
    {A : Type w} [AddCommGroup A] (f : ∀ N : ℕ, (G →* GL (Fin N) R) → A)
    (htriv : ∀ N : ℕ, f N 1 = 0)
    (hstab : ∀ (N : ℕ) (ρ : G →* GL (Fin N) R),
      f (N + 1) (UniversalLinearChern.stabilizeRep N ρ) = f N ρ)
    (hsum : ∀ {M N : ℕ} (ρ₁ : G →* GL (Fin M) R) (ρ₂ : G →* GL (Fin N) R),
      f (M + N) (UniversalLinearChern.directSumRep ρ₁ ρ₂) = f M ρ₁ + f N ρ₂)
    (hconj : ∀ {N : ℕ} (P : GL (Fin N) R) (ρ : G →* GL (Fin N) R),
      f N (UniversalLinearChern.conjRep P ρ) = f N ρ) :
    StabilizedRepKGroup G R →+ A :=
  let liftFree : FreeAbelianGroup (Σ N : ℕ, G →* GL (Fin N) R) →+ A :=
    FreeAbelianGroup.lift fun x => f x.1 x.2
  have hle : stabilizedWhitneySubgroup G R ≤ liftFree.ker :=
    (AddSubgroup.closure_le liftFree.ker).2 (by
      rintro _ (⟨N⟩ | ⟨N, ρ⟩ | ⟨P, ρ⟩ | ⟨ρ₁, ρ₂⟩)
      · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, FreeAbelianGroup.lift_apply_of, htriv]
      · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of,
          FreeAbelianGroup.lift_apply_of, hstab, sub_self]
      · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of,
          FreeAbelianGroup.lift_apply_of, hconj, sub_self]
      · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_add, FreeAbelianGroup.lift_apply_of,
          FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, hsum, sub_self])
  QuotientAddGroup.lift (stabilizedWhitneySubgroup G R) liftFree fun _ hx => hle hx

@[scoped simp]
theorem liftStabilizedRepKGroup_repClass {G : Type u} [Group G] {R : Type v} [CommRing R]
    {A : Type w} [AddCommGroup A] (f : ∀ N : ℕ, (G →* GL (Fin N) R) → A)
    (htriv : ∀ N : ℕ, f N 1 = 0)
    (hstab : ∀ (N : ℕ) (ρ : G →* GL (Fin N) R),
      f (N + 1) (UniversalLinearChern.stabilizeRep N ρ) = f N ρ)
    (hsum : ∀ {M N : ℕ} (ρ₁ : G →* GL (Fin M) R) (ρ₂ : G →* GL (Fin N) R),
      f (M + N) (UniversalLinearChern.directSumRep ρ₁ ρ₂) = f M ρ₁ + f N ρ₂)
    (hconj : ∀ {N : ℕ} (P : GL (Fin N) R) (ρ : G →* GL (Fin N) R),
      f N (UniversalLinearChern.conjRep P ρ) = f N ρ)
    (N : ℕ) (ρ : G →* GL (Fin N) R) :
    liftStabilizedRepKGroup f htriv hstab hsum hconj (repClass N ρ) = f N ρ :=
  FreeAbelianGroup.lift_apply_of _ (⟨N, ρ⟩ : Σ n : ℕ, G →* GL (Fin n) R)

/-- Uniqueness of additive homomorphisms out of `StabilizedRepKGroup G R`. -/
theorem liftStabilizedRepKGroup_unique {G : Type u} [Group G] {R : Type v} [CommRing R]
    {A : Type w} [AddCommGroup A] {g₁ g₂ : StabilizedRepKGroup G R →+ A}
    (h : ∀ (N : ℕ) (ρ : G →* GL (Fin N) R), g₁ (repClass N ρ) = g₂ (repClass N ρ)) :
    g₁ = g₂ := by
  ext z
  refine QuotientAddGroup.induction_on z fun w => ?_
  let q := QuotientAddGroup.mk' (stabilizedWhitneySubgroup G R)
  exact DFunLike.congr_fun (FreeAbelianGroup.lift_ext (g₁.comp q) (g₂.comp q) fun ⟨N, ρ⟩ => h N ρ) w

/-- Functoriality of `StabilizedRepKGroup` along $\varphi : R \to+* S$ and $\psi : H \to* G$. -/
def mapStabilizedRepKGroup {G H R S : Type*}
    [Group G] [Group H] [CommRing R] [CommRing S] (φ : R →+* S) (ψ : H →* G) :
    StabilizedRepKGroup G R →+ StabilizedRepKGroup H S :=
  liftStabilizedRepKGroup (fun N ρ => repClass N (mapRep φ (ρ.comp ψ)))
    (fun N => by
      have h1 : mapRep φ ((1 : G →* GL (Fin N) R).comp ψ) = 1 :=
        MonoidHom.ext fun _ => by simp [mapRep]
      rw [h1, repClass_one])
    (fun N ρ => by
      have hst : mapRep φ ((UniversalLinearChern.stabilizeRep N ρ).comp ψ) =
          UniversalLinearChern.stabilizeRep N (mapRep φ (ρ.comp ψ)) :=
        MonoidHom.ext fun h => mapGL_stabilizeGL φ N (ρ (ψ h))
      rw [hst, repClass_stabilizeRep])
    (fun ρ₁ ρ₂ => by
      have hds : mapRep φ ((UniversalLinearChern.directSumRep ρ₁ ρ₂).comp ψ) =
          UniversalLinearChern.directSumRep (mapRep φ (ρ₁.comp ψ)) (mapRep φ (ρ₂.comp ψ)) :=
        MonoidHom.ext fun h => mapGL_blockDirectSumGL φ _ _ (ρ₁ (ψ h)) (ρ₂ (ψ h))
      rw [hds, repClass_directSumRep])
    (fun {N} P ρ => by
      have hcj : mapRep φ ((UniversalLinearChern.conjRep P ρ).comp ψ) =
          UniversalLinearChern.conjRep (mapGL φ N P) (mapRep φ (ρ.comp ψ)) :=
        MonoidHom.ext fun h => by
          change mapGL φ N (P * ρ (ψ h) * P⁻¹) =
            mapGL φ N P * mapGL φ N (ρ (ψ h)) * (mapGL φ N P)⁻¹
          rw [map_mul, map_mul, map_inv]
      rw [hcj, repClass_conjRep])

@[scoped simp]
theorem mapStabilizedRepKGroup_repClass {G H R S : Type*}
    [Group G] [Group H] [CommRing R] [CommRing S] (φ : R →+* S) (ψ : H →* G)
    (N : ℕ) (ρ : G →* GL (Fin N) R) :
    mapStabilizedRepKGroup φ ψ (repClass N ρ) = repClass N (mapRep φ (ρ.comp ψ)) :=
  liftStabilizedRepKGroup_repClass _ _ _ _ _ N ρ

/-- Identity functoriality of `mapStabilizedRepKGroup`. -/
@[scoped simp]
theorem mapStabilizedRepKGroup_id {G : Type u} {R : Type v} [Group G] [CommRing R] :
    mapStabilizedRepKGroup (RingHom.id R) (MonoidHom.id G) =
      AddMonoidHom.id (StabilizedRepKGroup G R) :=
  liftStabilizedRepKGroup_unique fun N ρ => by
    rw [mapStabilizedRepKGroup_repClass, AddMonoidHom.id_apply]
    rfl

/-- Composition law for `mapStabilizedRepKGroup`. -/
theorem mapStabilizedRepKGroup_comp {G₁ G₂ G₃ R₁ R₂ R₃ : Type*}
    [Group G₁] [Group G₂] [Group G₃] [CommRing R₁] [CommRing R₂] [CommRing R₃]
    (φ₁ : R₁ →+* R₂) (φ₂ : R₂ →+* R₃) (ψ₁ : G₂ →* G₁) (ψ₂ : G₃ →* G₂) :
    mapStabilizedRepKGroup (φ₂.comp φ₁) (ψ₁.comp ψ₂) =
      (mapStabilizedRepKGroup φ₂ ψ₂).comp (mapStabilizedRepKGroup φ₁ ψ₁) :=
  liftStabilizedRepKGroup_unique fun N ρ => by
    rw [mapStabilizedRepKGroup_repClass, AddMonoidHom.comp_apply,
      mapStabilizedRepKGroup_repClass, mapStabilizedRepKGroup_repClass]
    rfl

end StabilizedRepKGroup

/-! ### Section 2: Universal Mod-$p^m$ Chern Towers and Assembled $p$-Adic Étale Chern Maps -/

section UniversalChernTower

/-- Transport of a `UniversalLinearChern.StableChernClassHom` into `ModPrimeTate.ModPrimeTateH1`. -/
def stableClassInModPrimeTateH1 {G : Type u} [Group G] {R : Type v} [CommRing R] {p m i : ℕ}
    (χ : ModPrimeTate.CyclotomicTowerCharacter G p)
    (S : UniversalLinearChern.StableChernClassHom G R p m i)
    (hχ : S.cyclotomic = χ.charMod m) (N : ℕ) (ρ : G →* GL (Fin N) R) :
    ModPrimeTate.ModPrimeTateH1 χ m i :=
  CompletedChernLimit.twistedH1EquivModPrimeTateH1 χ m i
    (UniversalLinearChern.castTwistedH1 hχ (S.chernClass N ρ))

/-- Compatible projective tower of universal $\mathrm{GL}_\infty$-stable mod-$p^m$ Chern classes of
weight $i$ on representations of $G$ over $R$. -/
structure UniversalChernTower (G : Type u) [Group G] (R : Type v) [CommRing R] (p i : ℕ) where
  /-- Underlying compatible tower of mod-$p^m$ cyclotomic characters on $G$. -/
  cyclotomicTower : ModPrimeTate.CyclotomicTowerCharacter G p
  /-- Finite-level $\mathrm{GL}_\infty$-stable mod-$p^m$ Chern class homomorphism. -/
  levelChern : ∀ m : ℕ, UniversalLinearChern.StableChernClassHom G R p m i
  /-- Identification of the level-$m$ cyclotomic character with `cyclotomicTower.charMod m`. -/
  cyclotomic_eq : ∀ m : ℕ, (levelChern m).cyclotomic = cyclotomicTower.charMod m
  /-- Projective compatibility across $m \le m'$ in `ModPrimeTateH1`. -/
  compat_reduce : ∀ {m m' : ℕ} (hle : m ≤ m') (N : ℕ) (ρ : G →* GL (Fin N) R),
    ModPrimeTate.reduceH1 cyclotomicTower i hle
      (stableClassInModPrimeTateH1 cyclotomicTower (levelChern m') (cyclotomic_eq m') N ρ) =
      stableClassInModPrimeTateH1 cyclotomicTower (levelChern m) (cyclotomic_eq m) N ρ

namespace UniversalChernTower

section CoreAndSynthesis

variable {G : Type u} [Group G] {R : Type v} [CommRing R] {p i : ℕ}

/-- Level-$m$ cohomology class in `ModPrimeTateH1` assigned to $\rho : G \to \mathrm{GL}_N(R)$. -/
def classMod (U : UniversalChernTower G R p i) (m N : ℕ) (ρ : G →* GL (Fin N) R) :
    ModPrimeTate.ModPrimeTateH1 U.cyclotomicTower m i :=
  stableClassInModPrimeTateH1 U.cyclotomicTower (U.levelChern m) (U.cyclotomic_eq m) N ρ

@[scoped simp]
theorem classMod_trivial (U : UniversalChernTower G R p i) (m N : ℕ) :
    U.classMod m N 1 = 0 := by
  dsimp only [classMod, stableClassInModPrimeTateH1]
  rw [(U.levelChern m).chernClass_trivial N, map_zero, map_zero]

@[scoped simp]
theorem classMod_stabilizeRep (U : UniversalChernTower G R p i) (m N : ℕ)
    (ρ : G →* GL (Fin N) R) :
    U.classMod m (N + 1) (UniversalLinearChern.stabilizeRep N ρ) = U.classMod m N ρ := by
  dsimp only [classMod, stableClassInModPrimeTateH1]
  rw [(U.levelChern m).chernClass_stabilize N ρ]

theorem classMod_directSumRep (U : UniversalChernTower G R p i) (m : ℕ) {M N : ℕ}
    (ρ₁ : G →* GL (Fin M) R) (ρ₂ : G →* GL (Fin N) R) :
    U.classMod m (M + N) (UniversalLinearChern.directSumRep ρ₁ ρ₂) =
      U.classMod m M ρ₁ + U.classMod m N ρ₂ := by
  dsimp only [classMod, stableClassInModPrimeTateH1]
  rw [(U.levelChern m).chernClass_directSum ρ₁ ρ₂, map_add, map_add]

@[scoped simp]
theorem classMod_conjRep (U : UniversalChernTower G R p i) (m : ℕ) {N : ℕ}
    (P : GL (Fin N) R) (ρ : G →* GL (Fin N) R) :
    U.classMod m N (UniversalLinearChern.conjRep P ρ) = U.classMod m N ρ := by
  dsimp only [classMod, stableClassInModPrimeTateH1]
  rw [(U.levelChern m).chernClass_conj P ρ]

/-- Construction of a `UniversalChernTower` from a level-compatible family of
`UniversalLinearChern.EquivariantChernCocycle`s. -/
def ofEquivariantCocycleTower (χ : ModPrimeTate.CyclotomicTowerCharacter G p)
    (C : ∀ m : ℕ, UniversalLinearChern.EquivariantChernCocycle G R p m i)
    (hχ : ∀ m : ℕ, (C m).cyclotomic = χ.charMod m)
    (hred : ∀ {m m' : ℕ} (hle : m ≤ m') (N : ℕ) (ρ : G →* GL (Fin N) R) (g : G),
      ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m)) ((C m').cocycle N ρ g) =
        (C m).cocycle N ρ g) :
    UniversalChernTower G R p i where
  cyclotomicTower := χ
  levelChern m := (C m).toStableChernClassHom
  cyclotomic_eq := hχ
  compat_reduce {m m'} hle N ρ := by
    let fTop : G → ZMod (p ^ m') := fun g => (C m').cocycle N ρ g
    let fBot : G → ZMod (p ^ m) := fun g => (C m).cocycle N ρ g
    let cTop : UniversalLinearChern.TwistedOneCocycle G (χ.charMod m') i :=
      ⟨fTop, fun g h => by
        have hm : fTop (g * h) =
            fTop g + (((C m').cyclotomic g ^ i : _) : ZMod (p ^ m')) * fTop h :=
          ((C m').cocycle N ρ).map_mul_twisted g h
        rw [hχ m'] at hm
        exact hm⟩
    let cBot : UniversalLinearChern.TwistedOneCocycle G (χ.charMod m) i :=
      ⟨fBot, fun g h => by
        have hm : fBot (g * h) =
            fBot g + (((C m).cyclotomic g ^ i : _) : ZMod (p ^ m)) * fBot h :=
          ((C m).cocycle N ρ).map_mul_twisted g h
        rw [hχ m] at hm
        exact hm⟩
    have hχTop : ((C m').toStableChernClassHom).cyclotomic = χ.charMod m' := hχ m'
    have hχBot : ((C m).toStableChernClassHom).cyclotomic = χ.charMod m := hχ m
    have hTop : UniversalLinearChern.castTwistedH1 hχTop
        (((C m').toStableChernClassHom).chernClass N ρ) =
        UniversalLinearChern.twistedH1Mk (χ.charMod m') i cTop :=
      CompletedChernLimit.castTwistedH1_mk_of_eq (hχ m') ((C m').cocycle N ρ) cTop fun _ => rfl
    have hBot : UniversalLinearChern.castTwistedH1 hχBot
        (((C m).toStableChernClassHom).chernClass N ρ) =
        UniversalLinearChern.twistedH1Mk (χ.charMod m) i cBot :=
      CompletedChernLimit.castTwistedH1_mk_of_eq (hχ m) ((C m).cocycle N ρ) cBot fun _ => rfl
    have hcompat : UniversalLinearChern.reduceCyclotomic p hle (χ.charMod m') = χ.charMod m :=
      χ.compat hle
    change ModPrimeTate.reduceH1 χ i hle
        (CompletedChernLimit.twistedH1EquivModPrimeTateH1 χ m' i
          (UniversalLinearChern.castTwistedH1 hχTop
            (((C m').toStableChernClassHom).chernClass N ρ))) =
      CompletedChernLimit.twistedH1EquivModPrimeTateH1 χ m i
        (UniversalLinearChern.castTwistedH1 hχBot
          (((C m).toStableChernClassHom).chernClass N ρ))
    rw [hTop, hBot, CompletedChernLimit.reduceH1_twistedH1EquivModPrimeTateH1,
      UniversalLinearChern.reduceTwistedH1_mk]
    exact congrArg _ (CompletedChernLimit.castTwistedH1_mk_of_eq hcompat _ _ (hred hle N ρ))

/-- Ring pullback $\varphi^*\mathcal{U}$ of a `UniversalChernTower` along $\varphi : R \to+* S$. -/
def comapRing {S : Type w} [CommRing S] (U : UniversalChernTower G S p i) (φ : R →+* S) :
    UniversalChernTower G R p i where
  cyclotomicTower := U.cyclotomicTower
  levelChern m :=
    { cyclotomic := (U.levelChern m).cyclotomic
      chernClass := fun N ρ => (U.levelChern m).chernClass N (mapRep φ ρ)
      chernClass_trivial := fun N => by
        have h1 : mapRep φ (1 : G →* GL (Fin N) R) = 1 := MonoidHom.ext fun _ => by simp [mapRep]
        rw [h1, (U.levelChern m).chernClass_trivial]
      chernClass_stabilize := fun N ρ => by
        have hst : mapRep φ (UniversalLinearChern.stabilizeRep N ρ) =
            UniversalLinearChern.stabilizeRep N (mapRep φ ρ) :=
          MonoidHom.ext fun g => mapGL_stabilizeGL φ N (ρ g)
        rw [hst, (U.levelChern m).chernClass_stabilize]
      chernClass_directSum := fun ρ₁ ρ₂ => by
        have hds : mapRep φ (UniversalLinearChern.directSumRep ρ₁ ρ₂) =
            UniversalLinearChern.directSumRep (mapRep φ ρ₁) (mapRep φ ρ₂) :=
          MonoidHom.ext fun g => mapGL_blockDirectSumGL φ _ _ (ρ₁ g) (ρ₂ g)
        rw [hds, (U.levelChern m).chernClass_directSum]
      chernClass_conj := fun {N} P ρ => by
        have hcj : mapRep φ (UniversalLinearChern.conjRep P ρ) =
            UniversalLinearChern.conjRep (mapGL φ N P) (mapRep φ ρ) :=
          MonoidHom.ext fun g => by
            change mapGL φ N (P * ρ g * P⁻¹) = mapGL φ N P * mapGL φ N (ρ g) * (mapGL φ N P)⁻¹
            rw [map_mul, map_mul, map_inv]
        rw [hcj, (U.levelChern m).chernClass_conj] }
  cyclotomic_eq := U.cyclotomic_eq
  compat_reduce hle N ρ := U.compat_reduce hle N (mapRep φ ρ)

/-- Level-$m$ étale Chern homomorphism on `StabilizedRepKGroup G R`. -/
def levelEtaleChernHom (U : UniversalChernTower G R p i) (m : ℕ) :
    StabilizedRepKGroup G R →+ ModPrimeTate.ModPrimeTateH1 U.cyclotomicTower m i :=
  liftStabilizedRepKGroup (U.classMod m) (U.classMod_trivial m) (U.classMod_stabilizeRep m)
    (U.classMod_directSumRep m) (U.classMod_conjRep m)

@[scoped simp]
theorem levelEtaleChernHom_repClass (U : UniversalChernTower G R p i) (m N : ℕ)
    (ρ : G →* GL (Fin N) R) :
    U.levelEtaleChernHom m (repClass N ρ) = U.classMod m N ρ :=
  liftStabilizedRepKGroup_repClass _ _ _ _ _ N ρ

theorem reduceH1_comp_levelEtaleChernHom (U : UniversalChernTower G R p i) {m m' : ℕ}
    (hle : m ≤ m') :
    ((CompletedChernLimit.etaleChernTargetTower U.cyclotomicTower i).transition hle).comp
      (U.levelEtaleChernHom m') = U.levelEtaleChernHom m :=
  liftStabilizedRepKGroup_unique fun N ρ => by
    change ModPrimeTate.reduceH1 U.cyclotomicTower i hle
        (U.levelEtaleChernHom m' (repClass N ρ)) = U.levelEtaleChernHom m (repClass N ρ)
    rw [levelEtaleChernHom_repClass, levelEtaleChernHom_repClass]
    exact U.compat_reduce hle N ρ

/-- **Dwyer–Friedlander–Soulé Assembled $p$-Adic Étale Chern Homomorphism** $c_{i, 1}$ on
`StabilizedRepKGroup G R` into the inverse limit of mod-$p^m$ Tate $H^1$. -/
def etaleChernHom (U : UniversalChernTower G R p i) :
    StabilizedRepKGroup G R →+
      ProjectiveTateLimit.InverseLimitElement
        (CompletedChernLimit.etaleChernTargetTower U.cyclotomicTower i) :=
  ProjectiveTateLimit.liftToInverseLimit
    (CompletedChernLimit.etaleChernTargetTower U.cyclotomicTower i)
    U.levelEtaleChernHom fun hle => U.reduceH1_comp_levelEtaleChernHom hle

@[scoped simp]
theorem etaleChernHom_val (U : UniversalChernTower G R p i) (x : StabilizedRepKGroup G R)
    (m : ℕ) : (U.etaleChernHom x).val m = U.levelEtaleChernHom m x := rfl

/-- Assembled $p$-adic étale Chern class of a representation $\rho : G \to \mathrm{GL}_N(R)$. -/
def etaleChernRep (U : UniversalChernTower G R p i) (N : ℕ) (ρ : G →* GL (Fin N) R) :
    ProjectiveTateLimit.InverseLimitElement
      (CompletedChernLimit.etaleChernTargetTower U.cyclotomicTower i) :=
  U.etaleChernHom (repClass N ρ)

/-- **Stabilization Invariance and Whitney Direct-Sum Additivity of $c_{i, 1}$ in the Limit**. -/
theorem etaleChernRep_stabilize_and_directSum (U : UniversalChernTower G R p i)
    {M N : ℕ} (k m : ℕ) (ρ ρ₂ : G →* GL (Fin N) R) (ρ₁ : G →* GL (Fin M) R)
    (P : GL (Fin N) R) (x : StabilizedRepKGroup G R) :
    U.etaleChernRep N 1 = 0 ∧
      U.etaleChernRep (N + k) (UniversalLinearChern.stabilizeRepIter N k ρ) =
        U.etaleChernRep N ρ ∧
      U.etaleChernRep (M + N) (UniversalLinearChern.directSumRep ρ₁ ρ₂) =
        U.etaleChernRep M ρ₁ + U.etaleChernRep N ρ₂ ∧
      U.etaleChernRep N (UniversalLinearChern.conjRep P ρ) = U.etaleChernRep N ρ ∧
      ProjectiveTateLimit.evalLevel
        (CompletedChernLimit.etaleChernTargetTower U.cyclotomicTower i) m (U.etaleChernHom x) =
        U.levelEtaleChernHom m x := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · rw [etaleChernRep, repClass_one, map_zero]
  · rw [etaleChernRep, repClass_stabilizeRepIter, etaleChernRep]
  · rw [etaleChernRep, repClass_directSumRep, map_add, etaleChernRep, etaleChernRep]
  · rw [etaleChernRep, repClass_conjRep, etaleChernRep]

/-- Upper-triangular coboundary gauge twists at every finite level leave the assembled $p$-adic
étale Chern homomorphism identically unchanged. -/
theorem ofEquivariantCocycleTower_gaugeTwistUpper
    (χ : ModPrimeTate.CyclotomicTowerCharacter G p)
    (C : ∀ m : ℕ, UniversalLinearChern.EquivariantChernCocycle G R p m i)
    (hχ : ∀ m : ℕ, (C m).cyclotomic = χ.charMod m)
    (hred : ∀ {m m' : ℕ} (hle : m ≤ m') (N : ℕ) (ρ : G →* GL (Fin N) R) (g : G),
      ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m)) ((C m').cocycle N ρ g) =
        (C m).cocycle N ρ g)
    (g₀ : G) (ℓ : ∀ m : ℕ, R →+ ZMod (p ^ m))
    (hℓ : ∀ {m m' : ℕ} (hle : m ≤ m') (r : R),
      ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m)) (ℓ m' r) = ℓ m r) :
    (ofEquivariantCocycleTower χ (fun m => (C m).gaugeTwistUpper g₀ (ℓ m)) (fun m => hχ m)
        (fun {m m'} hle N ρ g => by
          have hpow : ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m))
              ((((C m').cyclotomic g ^ i : _) : ZMod (p ^ m'))) =
              (((C m).cyclotomic g ^ i : _) : ZMod (p ^ m)) := by
            rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hχ m', hχ m,
              χ.castHom_coe_charMod_pow hle i g]
          change ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m))
              ((C m').cocycle N ρ g + UniversalLinearChern.twistedCoboundary (C m').cyclotomic i
                (ℓ m' (UniversalLinearChern.upperEntrySum (ρ g₀).val)) g) =
            (C m).cocycle N ρ g + UniversalLinearChern.twistedCoboundary (C m).cyclotomic i
              (ℓ m (UniversalLinearChern.upperEntrySum (ρ g₀).val)) g
          rw [map_add, hred hle N ρ g, UniversalLinearChern.twistedCoboundary_apply,
            UniversalLinearChern.twistedCoboundary_apply, map_mul, map_sub, map_one,
            hℓ hle, hpow])).etaleChernHom =
      (ofEquivariantCocycleTower χ C hχ hred).etaleChernHom := by
  refine liftStabilizedRepKGroup_unique fun N ρ =>
    ProjectiveTateLimit.InverseLimitElement.ext fun m => ?_
  change (ofEquivariantCocycleTower χ (fun m => (C m).gaugeTwistUpper g₀ (ℓ m))
      (fun m => hχ m) _).levelEtaleChernHom m (repClass N ρ) =
    (ofEquivariantCocycleTower χ C hχ hred).levelEtaleChernHom m (repClass N ρ)
  rw [levelEtaleChernHom_repClass, levelEtaleChernHom_repClass]
  dsimp only [ofEquivariantCocycleTower, classMod, stableClassInModPrimeTateH1]
  rw [UniversalLinearChern.EquivariantChernCocycle.gaugeTwistUpper_toStable]
  rfl

/-- Assembled $\mathbb{Z}_p$-completed étale Chern map on
$\mathbb{Z}_p \otimes_{\mathbb{Z}} \mathcal{K}_{\mathrm{GL}}(G, R)$. -/
def completedEtaleChernMap [Fact p.Prime] (U : UniversalChernTower G R p i) :
    TensorProduct ℤ ℤ_[p] (StabilizedRepKGroup G R) →ₗ[ℤ_[p]]
      ProjectiveTateLimit.InverseLimitElement
        (CompletedChernLimit.etaleChernTargetTower U.cyclotomicTower i) :=
  CompletedChernLimit.completedEtaleMapOfHom (p := p) U.etaleChernHom

@[scoped simp]
theorem completedEtaleChernMap_one_tmul [Fact p.Prime] (U : UniversalChernTower G R p i)
    (x : StabilizedRepKGroup G R) :
    U.completedEtaleChernMap ((1 : ℤ_[p]) ⊗ₜ[ℤ] x) = U.etaleChernHom x :=
  CompletedChernLimit.completedEtaleMapOfHom_one_tmul U.etaleChernHom x

/-- Ring pullback naturality of `etaleChernHom` along $\varphi : R \to+* S$. -/
theorem etaleChernHom_comapRing {S : Type w} [CommRing S] (U : UniversalChernTower G S p i)
    (φ : R →+* S) :
    (U.comapRing φ).etaleChernHom =
      U.etaleChernHom.comp (mapStabilizedRepKGroup φ (MonoidHom.id G)) :=
  liftStabilizedRepKGroup_unique fun N ρ =>
    ProjectiveTateLimit.InverseLimitElement.ext fun m => by
      change (U.comapRing φ).levelEtaleChernHom m (repClass N ρ) =
        U.levelEtaleChernHom m (mapStabilizedRepKGroup φ (MonoidHom.id G) (repClass N ρ))
      rw [mapStabilizedRepKGroup_repClass, levelEtaleChernHom_repClass,
        levelEtaleChernHom_repClass]
      rfl

/-- Ring pullback naturality of `completedEtaleChernMap` along $\varphi : R \to+* S$. -/
theorem completedEtaleChernMap_comapRing {S : Type w} [CommRing S] [Fact p.Prime]
    (U : UniversalChernTower G S p i) (φ : R →+* S) :
    (U.comapRing φ).completedEtaleChernMap =
      U.completedEtaleChernMap.comp
        (TensorProduct.AlgebraTensorModule.map LinearMap.id
          (mapStabilizedRepKGroup φ (MonoidHom.id G)).toIntLinearMap) := by
  symm
  refine CompletedChernLimit.completedEtaleMapOfHom_unique (p := p) _ fun x => ?_
  change U.completedEtaleChernMap
      ((1 : ℤ_[p]) ⊗ₜ[ℤ] mapStabilizedRepKGroup φ (MonoidHom.id G) x) =
    (U.comapRing φ).etaleChernHom x
  rw [completedEtaleChernMap_one_tmul, etaleChernHom_comapRing]
  rfl

/-- Full ring and étale fundamental group pullback naturality of `etaleChernHom`. -/
theorem etaleChernHom_pullback_naturality {G₁ H₁ R₁ S₁ : Type*}
    [Group G₁] [Group H₁] [CommRing R₁] [CommRing S₁] [Fact p.Prime]
    (U_G : UniversalChernTower G₁ R₁ p i) (U_H : UniversalChernTower H₁ S₁ p i)
    (φ : R₁ →+* S₁) (ψ : H₁ →* G₁)
    (hχ : U_H.cyclotomicTower = U_G.cyclotomicTower.comap ψ)
    (hlevel : ∀ (m N : ℕ) (ρ : G₁ →* GL (Fin N) R₁),
      (CompletedChernLimit.castTargetLimitEquiv hχ i
        (U_H.etaleChernRep N (mapRep φ (ρ.comp ψ)))).val m =
        ModPrimeTate.restrictH1 U_G.cyclotomicTower m i ψ (U_G.classMod m N ρ)) :
    (CompletedChernLimit.castTargetLimitEquiv hχ i).toAddMonoidHom.comp
        (U_H.etaleChernHom.comp (mapStabilizedRepKGroup φ ψ)) =
      (CompletedChernLimit.restrictInverseLimitH1 U_G.cyclotomicTower i ψ).toAddMonoidHom.comp
        U_G.etaleChernHom :=
  liftStabilizedRepKGroup_unique fun N ρ =>
    ProjectiveTateLimit.InverseLimitElement.ext fun m => by
      change (CompletedChernLimit.castTargetLimitEquiv hχ i
          (U_H.etaleChernHom (mapStabilizedRepKGroup φ ψ (repClass N ρ)))).val m =
        (CompletedChernLimit.restrictInverseLimitH1 U_G.cyclotomicTower i ψ
          (U_G.etaleChernHom (repClass N ρ))).val m
      rw [mapStabilizedRepKGroup_repClass, CompletedChernLimit.restrictInverseLimitH1_val,
        etaleChernHom_val, levelEtaleChernHom_repClass]
      exact hlevel m N ρ

/-- Full ring and étale fundamental group pullback naturality of `completedEtaleChernMap`. -/
theorem completedEtaleChernMap_pullback_naturality {G₁ H₁ R₁ S₁ : Type*}
    [Group G₁] [Group H₁] [CommRing R₁] [CommRing S₁] [Fact p.Prime]
    (U_G : UniversalChernTower G₁ R₁ p i) (U_H : UniversalChernTower H₁ S₁ p i)
    (φ : R₁ →+* S₁) (ψ : H₁ →* G₁)
    (hχ : U_H.cyclotomicTower = U_G.cyclotomicTower.comap ψ)
    (hlevel : ∀ (m N : ℕ) (ρ : G₁ →* GL (Fin N) R₁),
      (CompletedChernLimit.castTargetLimitEquiv hχ i
        (U_H.etaleChernRep N (mapRep φ (ρ.comp ψ)))).val m =
        ModPrimeTate.restrictH1 U_G.cyclotomicTower m i ψ (U_G.classMod m N ρ)) :
    (CompletedChernLimit.castTargetLimitEquiv hχ i).toLinearMap.comp
        (U_H.completedEtaleChernMap.comp
          (TensorProduct.AlgebraTensorModule.map LinearMap.id
            (mapStabilizedRepKGroup φ ψ).toIntLinearMap)) =
      (CompletedChernLimit.restrictInverseLimitH1 U_G.cyclotomicTower i ψ).comp
        U_G.completedEtaleChernMap := by
  refine TensorProduct.AlgebraTensorModule.ext fun z x => ?_
  have hz : z ⊗ₜ[ℤ] x = z • ((1 : ℤ_[p]) ⊗ₜ[ℤ] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hz, LinearMap.map_smul, LinearMap.map_smul]
  congr 1
  have hx := DFunLike.congr_fun (etaleChernHom_pullback_naturality U_G U_H φ ψ hχ hlevel) x
  change CompletedChernLimit.castTargetLimitEquiv hχ i
      (U_H.completedEtaleChernMap ((1 : ℤ_[p]) ⊗ₜ[ℤ] mapStabilizedRepKGroup φ ψ x)) =
    CompletedChernLimit.restrictInverseLimitH1 U_G.cyclotomicTower i ψ
      (U_G.completedEtaleChernMap ((1 : ℤ_[p]) ⊗ₜ[ℤ] x))
  rw [completedEtaleChernMap_one_tmul, completedEtaleChernMap_one_tmul]
  exact hx

/-- Integral $p$-adic étale Chern character induced on `StabilizedRepKGroup G R` whenever
$i \le p$. -/
def toEtaleChernCharacter [Fact p.Prime] (U : UniversalChernTower G R p i) (hle : i ≤ p) :
    CompletedChernLimit.EtaleChernCharacter (StabilizedRepKGroup G R) U.cyclotomicTower i :=
  CompletedChernLimit.etaleChernCharacterOfLePrime U.etaleChernHom hle

/-- **End-to-End Dwyer–Friedlander–Soulé Surjectivity and Borel Torsion-Kernel Synthesis**:
Given a Borel carrier homomorphism $\kappa : \mathbb{Z}^r \oplus T \to
\mathcal{K}_{\mathrm{GL}}(G, R)$ with torsion $T$ and a target basis $e_M \simeq \mathbb{Z}_p^d$,
mod-$p$ Chern detection surjectivity lifts to completed surjectivity, and when $r = d$ identifies
$\ker(c_{i, 1} \circ \kappa)$ with the torsion subgroup of $\mathbb{Z}^d \oplus T$. -/
theorem surjective_and_borel_isomorphism_via_carrier [Fact p.Prime]
    (U : UniversalChernTower G R p i) {r d : ℕ} {T : Type w} [AddCommGroup T]
    (htor : ∀ t : T, ∃ n : ℕ, 0 < n ∧ n • t = 0)
    (κ : ((Fin r → ℤ) × T) →+ StabilizedRepKGroup G R)
    (eM : ProjectiveTateLimit.InverseLimitElement
      (CompletedChernLimit.etaleChernTargetTower U.cyclotomicTower i) ≃ₗ[ℤ_[p]]
      (Fin d → ℤ_[p])) :
    let c := U.etaleChernHom.comp κ
    let c₀ := c.comp (AddMonoidHom.inl (Fin r → ℤ) T)
    let Φ₀ := (CompletedChernLimit.chernLevelTowerOfEtaleHom c₀ eM).completedLinearMap
    (Function.Surjective (CompletedChernLimit.completedEtaleMapOfHom (p := p) c) ↔
        Function.Surjective (SouleChernTower.modPLinearMap Φ₀)) ∧
      (∀ t : T, c (0, t) = 0) ∧
      (r = d →
        Function.Surjective (SouleChernTower.modPLinearMap Φ₀) →
          ∀ x : (Fin r → ℤ) × T, x ∈ c.ker ↔ ∃ n : ℕ, 0 < n ∧ n • x = 0) := by
  intro c c₀ Φ₀
  refine ⟨(CompletedChernLimit.dwyerFriedlanderSoule_surjectivity_lifting htor c eM).1,
    CompletedChernLimit.etaleHom_torsion_eq_zero htor c eM, fun hrd hmod => ?_⟩
  subst hrd
  exact (CompletedChernLimit.borel_equalRank_isomorphism_and_torsion_kernel htor c eM hmod).2.2

/-- **Adams $\psi^k$-Eigenspace Filtering and Small-Weight Integral Surjectivity on
`UniversalChernTower`**. -/
theorem adams_annihilation_and_smallWeight_surjectivity [Fact p.Prime]
    (U : UniversalChernTower G R p i) {k w : ℕ}
    (psi : StabilizedRepKGroup G R →+ StabilizedRepKGroup G R)
    (hpsi : ∀ x, U.etaleChernHom (psi x) = ((k : ℤ_[p]) ^ i) • U.etaleChernHom x)
    {x : StabilizedRepKGroup G R} (hx : x ∈ SouleChernTower.adamsWeightSubgroup psi k w)
    (hunit : IsUnit ((k : ℤ_[p]) ^ i - (k : ℤ_[p]) ^ w)) :
    U.etaleChernHom x = 0 :=
  (CompletedChernLimit.etaleChern_adams_annihilation psi U.etaleChernHom hpsi hx).1 hunit

end CoreAndSynthesis
end UniversalChernTower
open scoped UniversalChernTower

/-- Level-$m$ `LodayTwistPairing.TateTwistCharacter` induced by a `CyclotomicTowerCharacter`. -/
def tateCharacterOfTower {G : Type*} [Group G] {p : ℕ}
    (χ : ModPrimeTate.CyclotomicTowerCharacter G p) (m : ℕ) :
    LodayTwistPairing.TateTwistCharacter G (ZMod (p ^ m)) :=
  ⟨χ.charMod m⟩

private lemma tateAct_eq_lodayTwistAct {G : Type*} [Group G] {p : ℕ}
    (χ : ModPrimeTate.CyclotomicTowerCharacter G p) (m i : ℕ) (g : G) (x : ZMod (p ^ m)) :
    ModPrimeTate.tateAct χ m i g x =
      LodayTwistPairing.twistAct (tateCharacterOfTower χ m) (i : ℤ) g x := by
  change ((χ.charMod m g : ZMod (p ^ m)) ^ i) * x =
    (((χ.charMod m g ^ (i : ℤ) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) * x
  rw [zpow_natCast, Units.val_pow_eq_pow_val]

/-- Canonical `ZMod (p ^ m)`-linear equivalence between `ModPrimeTate.ModPrimeTateH1 χ m i` and
`LodayTwistPairing.TwistH1 (tateCharacterOfTower χ m) (i : ℤ)`. -/
def modPrimeTateH1EquivTwistH1 {G : Type*} [Group G] {p : ℕ}
    (χ : ModPrimeTate.CyclotomicTowerCharacter G p) (m i : ℕ) :
    ModPrimeTate.ModPrimeTateH1 χ m i ≃ₗ[ZMod (p ^ m)]
      LodayTwistPairing.TwistH1 (tateCharacterOfTower χ m) (i : ℤ) :=
  Submodule.Quotient.equiv
    (ModPrimeTate.TwistedCoboundaryInCocycle χ m i)
    (LodayTwistPairing.twistOneCoboundarySubmodule (tateCharacterOfTower χ m) (i : ℤ))
    { toFun := fun f => ⟨f.1, fun g₁ g₂ => by rw [f.2 g₁ g₂, tateAct_eq_lodayTwistAct]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨f.1, fun g₁ g₂ => by rw [f.2 g₁ g₂, ← tateAct_eq_lodayTwistAct]⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
    (by
      ext c
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨f₀, hf₀, rfl⟩
        obtain ⟨a, ha⟩ := ModPrimeTate.mem_twistedCoboundaryInCocycle.mp hf₀
        refine ⟨a, Subtype.ext (funext fun g => ?_)⟩
        change LodayTwistPairing.twistAct (tateCharacterOfTower χ m) (i : ℤ) g a - a = f₀.1 g
        rw [ha g, tateAct_eq_lodayTwistAct]
      · rintro ⟨a, ha⟩
        refine ⟨⟨c.1, fun g₁ g₂ => by rw [c.2 g₁ g₂, ← tateAct_eq_lodayTwistAct]⟩,
          ModPrimeTate.mem_twistedCoboundaryInCocycle.mpr ⟨a, fun g => ?_⟩, Subtype.ext rfl⟩
        have hg := congrFun (congrArg Subtype.val ha.symm) g
        change c.1 g = ModPrimeTate.tateAct χ m i g a - a
        rw [hg, tateAct_eq_lodayTwistAct]
        rfl)

namespace UniversalChernTower

/-- **Soulé–Dwyer–Friedlander Cup-Transfer Projection and Prime-to-$p$ Galois Descent for
Finite-Level Étale Chern Classes**: Level-$m$ universal Chern classes satisfy Frobenius reciprocity
with Loday cup products and descend uniquely from normal subgroups of prime-to-$p$ index. -/
theorem cup_projection_and_galois_descent {G R : Type*} [Group G] [CommRing R] {p i : ℕ}
    (U : UniversalChernTower G R p i) (H : Subgroup G) (m : ℕ) (x : StabilizedRepKGroup G R) :
    (∀ {ι : Type*} [Fintype ι] (T : LodayTwistPairing.CosetTransversal G H ι) (j : ℤ)
        (y : LodayTwistPairing.TwistH1
          ((tateCharacterOfTower U.cyclotomicTower m).restrict H) j),
      TransferCupFormula.corH2 (tateCharacterOfTower U.cyclotomicTower m) T ((i : ℤ) + j)
          (LodayTwistPairing.cupH1H1 ((tateCharacterOfTower U.cyclotomicTower m).restrict H)
            (i : ℤ) j
            (LodayTwistPairing.resH1 (tateCharacterOfTower U.cyclotomicTower m) H (i : ℤ)
              (modPrimeTateH1EquivTwistH1 U.cyclotomicTower m i (U.levelEtaleChernHom m x))) y) =
        LodayTwistPairing.cupH1H1 (tateCharacterOfTower U.cyclotomicTower m) (i : ℤ) j
          (modPrimeTateH1EquivTwistH1 U.cyclotomicTower m i (U.levelEtaleChernHom m x))
          (LodayTwistPairing.corH1 (tateCharacterOfTower U.cyclotomicTower m) T j y)) ∧
      (∀ [H.Normal] [Fintype (G ⧸ H)] (hcop : Nat.Coprime (Fintype.card (G ⧸ H)) p),
        U.levelEtaleChernHom m x =
          (modPrimeTateH1EquivTwistH1 U.cyclotomicTower m i).symm
            ((TransferCupFormula.twistH1GaloisDescentEquiv
              (tateCharacterOfTower U.cyclotomicTower m) H (i : ℤ) hcop).symm
              ⟨LodayTwistPairing.resH1 (tateCharacterOfTower U.cyclotomicTower m) H (i : ℤ)
                (modPrimeTateH1EquivTwistH1 U.cyclotomicTower m i (U.levelEtaleChernHom m x)),
                fun g => TransferCupFormula.conjActH1_resH1_eq _ H (i : ℤ) g _⟩)) := by
  refine ⟨fun T j y => TransferCupFormula.corH2_cupH1H1_resH1_left _ T (i : ℤ) j _ y,
    fun hcop => ?_⟩
  set z := modPrimeTateH1EquivTwistH1 U.cyclotomicTower m i (U.levelEtaleChernHom m x)
  have hsub :
      (⟨LodayTwistPairing.resH1 (tateCharacterOfTower U.cyclotomicTower m) H (i : ℤ) z,
        fun g => TransferCupFormula.conjActH1_resH1_eq _ H (i : ℤ) g z⟩ :
          TransferCupFormula.galoisInvariantTwistH1
            (tateCharacterOfTower U.cyclotomicTower m) H (i : ℤ)) =
        TransferCupFormula.twistH1GaloisDescentEquiv
          (tateCharacterOfTower U.cyclotomicTower m) H (i : ℤ) hcop z :=
    Subtype.ext (TransferCupFormula.twistH1GaloisDescentEquiv_coe _ H (i : ℤ) hcop z).symm
  rw [hsub, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- **Dwyer–Friedlander–Soulé Restriction–Corestriction Transfer and Prime-to-$p$ Splitting on
Assembled Étale Chern Maps and Characters**: A `TransferChernHom` across stabilized representation
$K$-groups intertwines both $c_{i, 1}$ and $\mathrm{ch}_{i, 1}$ ($i \le p$) with $p$-adic
restriction and corestriction, and splits $c_{i, 1}$ whenever $\gcd(\mathrm{deg}, p) = 1$. -/
theorem transfer_and_primeToP_splitting {G_F R_F G_E R_E : Type*}
    [Group G_F] [CommRing R_F] [Group G_E] [CommRing R_E] {p i d deg : ℕ} [Fact p.Prime]
    (U_F : UniversalChernTower G_F R_F p i) (U_E : UniversalChernTower G_E R_E p i)
    (eF : ProjectiveTateLimit.InverseLimitElement
      (CompletedChernLimit.etaleChernTargetTower U_F.cyclotomicTower i) ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p]))
    (eE : ProjectiveTateLimit.InverseLimitElement
      (CompletedChernLimit.etaleChernTargetTower U_E.cyclotomicTower i) ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p]))
    (M : ChernTransferProduct.TransferChernHom
      (StabilizedRepKGroup G_F R_F) (StabilizedRepKGroup G_E R_E) p d deg)
    (hF : M.baseTower = CompletedChernLimit.chernLevelTowerOfEtaleHom U_F.etaleChernHom eF)
    (hE : M.extTower = CompletedChernLimit.chernLevelTowerOfEtaleHom U_E.etaleChernHom eE) :
    (∀ x : StabilizedRepKGroup G_F R_F,
        eE (U_E.etaleChernHom (M.resAlg x)) = M.completedResMap (eF (U_F.etaleChernHom x))) ∧
      (∀ y : StabilizedRepKGroup G_E R_E,
        eF (U_F.etaleChernHom (M.normAlg y)) = M.completedCorMap (eE (U_E.etaleChernHom y))) ∧
      (∀ (hle : i ≤ p) (x : StabilizedRepKGroup G_F R_F),
        eE ((U_E.toEtaleChernCharacter hle).charHom (M.resAlg x)) =
          M.completedResMap (eF ((U_F.toEtaleChernCharacter hle).charHom x))) ∧
      (∀ (hle : i ≤ p) (y : StabilizedRepKGroup G_E R_E),
        eF ((U_F.toEtaleChernCharacter hle).charHom (M.normAlg y)) =
          M.completedCorMap (eE ((U_E.toEtaleChernCharacter hle).charHom y))) ∧
      (∀ (hcop : Nat.Coprime deg p) (x : StabilizedRepKGroup G_F R_F),
        U_F.etaleChernHom x =
          eF.symm (M.normalizedCompletedCorMap hcop (eE (U_E.etaleChernHom (M.resAlg x))))) := by
  have hcompF : M.baseTower.completedChernMap = eF.toAddMonoidHom.comp U_F.etaleChernHom := by
    rw [hF]
    exact (SouleChernTower.chernTowerEquivPadicHom _ p d).apply_symm_apply _
  have hcompE : M.extTower.completedChernMap = eE.toAddMonoidHom.comp U_E.etaleChernHom := by
    rw [hE]
    exact (SouleChernTower.chernTowerEquivPadicHom _ p d).apply_symm_apply _
  have hres : ∀ x : StabilizedRepKGroup G_F R_F,
      eE (U_E.etaleChernHom (M.resAlg x)) = M.completedResMap (eF (U_F.etaleChernHom x)) := by
    intro x
    have h1 := M.completedChernMap_resAlg x
    rwa [hcompE, hcompF] at h1
  have hcor : ∀ y : StabilizedRepKGroup G_E R_E,
      eF (U_F.etaleChernHom (M.normAlg y)) = M.completedCorMap (eE (U_E.etaleChernHom y)) := by
    intro y
    have h1 := M.completedChernMap_normAlg y
    rwa [hcompF, hcompE] at h1
  refine ⟨hres, hcor, fun hle x => ?_, fun hle y => ?_, fun hcop x => ?_⟩
  · exact M.chernCharMap_resAlg ((U_F.toEtaleChernCharacter hle).toIntegralChernCharacter eF)
      ((U_E.toEtaleChernCharacter hle).toIntegralChernCharacter eE) hF.symm hE.symm x
  · exact M.chernCharMap_normAlg ((U_F.toEtaleChernCharacter hle).toIntegralChernCharacter eF)
      ((U_E.toEtaleChernCharacter hle).toIntegralChernCharacter eE) hF.symm hE.symm y
  · rw [hres x, (M.normalizedCompletedCorMap_splitting hcop).1, LinearEquiv.symm_apply_apply]

end UniversalChernTower

end UniversalChernTower

/-! ### Section 3: Concrete $\mathrm{GL}_2$ / $\mathrm{GL}_3$ Producers and Sharpness -/

section ConcreteProducersAndSharpness

/-- $p$-Adic integer valuation $v_p(u) \in \mathbb{Z}_p$ of $u \in \mathbb{Q}^\times$. -/
def padicRatValuation (p : ℕ) [Fact p.Prime] (u : ℚˣ) : ℤ_[p] :=
  (padicValRat p (u : ℚ) : ℤ_[p])

@[scoped simp]
theorem padicRatValuation_one (p : ℕ) [Fact p.Prime] : padicRatValuation p 1 = 0 := by
  simp [padicRatValuation]

theorem padicRatValuation_mul (p : ℕ) [Fact p.Prime] (u v : ℚˣ) :
    padicRatValuation p (u * v) = padicRatValuation p u + padicRatValuation p v := by
  dsimp only [padicRatValuation]
  rw [Units.val_mul, padicValRat.mul u.ne_zero v.ne_zero, Int.cast_add]

/-- Universal mod-$p^m$ Chern tower over $\mathbb{Q}$ constructed from $p$-adic determinant
valuation at $g_0 \in G$ and a $p$-adic twisted $1$-cocycle $\omega \in Z^1(G, \mathbb{Z}_p(i))$. -/
def kummerDetUniversalChernTower (p : ℕ) [Fact p.Prime] {G : Type u} [Group G] {i : ℕ}
    (χ_p : G →* ℤ_[p]ˣ) (ω : ProjectiveTateLimit.PadicTwistedCocycle χ_p i) (g₀ : G) :
    UniversalChernTower G ℚ p i :=
  UniversalChernTower.ofEquivariantCocycleTower (CompletedChernLimit.cyclotomicTowerOfPadic χ_p)
    (fun m =>
      { cyclotomic := (CompletedChernLimit.cyclotomicTowerOfPadic χ_p).charMod m
        cocycle := fun _ ρ =>
          ⟨fun g =>
              PadicInt.toZModPow m (padicRatValuation p (Matrix.GeneralLinearGroup.det (ρ g₀))) *
                PadicInt.toZModPow m (ω.toFun g),
            fun g h => by
              have hω := congrArg (PadicInt.toZModPow m) (ω.map_mul_twisted g h)
              have hact : PadicInt.toZModPow m (ProjectiveTateLimit.padicTateAct χ_p i g
                  (ω.toFun h)) =
                  (((CompletedChernLimit.cyclotomicTowerOfPadic χ_p).charMod m g ^ i : _) :
                    ZMod (p ^ m)) * PadicInt.toZModPow m (ω.toFun h) := by
                rw [ProjectiveTateLimit.toZModPow_padicTateAct, Units.val_pow_eq_pow_val]
                rfl
              rw [map_add, hact] at hω
              rw [hω, mul_add, mul_left_comm]⟩
        cocycle_trivial := fun _ => UniversalLinearChern.TwistedOneCocycle.ext fun _ => by
          simp [padicRatValuation_one]
        stabilize_invariant := fun N ρ => UniversalLinearChern.TwistedOneCocycle.ext fun g => by
          simp only [UniversalLinearChern.TwistedOneCocycle.mk_apply]
          change PadicInt.toZModPow m (padicRatValuation p (Matrix.GeneralLinearGroup.det
              (UniversalLinearChern.stabilizeGL N (ρ g₀)))) * PadicInt.toZModPow m (ω.toFun g) = _
          rw [UniversalLinearChern.det_stabilizeGL]
        directSum_additive := fun ρ₁ ρ₂ => UniversalLinearChern.TwistedOneCocycle.ext fun g => by
          simp only [UniversalLinearChern.TwistedOneCocycle.mk_apply,
            UniversalLinearChern.TwistedOneCocycle.add_apply]
          change PadicInt.toZModPow m (padicRatValuation p (Matrix.GeneralLinearGroup.det
              (UniversalLinearChern.blockDirectSumGL _ _ (ρ₁ g₀, ρ₂ g₀)))) *
            PadicInt.toZModPow m (ω.toFun g) = _
          rw [UniversalLinearChern.det_blockDirectSumGL, padicRatValuation_mul, map_add, add_mul]
        conj_coboundary := fun P ρ => ⟨0, UniversalLinearChern.TwistedOneCocycle.ext fun g => by
          have hdet : Matrix.GeneralLinearGroup.det (UniversalLinearChern.conjRep P ρ g₀) =
              Matrix.GeneralLinearGroup.det (ρ g₀) := by
            rw [UniversalLinearChern.conjRep_apply, map_mul, map_mul, map_inv,
              mul_right_comm, mul_inv_cancel, one_mul]
          rw [UniversalLinearChern.TwistedOneCocycle.sub_apply,
            UniversalLinearChern.twistedCoboundary_apply, mul_zero]
          dsimp only [UniversalLinearChern.TwistedOneCocycle.mk_apply]
          rw [hdet, sub_self]⟩ })
    (fun _ => rfl)
    (fun {m m'} hle _ ρ g => by
      simp only [UniversalLinearChern.TwistedOneCocycle.mk_apply, map_mul]
      have hc1 : ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m))
          (PadicInt.toZModPow m' (padicRatValuation p (Matrix.GeneralLinearGroup.det (ρ g₀)))) =
          PadicInt.toZModPow m (padicRatValuation p (Matrix.GeneralLinearGroup.det (ρ g₀))) := by
        rw [← RingHom.comp_apply, PadicInt.zmod_cast_comp_toZModPow m m' hle]
      have hc2 : ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ m))
          (PadicInt.toZModPow m' (ω.toFun g)) = PadicInt.toZModPow m (ω.toFun g) := by
        rw [← RingHom.comp_apply, PadicInt.zmod_cast_comp_toZModPow m m' hle]
      rw [hc1, hc2])

private lemma etaleChernRep_kummerDet_eq_padicComparison (p : ℕ) [Fact p.Prime]
    {G : Type u} [Group G] {i : ℕ} (χ_p : G →* ℤ_[p]ˣ)
    (ω : ProjectiveTateLimit.PadicTwistedCocycle χ_p i) (g₀ : G) (N : ℕ)
    (ρ : G →* GL (Fin N) ℚ) :
    (kummerDetUniversalChernTower p χ_p ω g₀).etaleChernRep N ρ =
      CompletedChernLimit.padicEtaleComparison χ_p i
        (padicRatValuation p (Matrix.GeneralLinearGroup.det (ρ g₀)) •
          ProjectiveTateLimit.mkPadicTateH1 χ_p i ω) :=
  ProjectiveTateLimit.InverseLimitElement.ext fun m => by
    rw [UniversalChernTower.etaleChernRep, UniversalChernTower.etaleChernHom_val,
      UniversalChernTower.levelEtaleChernHom_repClass, ← LinearMap.map_smul]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    refine congrArg _ (Subtype.ext (funext fun g => ?_))
    exact ((PadicInt.toZModPow m).map_mul _ _).symm

/-- Explicit non-diagonal $2 \times 2$ shear matrix $\begin{psmallmatrix} 3 & 1 \\ 0 & 1
\end{psmallmatrix} \in \mathrm{GL}_2(\mathbb{Q})$. -/
def ratShearMatrixGL2 : GL (Fin 2) ℚ where
  val := Matrix.of ![![3, 1], ![0, 1]]
  inv := Matrix.of ![![1 / 3, -(1 / 3)], ![0, 1]]
  val_inv := Matrix.ext fun i j => by
    fin_cases i
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := Matrix.ext fun i j => by
    fin_cases i
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit $3 \times 3$ upper-triangular matrix $\begin{psmallmatrix} 5 & 1 & 0 \\ 0 & 1 & 1 \\
0 & 0 & 5 \end{psmallmatrix} \in \mathrm{GL}_3(\mathbb{Q})$ of determinant $25$. -/
def ratUpperTriMatrixGL3 : GL (Fin 3) ℚ where
  val := Matrix.of ![![5, 1, 0], ![0, 1, 1], ![0, 0, 5]]
  inv := Matrix.of ![![1 / 5, -(1 / 5), 1 / 25], ![0, 1, -(1 / 5)], ![0, 0, 1 / 5]]
  val_inv := Matrix.ext fun i j => by
    fin_cases i
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := Matrix.ext fun i j => by
    fin_cases i
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases j
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]
      · norm_num [Matrix.mul_apply, Fin.sum_univ_three]

/-- Concrete $\mathrm{GL}_2(\mathbb{Q})$ shear representation of `Multiplicative ℤ`. -/
def ratShearRepGL2 : Multiplicative ℤ →* GL (Fin 2) ℚ :=
  UniversalLinearChern.zpowHom ratShearMatrixGL2

/-- Concrete $\mathrm{GL}_3(\mathbb{Q})$ upper-triangular representation of `Multiplicative ℤ`. -/
def ratUpperTriRepGL3 : Multiplicative ℤ →* GL (Fin 3) ℚ :=
  UniversalLinearChern.zpowHom ratUpperTriMatrixGL3

/-- Sign character $n \mapsto (-1)^n \in \mathbb{Z}_p^\times$ on `Multiplicative ℤ`. -/
def padicSignIntChar (p : ℕ) [Fact p.Prime] : Multiplicative ℤ →* ℤ_[p]ˣ :=
  UniversalLinearChern.zpowHom (-1 : ℤ_[p]ˣ)

private lemma padicSignIntChar_sq {p : ℕ} [Fact p.Prime] (g : Multiplicative ℤ) :
    ((padicSignIntChar p g : ℤ_[p]) ^ 2) = 1 := by
  have hu : (padicSignIntChar p g) ^ 2 = 1 := by
    change ((-1 : ℤ_[p]ˣ) ^ Multiplicative.toAdd g) ^ (2 : ℕ) = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, neg_one_sq, one_zpow]
  rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]

/-- Additive weight-$2$ sign-twisted $p$-adic $1$-cocycle on `Multiplicative ℤ`. -/
def padicSignWeightTwoCocycle (p : ℕ) [Fact p.Prime] :
    ProjectiveTateLimit.PadicTwistedCocycle (padicSignIntChar p) 2 where
  toFun g := ((Multiplicative.toAdd g : ℤ) : ℤ_[p])
  map_mul_twisted g h := by
    change ((Multiplicative.toAdd g + Multiplicative.toAdd h : ℤ) : ℤ_[p]) =
      ((Multiplicative.toAdd g : ℤ) : ℤ_[p]) +
        ((padicSignIntChar p g : ℤ_[p]) ^ 2) * ((Multiplicative.toAdd h : ℤ) : ℤ_[p])
    rw [padicSignIntChar_sq, one_mul, Int.cast_add]

/-- Dihedral reflection character on $\mathbb{Z} \times D_\infty$ into $\mathbb{Z}_p^\times$. -/
def prodDihedralSignChar (p : ℕ) [Fact p.Prime] :
    (Multiplicative ℤ × DihedralGroup 0) →* ℤ_[p]ˣ :=
  (ProjectiveTateLimit.dihedralSignChar p).comp (MonoidHom.snd _ _)

/-- Dihedral weight-$3$ translation $p$-adic $1$-cocycle on $\mathbb{Z} \times D_\infty$. -/
def prodDihedralWeightThreeCocycle (p : ℕ) [Fact p.Prime] :
    ProjectiveTateLimit.PadicTwistedCocycle (prodDihedralSignChar p) 3 where
  toFun gd := (CompletedChernLimit.dihedralWeightThreePadicCocycle p).toFun gd.2
  map_mul_twisted gd₁ gd₂ :=
    (CompletedChernLimit.dihedralWeightThreePadicCocycle p).map_mul_twisted gd₁.2 gd₂.2

/-- First concrete `0`-axiom `UniversalChernTower` ground producer ($p = 3$, weight $i = 2$). -/
def ratShearUniversalChernThree : UniversalChernTower (Multiplicative ℤ) ℚ 3 2 :=
  kummerDetUniversalChernTower 3 (padicSignIntChar 3) (padicSignWeightTwoCocycle 3)
    (Multiplicative.ofAdd 1)

/-- Second concrete `0`-axiom `UniversalChernTower` ground producer ($p = 5$, weight $i = 2$). -/
def ratUpperTriUniversalChernFive : UniversalChernTower (Multiplicative ℤ) ℚ 5 2 :=
  @kummerDetUniversalChernTower 5 SouleChernTower.fact_prime_five _ _ 2
    (@padicSignIntChar 5 SouleChernTower.fact_prime_five)
    (@padicSignWeightTwoCocycle 5 SouleChernTower.fact_prime_five) (Multiplicative.ofAdd 1)

/-- Third concrete `0`-axiom `UniversalChernTower` ground producer ($p = 3$, weight $i = 3$). -/
def regularDihedralUniversalChernThree :
    UniversalChernTower (Multiplicative ℤ × DihedralGroup 0) ℚ 3 3 :=
  kummerDetUniversalChernTower 3 (prodDihedralSignChar 3) (prodDihedralWeightThreeCocycle 3)
    (Multiplicative.ofAdd 1, 1)

/-- Fourth concrete `0`-axiom `UniversalChernTower` ground producer ($p = 5$, weight $i = 3$). -/
def regularDihedralUniversalChernFive :
    UniversalChernTower (Multiplicative ℤ × DihedralGroup 0) ℚ 5 3 :=
  @kummerDetUniversalChernTower 5 SouleChernTower.fact_prime_five _ _ 3
    (@prodDihedralSignChar 5 SouleChernTower.fact_prime_five)
    (@prodDihedralWeightThreeCocycle 5 SouleChernTower.fact_prime_five)
    (Multiplicative.ofAdd 1, 1)

/-- First concrete `EtaleChernCharacter` on `StabilizedRepKGroup` ($p = 3, i = 2$). -/
def ratShearEtaleChernCharThree :
    CompletedChernLimit.EtaleChernCharacter (StabilizedRepKGroup (Multiplicative ℤ) ℚ)
      ratShearUniversalChernThree.cyclotomicTower 2 :=
  ratShearUniversalChernThree.toEtaleChernCharacter (by decide)

/-- Second concrete `EtaleChernCharacter` on `StabilizedRepKGroup` ($p = 5, i = 2$). -/
def ratUpperTriEtaleChernCharFive :
    @CompletedChernLimit.EtaleChernCharacter (StabilizedRepKGroup (Multiplicative ℤ) ℚ) _ _ _ 5
      SouleChernTower.fact_prime_five ratUpperTriUniversalChernFive.cyclotomicTower 2 :=
  @UniversalChernTower.toEtaleChernCharacter _ _ _ _ 5 2 SouleChernTower.fact_prime_five
    ratUpperTriUniversalChernFive (by decide)

/-- Third concrete `EtaleChernCharacter` on `StabilizedRepKGroup` ($p = 3, i = 3$). -/
def regularDihedralEtaleChernCharThree :
    CompletedChernLimit.EtaleChernCharacter
      (StabilizedRepKGroup (Multiplicative ℤ × DihedralGroup 0) ℚ)
      regularDihedralUniversalChernThree.cyclotomicTower 3 :=
  regularDihedralUniversalChernThree.toEtaleChernCharacter (by decide)

/-- Fourth concrete `EtaleChernCharacter` on `StabilizedRepKGroup` ($p = 5, i = 3$). -/
def regularDihedralEtaleChernCharFive :
    @CompletedChernLimit.EtaleChernCharacter
      (StabilizedRepKGroup (Multiplicative ℤ × DihedralGroup 0) ℚ) _ _ _ 5
      SouleChernTower.fact_prime_five regularDihedralUniversalChernFive.cyclotomicTower 3 :=
  @UniversalChernTower.toEtaleChernCharacter _ _ _ _ 5 3 SouleChernTower.fact_prime_five
    regularDihedralUniversalChernFive (by decide)

private lemma padicRatValuation_det_shearGL2 :
    padicRatValuation 3 (Matrix.GeneralLinearGroup.det ratShearMatrixGL2) = 1 := by
  have hdet : (Matrix.GeneralLinearGroup.det ratShearMatrixGL2 : ℚ) = (3 : ℕ) := by
    change (Matrix.of ![![(3 : ℚ), 1], ![0, 1]]).det = 3
    rw [Matrix.det_fin_two_of]
    norm_num
  dsimp only [padicRatValuation]
  rw [hdet, padicValRat.self (by decide), Int.cast_one]

private lemma padicRatValuation_det_upperTriGL3 :
    let h5 : Fact (Nat.Prime 5) := SouleChernTower.fact_prime_five
    @padicRatValuation 5 h5 (Matrix.GeneralLinearGroup.det ratUpperTriMatrixGL3) = 2 := by
  have h5 : Fact (Nat.Prime 5) := SouleChernTower.fact_prime_five
  have hdet : (Matrix.GeneralLinearGroup.det ratUpperTriMatrixGL3 : ℚ) = (5 : ℚ) ^ 2 := by
    change (Matrix.of ![![(5 : ℚ), 1, 0], ![0, 1, 1], ![0, 0, 5]]).det = 5 ^ 2
    rw [Matrix.det_fin_three]
    norm_num
  dsimp only [padicRatValuation]
  rw [hdet, padicValRat.pow, show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num,
    padicValRat.self (by decide)]
  norm_num

private lemma weightTwo_kummer_levelOne_ne_zero (p : ℕ) [Fact p.Prime] {N : ℕ}
    (ρ : Multiplicative ℤ →* GL (Fin N) ℚ)
    (hval : PadicInt.toZModPow 1
      (padicRatValuation p (Matrix.GeneralLinearGroup.det (ρ (Multiplicative.ofAdd 1)))) ≠ 0) :
    (kummerDetUniversalChernTower p (padicSignIntChar p) (padicSignWeightTwoCocycle p)
      (Multiplicative.ofAdd 1)).levelEtaleChernHom 1 (repClass N ρ) ≠ 0 := by
  intro hm1
  rw [UniversalChernTower.levelEtaleChernHom_repClass] at hm1
  change Submodule.Quotient.mk _ = 0 at hm1
  rw [Submodule.Quotient.mk_eq_zero, ModPrimeTate.mem_twistedCoboundaryInCocycle] at hm1
  rcases hm1 with ⟨a, ha⟩
  have hg1 := ha (Multiplicative.ofAdd 1)
  have hrhs : ModPrimeTate.tateAct
      (CompletedChernLimit.cyclotomicTowerOfPadic (padicSignIntChar p)) 1 2
      (Multiplicative.ofAdd 1) a - a = 0 := by
    change (PadicInt.toZModPow 1
      ((padicSignIntChar p (Multiplicative.ofAdd 1) : ℤ_[p]))) ^ 2 * a - a = 0
    rw [← map_pow, padicSignIntChar_sq, map_one, one_mul, sub_self]
  change PadicInt.toZModPow 1
      (padicRatValuation p (Matrix.GeneralLinearGroup.det (ρ (Multiplicative.ofAdd 1)))) *
    PadicInt.toZModPow 1 (1 : ℤ_[p]) =
    ModPrimeTate.tateAct (CompletedChernLimit.cyclotomicTowerOfPadic (padicSignIntChar p)) 1 2
      (Multiplicative.ofAdd 1) a - a at hg1
  rw [(PadicInt.toZModPow 1).map_one, mul_one, hrhs] at hg1
  exact hval hg1

private lemma weightTwo_kummer_etaleChernRep_ne_zero (p : ℕ) [Fact p.Prime] {N : ℕ}
    (ρ : Multiplicative ℤ →* GL (Fin N) ℚ)
    (hval : PadicInt.toZModPow 1
      (padicRatValuation p (Matrix.GeneralLinearGroup.det (ρ (Multiplicative.ofAdd 1)))) ≠ 0) :
    (kummerDetUniversalChernTower p (padicSignIntChar p) (padicSignWeightTwoCocycle p)
      (Multiplicative.ofAdd 1)).etaleChernRep N ρ ≠ 0 := by
  intro h0
  have hm1 := congrArg (ProjectiveTateLimit.evalLevel _ 1) h0
  rw [map_zero, ProjectiveTateLimit.evalLevel_apply, UniversalChernTower.etaleChernRep,
    UniversalChernTower.etaleChernHom_val] at hm1
  exact weightTwo_kummer_levelOne_ne_zero p ρ hval hm1

/-- Non-vanishing of the concrete weight-$2$ $\mathrm{GL}_2(\mathbb{Q})$ ($p = 3$) and
$\mathrm{GL}_3(\mathbb{Q})$ ($p = 5$) étale Chern classes, $K$-classes, and integral characters. -/
theorem concrete_weightTwo_gl2_gl3_etaleChern_nontrivial :
    let h5 : Fact (Nat.Prime 5) := SouleChernTower.fact_prime_five
    ratShearUniversalChernThree.etaleChernRep 2 ratShearRepGL2 ≠ 0 ∧
      ratUpperTriUniversalChernFive.etaleChernRep 3 ratUpperTriRepGL3 ≠ 0 ∧
      repClass 2 ratShearRepGL2 ≠ 0 ∧
      repClass 3 ratUpperTriRepGL3 ≠ 0 ∧
      ratShearEtaleChernCharThree.charHom (repClass 2 ratShearRepGL2) ≠ 0 ∧
      (@CompletedChernLimit.EtaleChernCharacter.charHom _ _ _ _ 5 h5 _ 2
        ratUpperTriEtaleChernCharFive) (repClass 3 ratUpperTriRepGL3) ≠ 0 := by
  have h1ne3 : (1 : ZMod (3 ^ 1)) ≠ 0 := by decide
  have h2ne5 : ((2 : ℕ) : ZMod (5 ^ 1)) ≠ 0 := by decide
  have h5 : Fact (Nat.Prime 5) := SouleChernTower.fact_prime_five
  have hne3 : ratShearUniversalChernThree.etaleChernRep 2 ratShearRepGL2 ≠ 0 :=
    weightTwo_kummer_etaleChernRep_ne_zero 3 ratShearRepGL2 (by
      rw [show ratShearRepGL2 (Multiplicative.ofAdd 1) = ratShearMatrixGL2 from
        zpow_one ratShearMatrixGL2, padicRatValuation_det_shearGL2, map_one]
      exact h1ne3)
  have hne5 : ratUpperTriUniversalChernFive.etaleChernRep 3 ratUpperTriRepGL3 ≠ 0 :=
    weightTwo_kummer_etaleChernRep_ne_zero 5 ratUpperTriRepGL3 (by
      rw [show ratUpperTriRepGL3 (Multiplicative.ofAdd 1) = ratUpperTriMatrixGL3 from
        zpow_one ratUpperTriMatrixGL3, padicRatValuation_det_upperTriGL3]
      change PadicInt.toZModPow 1 ((2 : ℕ) : ℤ_[5]) ≠ 0
      rw [map_natCast]
      exact h2ne5)
  refine ⟨hne3, hne5, fun hk => hne3 (by rw [UniversalChernTower.etaleChernRep, hk, map_zero]),
    fun hk => hne5 (by rw [UniversalChernTower.etaleChernRep, hk, map_zero]),
    fun hc => hne3 (by
      have hrel := ratShearEtaleChernCharThree.factorial_eq (repClass 2 ratShearRepGL2)
      rw [hc, smul_zero] at hrel
      exact hrel.symm),
    fun hc => hne5 (by
      have hrel := ratUpperTriEtaleChernCharFive.factorial_eq (repClass 3 ratUpperTriRepGL3)
      rw [hc, smul_zero] at hrel
      exact hrel.symm)⟩

private lemma prodDihedral_regularUnit (p : ℕ) [Fact p.Prime]
    (h2 : PadicInt.toZMod (-((2 : ℕ) : ℤ_[p])) ≠ 0) :
    IsUnit ((((CompletedChernLimit.cyclotomicTowerOfPadic (prodDihedralSignChar p)).charModOne
      (1, DihedralGroup.sr 0) : ZMod p) ^ 3) - 1) := by
  have hv : PadicInt.toZMod
      (((prodDihedralSignChar p (1, DihedralGroup.sr 0) : ℤ_[p]) ^ 3) - 1) ≠ 0 := by
    change PadicInt.toZMod (((-1 : ℤ_[p]) ^ 3) - 1) ≠ 0
    have hneg : ((-1 : ℤ_[p]) ^ 3) - 1 = -((2 : ℕ) : ℤ_[p]) := by ring
    rwa [hneg]
  rw [CompletedChernLimit.toZMod_eq_castHom_pow_one, map_sub, map_one, map_sub, map_one, map_pow,
    ← CompletedChernLimit.cyclotomicTowerOfPadic_charMod_coe,
    (CompletedChernLimit.cyclotomicTowerOfPadic
      (prodDihedralSignChar p)).castHom_prime_coe_charMod_pow (le_refl 1) 3
      (1, DihedralGroup.sr 0)] at hv
  exact hv.isUnit

private lemma prodDihedral_padicClass_ne_zero (p : ℕ) [Fact p.Prime] :
    ProjectiveTateLimit.mkPadicTateH1 (prodDihedralSignChar p) 3
      (prodDihedralWeightThreeCocycle p) ≠ 0 := by
  intro h0
  obtain ⟨a, ha⟩ := (ProjectiveTateLimit.mkPadicTateH1_eq_zero_iff _).mp h0
  have hr := ha (1, DihedralGroup.r 1)
  have hlhs : (prodDihedralWeightThreeCocycle p).toFun (1, DihedralGroup.r 1) = 1 := Int.cast_one
  have hrhs : ProjectiveTateLimit.padicTateAct (prodDihedralSignChar p) 3
      (1, DihedralGroup.r 1) a - a = 0 := by
    change ((1 : ℤ_[p]) ^ 3) * a - a = 0
    ring
  rw [hlhs, hrhs] at hr
  exact one_ne_zero hr

/-- End-to-end regular-twist weight-$3$ non-vanishing on $G = \mathbb{Z} \times D_\infty$ at
$p = 3$ and $p = 5$. -/
theorem concrete_regularWeightThree_dihedral_etaleChern_nontrivial :
    let h5 : Fact (Nat.Prime 5) := SouleChernTower.fact_prime_five
    (∀ {m : ℕ}, 1 ≤ m →
        ModPrimeTate.TateH0Submodule regularDihedralUniversalChernThree.cyclotomicTower m 3 = ⊥ ∧
          ModPrimeTate.TateH0Submodule regularDihedralUniversalChernFive.cyclotomicTower m 3 = ⊥) ∧
      Function.Injective (CompletedChernLimit.padicEtaleComparison (prodDihedralSignChar 3) 3) ∧
      Function.Injective
        (@CompletedChernLimit.padicEtaleComparison _ _ 5 h5 (@prodDihedralSignChar 5 h5) 3) ∧
      regularDihedralUniversalChernThree.etaleChernRep 2
          (ratShearRepGL2.comp (MonoidHom.fst _ _)) ≠ 0 ∧
      regularDihedralUniversalChernFive.etaleChernRep 3
          (ratUpperTriRepGL3.comp (MonoidHom.fst _ _)) ≠ 0 ∧
      regularDihedralEtaleChernCharThree.charHom
          (repClass 2 (ratShearRepGL2.comp (MonoidHom.fst _ _))) ≠ 0 ∧
      (@CompletedChernLimit.EtaleChernCharacter.charHom _ _ _ _ 5 h5 _ 3
          regularDihedralEtaleChernCharFive)
          (repClass 3 (ratUpperTriRepGL3.comp (MonoidHom.fst _ _))) ≠ 0 := by
  have h02 : 0 < 2 := by decide
  have hm2_3 : -((2 : ℕ) : ZMod 3) ≠ 0 := by decide
  have hm2_5 : -((2 : ℕ) : ZMod 5) ≠ 0 := by decide
  have h5 : Fact (Nat.Prime 5) := SouleChernTower.fact_prime_five
  let γ : Multiplicative ℤ × DihedralGroup 0 := (1, DihedralGroup.sr 0)
  have hu3 := prodDihedral_regularUnit 3 (by
    rw [map_neg, map_natCast]
    exact hm2_3)
  have hu5 := prodDihedral_regularUnit 5 (by
    rw [map_neg, map_natCast]
    exact hm2_5)
  have hinj3 : Function.Injective
      (CompletedChernLimit.padicEtaleComparison (prodDihedralSignChar 3) 3) :=
    (CompletedChernLimit.modPowLimitEquivTargetLimit _ 3).injective.comp
      (ProjectiveTateLimit.padicToProjectiveH1_injective
        ⟨γ, CompletedChernLimit.toZMod_sub_one_ne_zero_of_regularTwist _ hu3⟩)
  have hinj5 : Function.Injective
      (CompletedChernLimit.padicEtaleComparison (prodDihedralSignChar 5) 3) :=
    (CompletedChernLimit.modPowLimitEquivTargetLimit _ 3).injective.comp
      (ProjectiveTateLimit.padicToProjectiveH1_injective
        ⟨γ, CompletedChernLimit.toZMod_sub_one_ne_zero_of_regularTwist _ hu5⟩)
  have hrep3_ne : regularDihedralUniversalChernThree.etaleChernRep 2
      (ratShearRepGL2.comp (MonoidHom.fst _ _)) ≠ 0 := by
    rw [regularDihedralUniversalChernThree, etaleChernRep_kummerDet_eq_padicComparison]
    have hdet1 : padicRatValuation 3 (Matrix.GeneralLinearGroup.det
        ((ratShearRepGL2.comp (MonoidHom.fst _ _))
          (Multiplicative.ofAdd 1, (1 : DihedralGroup 0)))) = 1 := by
      change padicRatValuation 3 (Matrix.GeneralLinearGroup.det
        (ratShearRepGL2 (Multiplicative.ofAdd 1))) = 1
      rw [show ratShearRepGL2 (Multiplicative.ofAdd 1) = ratShearMatrixGL2 from
        zpow_one ratShearMatrixGL2, padicRatValuation_det_shearGL2]
    rw [hdet1, one_smul]
    exact fun h0 => prodDihedral_padicClass_ne_zero 3 (hinj3 (h0.trans (map_zero _).symm))
  have hrep5_ne : regularDihedralUniversalChernFive.etaleChernRep 3
      (ratUpperTriRepGL3.comp (MonoidHom.fst _ _)) ≠ 0 := by
    rw [regularDihedralUniversalChernFive, etaleChernRep_kummerDet_eq_padicComparison]
    have hdet2 : padicRatValuation 5 (Matrix.GeneralLinearGroup.det
        ((ratUpperTriRepGL3.comp (MonoidHom.fst _ _))
          (Multiplicative.ofAdd 1, (1 : DihedralGroup 0)))) = 2 := by
      change padicRatValuation 5 (Matrix.GeneralLinearGroup.det
        (ratUpperTriRepGL3 (Multiplicative.ofAdd 1))) = 2
      rw [show ratUpperTriRepGL3 (Multiplicative.ofAdd 1) = ratUpperTriMatrixGL3 from
        zpow_one ratUpperTriMatrixGL3, padicRatValuation_det_upperTriGL3]
    rw [hdet2]
    intro h0
    have h20 : (2 : ℕ) • ProjectiveTateLimit.mkPadicTateH1 (prodDihedralSignChar 5) 3
        (prodDihedralWeightThreeCocycle 5) = 0 := by
      rw [← Nat.cast_smul_eq_nsmul ℤ_[5]]
      exact hinj5 (h0.trans (map_zero _).symm)
    exact prodDihedral_padicClass_ne_zero 5
      (CompletedChernLimit.padicTateH1_int_torsion_free_of_regularTwist (prodDihedralSignChar 5)
        ⟨γ, hu5⟩ h02 h20)
  refine ⟨fun hm => ⟨ModPrimeTate.tateH0Submodule_eq_bot_of_regularTwist _ hm ⟨γ, hu3⟩,
    ModPrimeTate.tateH0Submodule_eq_bot_of_regularTwist _ hm ⟨γ, hu5⟩⟩,
    hinj3, hinj5, hrep3_ne, hrep5_ne,
    fun hc => hrep3_ne (by
      have hrel := regularDihedralEtaleChernCharThree.factorial_eq
        (repClass 2 (ratShearRepGL2.comp (MonoidHom.fst _ _)))
      rw [hc, smul_zero] at hrel
      exact hrel.symm),
    fun hc => hrep5_ne (by
      have hrel := regularDihedralEtaleChernCharFive.factorial_eq
        (repClass 3 (ratUpperTriRepGL3.comp (MonoidHom.fst _ _)))
      rw [hc, smul_zero] at hrel
      exact hrel.symm)⟩

/-- Concrete $p = 3$ and $p = 5$ non-vanishing of `modPrimeTateH1EquivTwistH1` on the universal
$\mathrm{GL}_2(\mathbb{Q})$ and $\mathrm{GL}_3(\mathbb{Q})$ Chern classes together with prime-to-$p$
completed transfer splitting on rank-$2$ lattices. -/
theorem concrete_gl_twistH1_and_transfer_nontrivial :
    let h5 : Fact (Nat.Prime 5) := SouleChernTower.fact_prime_five
    modPrimeTateH1EquivTwistH1 ratShearUniversalChernThree.cyclotomicTower 1 2
        (ratShearUniversalChernThree.levelEtaleChernHom 1 (repClass 2 ratShearRepGL2)) ≠ 0 ∧
      modPrimeTateH1EquivTwistH1 ratUpperTriUniversalChernFive.cyclotomicTower 1 2
        (ratUpperTriUniversalChernFive.levelEtaleChernHom 1 (repClass 3 ratUpperTriRepGL3)) ≠ 0 ∧
      ChernTransferProduct.indexTwoShearTransferMod3.normalizedCompletedCorMap (by decide)
        (ChernTransferProduct.indexTwoShearTransferMod3.completedResMap ![1, 2]) = ![1, 2] ∧
      (@ChernTransferProduct.TransferChernHom.normalizedCompletedCorMap _ _ _ _ 5 2 4 h5
        ChernTransferProduct.indexFourTransferMod5 (by decide))
        ((@ChernTransferProduct.RestrictionChernHom.completedResMap _ _ _ _ 5 2 h5
          ChernTransferProduct.indexFourTransferMod5.toRestrictionChernHom) ![2, 3]) = ![2, 3] := by
  have h1ne3 : (1 : ZMod (3 ^ 1)) ≠ 0 := by decide
  have h2ne5 : ((2 : ℕ) : ZMod (5 ^ 1)) ≠ 0 := by decide
  have h5 : Fact (Nat.Prime 5) := SouleChernTower.fact_prime_five
  have hl3 : ratShearUniversalChernThree.levelEtaleChernHom 1 (repClass 2 ratShearRepGL2) ≠ 0 :=
    weightTwo_kummer_levelOne_ne_zero 3 ratShearRepGL2 (by
      rw [show ratShearRepGL2 (Multiplicative.ofAdd 1) = ratShearMatrixGL2 from
        zpow_one ratShearMatrixGL2, padicRatValuation_det_shearGL2, map_one]
      exact h1ne3)
  have hl5 : ratUpperTriUniversalChernFive.levelEtaleChernHom 1
      (repClass 3 ratUpperTriRepGL3) ≠ 0 :=
    weightTwo_kummer_levelOne_ne_zero 5 ratUpperTriRepGL3 (by
      rw [show ratUpperTriRepGL3 (Multiplicative.ofAdd 1) = ratUpperTriMatrixGL3 from
        zpow_one ratUpperTriMatrixGL3, padicRatValuation_det_upperTriGL3]
      change PadicInt.toZModPow 1 ((2 : ℕ) : ℤ_[5]) ≠ 0
      rw [map_natCast]
      exact h2ne5)
  refine ⟨fun h0 => hl3 ((modPrimeTateH1EquivTwistH1 _ 1 2).injective (h0.trans (map_zero _).symm)),
    fun h0 => hl5 ((modPrimeTateH1EquivTwistH1 _ 1 2).injective (h0.trans (map_zero _).symm)),
    (ChernTransferProduct.indexTwoShearTransferMod3.normalizedCompletedCorMap_splitting
      (by decide)).1 _,
    (@ChernTransferProduct.TransferChernHom.normalizedCompletedCorMap_splitting _ _ _ _ 5 2 4 h5
      ChernTransferProduct.indexFourTransferMod5 (by decide)).1 _⟩

/-- **Sharpness Counterexample 1 ($p = 2$ Dyadic Obstruction on Universal $\mathrm{GL}_2$ Chern
Towers)**: Even when a dyadic $\mathrm{GL}_2(\mathbb{Q})$ Kummer–determinant Chern tower is
constructed at $p = 2$ in odd weight $i = 3$, its underlying sign character has $H^0(D_\infty,
(\mathbb{Z}/2\mathbb{Z})(3)) \ne 0$ and non-zero $2$-torsion in $H^0(\bmod\,4)$. -/
theorem sharpness_dyadic_gl2_chern_h0_obstruction :
    let U₂ : UniversalChernTower (Multiplicative ℤ × DihedralGroup 0) ℚ 2 3 :=
      kummerDetUniversalChernTower 2 (prodDihedralSignChar 2)
        (prodDihedralWeightThreeCocycle 2) (Multiplicative.ofAdd 1, 1)
    ModPrimeTate.TateH0Submodule U₂.cyclotomicTower 1 3 ≠ ⊥ ∧
      (2 : ZMod (2 ^ 2)) ≠ 0 ∧
      (2 : ZMod (2 ^ 2)) ∈ ModPrimeTate.TateH0Submodule U₂.cyclotomicTower 2 3 := by
  intro U₂
  have hne1 : (1 : ZMod (2 ^ 1)) ≠ 0 := by decide
  refine ⟨fun hbot => ?_, by decide, ?_⟩
  · have hmem : (1 : ZMod (2 ^ 1)) ∈ ModPrimeTate.TateH0Submodule U₂.cyclotomicTower 1 3 := by
      rw [ModPrimeTate.mem_tateH0Submodule]
      rintro ⟨_, _ | _⟩
      · change (PadicInt.toZModPow 1 (1 : ℤ_[2])) ^ 3 * 1 = 1
        rw [map_one, one_pow, one_mul]
      · change (PadicInt.toZModPow 1 (-1 : ℤ_[2])) ^ 3 * 1 = 1
        rw [map_neg, map_one, show (-1 : ZMod (2 ^ 1)) = 1 by decide, one_pow, one_mul]
    rw [hbot, Submodule.mem_bot] at hmem
    exact hne1 hmem
  · rw [ModPrimeTate.mem_tateH0Submodule]
    rintro ⟨_, _ | _⟩
    · change (PadicInt.toZModPow 2 (1 : ℤ_[2])) ^ 3 * 2 = 2
      rw [map_one, one_pow, one_mul]
    · change (PadicInt.toZModPow 2 (-1 : ℤ_[2])) ^ 3 * 2 = 2
      rw [map_neg, map_one]
      decide

/-- **Sharpness Counterexample 2 (Fermat Weight $i = p - 1$ on `ratShearUniversalChernThree`)**:
Although `ratShearUniversalChernThree` ($p = 3, i = 2 = p - 1$) produces a non-zero $3$-adic
étale Chern class on `ratShearRepGL2`, $H^0(\mathbb{Z}, (\mathbb{Z}/3\mathbb{Z})(2)) \ne 0$
violates Soulé's regular-twist $H^0 = 0$ condition at $i = p - 1$. -/
theorem sharpness_fermatWeight_gl_chern_h0_obstruction :
    ratShearUniversalChernThree.etaleChernRep 2 ratShearRepGL2 ≠ 0 ∧
      ModPrimeTate.TateH0Submodule ratShearUniversalChernThree.cyclotomicTower 1 2 ≠ ⊥ ∧
      ModPrimeTate.TateH0Submodule CompletedChernLimit.twoPowerTowerCharacterFive 1 4 ≠ ⊥ := by
  have hne1 : (1 : ZMod (3 ^ 1)) ≠ 0 := by decide
  refine ⟨concrete_weightTwo_gl2_gl3_etaleChern_nontrivial.1, fun hbot => ?_,
    CompletedChernLimit.sharpness_critical_fermat_weights_p3_i2_and_p5_i4.2.2.2⟩
  have hmem : (1 : ZMod (3 ^ 1)) ∈
      ModPrimeTate.TateH0Submodule ratShearUniversalChernThree.cyclotomicTower 1 2 := by
    rw [ModPrimeTate.mem_tateH0Submodule]
    intro g
    change (PadicInt.toZModPow 1 (padicSignIntChar 3 g : ℤ_[3])) ^ 2 * 1 = 1
    rw [← map_pow, padicSignIntChar_sq, map_one, one_mul]
  rw [hbot, Submodule.mem_bot] at hmem
  exact hne1 hmem

/-- **Sharpness Counterexample 3 (Critical Weight $i = p + 1 = 4$ Obstruction on
$\mathrm{GL}_2(\mathbb{Q})$)**: At $(p, i) = (3, 4)$, the trivial-twist $\mathrm{GL}_2(\mathbb{Q})$
shear Chern tower has non-zero $3$-adic étale Chern class on `ratShearRepGL2`, yet admits no
weight-$4$ integral `EtaleChernCharacter` on `StabilizedRepKGroup (Multiplicative ℤ) ℚ`. -/
theorem sharpness_factorialThreshold_gl2_no_etaleChernCharacter :
    let ω₄ : ProjectiveTateLimit.PadicTwistedCocycle (1 : Multiplicative ℤ →* ℤ_[3]ˣ) 4 :=
      ⟨fun g => ((Multiplicative.toAdd g : ℤ) : ℤ_[3]), fun g h => by
        change ((Multiplicative.toAdd g + Multiplicative.toAdd h : ℤ) : ℤ_[3]) =
          ((Multiplicative.toAdd g : ℤ) : ℤ_[3]) +
            ((1 : ℤ_[3]) ^ 4) * ((Multiplicative.toAdd h : ℤ) : ℤ_[3])
        rw [one_pow, one_mul, Int.cast_add]⟩
    let U₄ : UniversalChernTower (Multiplicative ℤ) ℚ 3 4 :=
      kummerDetUniversalChernTower 3 1 ω₄ (Multiplicative.ofAdd 1)
    U₄.etaleChernRep 2 ratShearRepGL2 ≠ 0 ∧
      ¬ ∃ E : CompletedChernLimit.EtaleChernCharacter
          (StabilizedRepKGroup (Multiplicative ℤ) ℚ) U₄.cyclotomicTower 4,
          E.chernHom = U₄.etaleChernHom := by
  intro ω₄ U₄
  have h1ne3 : (1 : ZMod (3 ^ 1)) ≠ 0 := by decide
  have hne : (U₄.etaleChernRep 2 ratShearRepGL2).val 1 ≠ 0 := by
    intro hz
    rw [UniversalChernTower.etaleChernRep, UniversalChernTower.etaleChernHom_val,
      UniversalChernTower.levelEtaleChernHom_repClass] at hz
    change Submodule.Quotient.mk _ = 0 at hz
    rw [Submodule.Quotient.mk_eq_zero, ModPrimeTate.mem_twistedCoboundaryInCocycle] at hz
    rcases hz with ⟨a, ha⟩
    have hg1 := ha (Multiplicative.ofAdd 1)
    have hrhs : ModPrimeTate.tateAct U₄.cyclotomicTower 1 4 (Multiplicative.ofAdd 1) a - a = 0 := by
      change (PadicInt.toZModPow 1 (1 : ℤ_[3])) ^ 4 * a - a = 0
      rw [map_one, one_pow, one_mul, sub_self]
    have hlhs : PadicInt.toZModPow 1
        (padicRatValuation 3
          (Matrix.GeneralLinearGroup.det (ratShearRepGL2 (Multiplicative.ofAdd 1)))) *
        PadicInt.toZModPow 1 (1 : ℤ_[3]) = (1 : ZMod (3 ^ 1)) := by
      rw [show ratShearRepGL2 (Multiplicative.ofAdd 1) = ratShearMatrixGL2 from
        zpow_one ratShearMatrixGL2, padicRatValuation_det_shearGL2, map_one, mul_one]
    change PadicInt.toZModPow 1
        (padicRatValuation 3
          (Matrix.GeneralLinearGroup.det (ratShearRepGL2 (Multiplicative.ofAdd 1)))) *
      PadicInt.toZModPow 1 (1 : ℤ_[3]) = _ at hg1
    rw [hlhs, hrhs] at hg1
    exact h1ne3 hg1
  refine ⟨fun h0 => hne (by
      have hm1 := congrArg (ProjectiveTateLimit.evalLevel _ 1) h0
      rwa [map_zero, ProjectiveTateLimit.evalLevel_apply] at hm1), ?_⟩
  rintro ⟨E, hE⟩
  have hrel := congrArg (fun u => u.val 1) (E.factorial_eq (repClass 2 ratShearRepGL2))
  rw [hE] at hrel
  change (PadicInt.toZModPow 1 (SouleChernTower.souleFactorialFactor 4 : ℤ_[3])) •
      ((E.charHom (repClass 2 ratShearRepGL2)).val 1) =
    (U₄.etaleChernRep 2 ratShearRepGL2).val 1 at hrel
  have hfac0 : PadicInt.toZModPow 1 (SouleChernTower.souleFactorialFactor 4 : ℤ_[3]) = 0 := by
    rw [SouleChernTower.souleFactorialFactor_four, map_intCast]
    decide
  rw [hfac0, zero_smul] at hrel
  exact hne hrel.symm

end ConcreteProducersAndSharpness

end NumberTheory.AlgebraicKTheory.EtaleChernHomomorphism
