module

public import PaperLib.Topology.Algebra.GaloisActionSymplectic.GeneralSymplectic
public import PaperLib.Topology.Algebra.GaloisActionSymplectic.Similitude
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Component
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift

/-!
# Coordinate Bridges, Similitude Representations, and Profinite Congruence Towers

Given a finite symplectic basis $b$ of an $R$-module $M$ indexed by $l \oplus l$ whose Gram matrix
`LinearMap.BilinForm.toMatrix b B` equals `Matrix.J l R`, this module establishes the coordinate
group isomorphisms identifying the intrinsic bilinear similitude group `similitudeGroup B` with
`GLGeneralSymplectic l R` and the intrinsic isometry group `B.isometryGroup` with
`TauCeti.GLSymplectic l R`, intertwining `similitudeMultiplier B` and
`PaperLib.GLGeneralSymplectic.multiplier`.

We then develop continuous symplectic similitude representations
$\rho : G \to \mathrm{GSp}(l \oplus l, R)$ with prescribed continuous multiplier character
$\chi : G \to R^\times$ (`PaperLib.GLGeneralSymplectic.HasSimilitudeCharacter`), the canonical
Siegel similitude representation (`PaperLib.GLGeneralSymplectic.siegelRepresentation`), the
symplectic kernel restriction onto $\mathrm{Sp}(l \oplus l, R)$, the determinant law
$\det(\rho(g)) = \chi(g)^{|l|}$, and—when $G$ is a topological group and $R$ is Hausdorff—the
containment of the closed commutator subgroup $\overline{[G, G]}$ in the symplectic kernel together
with the unique factorization of the multiplier composite through `TopologicalAbelianization G`.

Finally, we construct the $p$-adic and adelic ($\widehat{\mathbb{Z}}$) reduction homomorphisms and
principal congruence subgroups of `GLGeneralSymplectic`, prove their compatibility across
`TauCeti.zHat.component` and `PaperLib.GLGeneralSymplectic.multiplier`, establish that every
principal congruence subgroup is an open normal subgroup of finite index inside a compact totally
disconnected group, and show that the Siegel element $s_l(1 + p)$ witnesses the strict level
inclusion $\Gamma_{\mathrm{GSp}}(l, p^2) < \Gamma_{\mathrm{GSp}}(l, p^1)$ for every prime $p$ and
nonempty $l$.

## Main declarations

- `PaperLib.LinearMap.BilinForm.isSimilitudeWith_iff_toMatrix`,
  `PaperLib.LinearMap.BilinForm.isSimilitudeWith_toLin_iff`,
  `PaperLib.LinearMap.BilinForm.isometryGroupMulEquivGLSymplectic`,
  `PaperLib.LinearMap.BilinForm.similitudeGroupMulEquivGLGeneralSymplectic`,
  `PaperLib.LinearMap.BilinForm.multiplier_similitudeGroupMulEquivGLGeneralSymplectic`,
  `PaperLib.LinearMap.BilinForm.multiplier_comp_similitudeGroupMulEquivGLGeneralSymplectic`:
  Gram-matrix similitude criterion and coordinate group isomorphisms with `TauCeti.GLSymplectic`
  and `PaperLib.GLGeneralSymplectic`.
- `PaperLib.GLGeneralSymplectic.HasSimilitudeCharacter`,
  `PaperLib.GLGeneralSymplectic.siegelRepresentation`,
  `PaperLib.GLGeneralSymplectic.hasSimilitudeCharacter_siegelRepresentation`,
  `PaperLib.GLGeneralSymplectic.HasSimilitudeCharacter.mem_GLSymplectic_iff`,
  `PaperLib.GLGeneralSymplectic.HasSimilitudeCharacter.forall_mem_GLSymplectic_iff`,
  `PaperLib.GLGeneralSymplectic.HasSimilitudeCharacter.kerToGLSymplectic`,
  `PaperLib.GLGeneralSymplectic.HasSimilitudeCharacter.det_eq_pow`,
  `PaperLib.GLGeneralSymplectic.HasSimilitudeCharacter.existsUnique_comp_quotientMk`: continuous
  similitude representations, symplectic kernel restriction, commutator closure, determinant
  identity, and factorization through `TopologicalAbelianization`.
- `PaperLib.GLGeneralSymplectic.padicReduction`,
  `PaperLib.GLGeneralSymplectic.padicCongruenceSubgroup`,
  `PaperLib.GLGeneralSymplectic.zHatReduction`, `PaperLib.GLGeneralSymplectic.zHatPadicProj`,
  `PaperLib.GLGeneralSymplectic.zHatCongruenceSubgroup`,
  `PaperLib.GLGeneralSymplectic.padicReduction_comp_zHatPadicProj`,
  `PaperLib.GLGeneralSymplectic.isOpen_padicCongruenceSubgroup`,
  `PaperLib.GLGeneralSymplectic.isOpen_zHatCongruenceSubgroup`,
  `PaperLib.GLGeneralSymplectic.padicCongruenceSubgroup_antitone`,
  `PaperLib.GLGeneralSymplectic.zHatCongruenceSubgroup_le_of_dvd`,
  `PaperLib.GLGeneralSymplectic.compactSpace_padicInt`,
  `PaperLib.GLGeneralSymplectic.compactSpace_zHat`,
  `PaperLib.GLGeneralSymplectic.totallyDisconnectedSpace_padicInt`,
  `PaperLib.GLGeneralSymplectic.totallyDisconnectedSpace_zHat`: $p$-adic and $\widehat{\mathbb{Z}}$
  reduction homomorphisms, open finite-index principal congruence towers, and profinite structure.
- `PaperLib.GLGeneralSymplectic.isUnit_one_add_padicInt`,
  `PaperLib.GLGeneralSymplectic.padicOneAddPrimeUnit`,
  `PaperLib.GLGeneralSymplectic.padicSiegelOneAddPrime`,
  `PaperLib.GLGeneralSymplectic.padicSiegelOneAddPrime_mem_padicCongruenceSubgroup_one`,
  `PaperLib.GLGeneralSymplectic.padicSiegelOneAddPrime_not_mem_padicCongruenceSubgroup_two`,
  `PaperLib.GLGeneralSymplectic.padicCongruenceSubgroup_two_lt_one`: level-separation witness
  $s_l(1 + p) \in \Gamma_{\mathrm{GSp}}(l, p^1) \setminus \Gamma_{\mathrm{GSp}}(l, p^2)$.

## References

- Jean-Pierre Serre, *Abelian l-Adic Representations and Elliptic Curves*, A K Peters,
  Wellesley, MA, 1997, DOI: 10.1201/9781439863862.
- Luis Ribes and Pavel Zalesskii, *Profinite Groups*, 2nd ed., Springer-Verlag, Berlin, 2010,
  DOI: 10.1007/978-3-642-01642-4.
- Larry C. Grove, *Classical Groups and Geometric Algebra*, Graduate Studies in Mathematics 39,
  American Mathematical Society, Providence, RI, 2001, DOI: 10.1090/gsm/039.
- John S. Wilson, *Profinite Groups*, Clarendon Press, Oxford, 1998,
  DOI: 10.1093/oso/9780198500827.001.0001.
-/

public section

/-! ### 1. Coordinate bridge between intrinsic similitudes and `GLGeneralSymplectic` -/

open LinearMap (BilinForm)
open LinearMap.BilinForm
open Matrix TauCeti.BilinForm

namespace PaperLib.LinearMap.BilinForm

open PaperLib (GLGeneralSymplectic)

section CommSemiring

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [Fintype ι] [DecidableEq ι]

/-- An $R$-linear endomorphism $f : M \to M$ is a similitude of a bilinear form $B$ with multiplier
$c \in R$ if and only if its matrix $A$ in a finite basis $b$ satisfies
$A^{\mathsf{T}} G A = c \cdot G$ for the Gram matrix $G = \mathrm{toMatrix}\, b\, B$. -/
theorem isSimilitudeWith_iff_toMatrix (b : Module.Basis ι R M) {B : BilinForm R M} {c : R}
    {f : M →ₗ[R] M} :
    IsSimilitudeWith B c f ↔
      (LinearMap.toMatrix b b f)ᵀ * LinearMap.BilinForm.toMatrix b B * LinearMap.toMatrix b b f =
        c • LinearMap.BilinForm.toMatrix b B := by
  rw [isSimilitudeWith_iff_comp, ← (LinearMap.BilinForm.toMatrix b).injective.eq_iff,
    LinearMap.BilinForm.toMatrix_comp b b B f f, map_smul]

/-- The linear map associated with a matrix $A$ in a finite basis $b$ is a similitude of $B$ with
multiplier $c \in R$ if and only if $A^{\mathsf{T}} G A = c \cdot G$. -/
@[simp, grind =]
theorem isSimilitudeWith_toLin_iff (b : Module.Basis ι R M) {B : BilinForm R M} {c : R}
    {A : Matrix ι ι R} :
    IsSimilitudeWith B c (Matrix.toLin b b A) ↔
      Aᵀ * LinearMap.BilinForm.toMatrix b B * A = c • LinearMap.BilinForm.toMatrix b B := by
  rw [isSimilitudeWith_iff_toMatrix b, LinearMap.toMatrix_toLin]

end CommSemiring

section SymplecticBasisBridge

section IsometryBridge

variable {R M l : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype l] [DecidableEq l]
  {B : BilinForm R M}

/-- Coordinate group isomorphism $\mathrm{Aut}_R(M, B) \simeq^* \mathrm{Sp}(l \oplus l, R)$ induced
by a finite symplectic basis $b$ indexed by $l \oplus l$ with Gram matrix `Matrix.J l R`. -/
@[expose] noncomputable def isometryGroupMulEquivGLSymplectic (b : Module.Basis (l ⊕ l) R M)
    (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J l R) :
    B.isometryGroup ≃* TauCeti.GLSymplectic l R where
  toFun e := ⟨((LinearMap.GeneralLinearGroup.generalLinearEquiv R M).symm.trans
      (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv)) (e : M ≃ₗ[R] M), by
    rw [TauCeti.GLSymplectic.mem_iff', ← hb]
    exact (isIsometry_iff_toMatrix b).mp (mem_isometryGroup.mp e.2)⟩
  invFun A := ⟨((LinearMap.GeneralLinearGroup.generalLinearEquiv R M).symm.trans
      (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv)).symm (A : GL (l ⊕ l) R), by
    rw [mem_isometryGroup, isIsometry_iff_toMatrix b]
    change (LinearMap.toMatrix b b
        (Matrix.toLin b b ((A : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)))ᵀ *
        LinearMap.BilinForm.toMatrix b B *
        LinearMap.toMatrix b b
          (Matrix.toLin b b ((A : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)) =
      LinearMap.BilinForm.toMatrix b B
    rw [LinearMap.toMatrix_toLin, hb]
    exact TauCeti.GLSymplectic.mem_iff'.mp A.2⟩
  left_inv e := Subtype.ext <|
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv R M).symm.trans
      (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv)).symm_apply_apply (e : M ≃ₗ[R] M)
  right_inv A := Subtype.ext <|
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv R M).symm.trans
      (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv)).apply_symm_apply
      (A : GL (l ⊕ l) R)
  map_mul' e₁ e₂ := Subtype.ext <|
    map_mul ((LinearMap.GeneralLinearGroup.generalLinearEquiv R M).symm.trans
      (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv))
      (e₁ : M ≃ₗ[R] M) (e₂ : M ≃ₗ[R] M)

/-- The underlying matrix of `isometryGroupMulEquivGLSymplectic b hb e` is the matrix of $e$ in
the basis $b$. -/
@[simp, grind =]
theorem coe_matrix_isometryGroupMulEquivGLSymplectic (b : Module.Basis (l ⊕ l) R M)
    (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J l R) (e : B.isometryGroup) :
    (((isometryGroupMulEquivGLSymplectic b hb e : TauCeti.GLSymplectic l R) : GL (l ⊕ l) R) :
      Matrix (l ⊕ l) (l ⊕ l) R) = LinearMap.toMatrix b b (e : M ≃ₗ[R] M).toLinearMap := rfl

/-- The underlying linear map of `(isometryGroupMulEquivGLSymplectic b hb).symm A` is
`Matrix.toLin b b` applied to the matrix of $A$. -/
@[simp, grind =]
theorem toLinearMap_isometryGroupMulEquivGLSymplectic_symm (b : Module.Basis (l ⊕ l) R M)
    (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J l R) (A : TauCeti.GLSymplectic l R) :
    ((isometryGroupMulEquivGLSymplectic b hb).symm A : M ≃ₗ[R] M).toLinearMap =
      Matrix.toLin b b ((A : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) := rfl

private lemma toMatrix_similitudeAutHom_transpose_mul_J_mul (b : Module.Basis (l ⊕ l) R M)
    (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J l R) (g : similitudeGroup B) :
    (LinearMap.toMatrix b b (similitudeAutHom B g).toLinearMap)ᵀ * Matrix.J l R *
        LinearMap.toMatrix b b (similitudeAutHom B g).toLinearMap =
      (similitudeMultiplier B g : R) • Matrix.J l R := by
  have hg : IsSimilitudeWith B (similitudeMultiplier B g : R)
      (similitudeAutHom B g).toLinearMap := by
    rw [similitudeMultiplier_apply, similitudeAutHom_apply]
    exact mem_similitudeGroup_iff.mp g.2
  rw [← hb]
  exact (isSimilitudeWith_iff_toMatrix b).mp hg

end IsometryBridge

section SimilitudeBridge

variable {R M l : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Fintype l] [DecidableEq l] [Nonempty l] {B : BilinForm R M}

/-- Coordinate group isomorphism $\mathrm{GAut}_R(M, B) \simeq^* \mathrm{GSp}(l \oplus l, R)$
induced by a finite symplectic basis $b$ indexed by $l \oplus l$ ($l$ nonempty) with Gram matrix
`Matrix.J l R`. -/
@[expose] noncomputable def similitudeGroupMulEquivGLGeneralSymplectic
    (b : Module.Basis (l ⊕ l) R M)
    (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J l R) :
    similitudeGroup B ≃* GLGeneralSymplectic l R where
  toFun g := ⟨((LinearMap.GeneralLinearGroup.generalLinearEquiv R M).symm.trans
      (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv)) (similitudeAutHom B g),
    by
      exact GLGeneralSymplectic.mem_iff'.mpr
        ⟨similitudeMultiplier B g, toMatrix_similitudeAutHom_transpose_mul_J_mul b hb g⟩⟩
  invFun A := ⟨(((LinearMap.GeneralLinearGroup.generalLinearEquiv R M).symm.trans
      (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv)).symm (A : GL (l ⊕ l) R),
    GLGeneralSymplectic.multiplier l R A), by
    rw [mem_similitudeGroup_iff]
    change
      IsSimilitudeWith B (GLGeneralSymplectic.multiplier l R A : R)
      (Matrix.toLin b b ((A : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R))
    rw [isSimilitudeWith_toLin_iff b, hb]
    exact GLGeneralSymplectic.transpose_mul_J_mul_eq_multiplier A⟩
  left_inv g := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact ((LinearMap.GeneralLinearGroup.generalLinearEquiv R M).symm.trans
        (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv)).symm_apply_apply
        (similitudeAutHom B g)
    · dsimp only
      rw [← similitudeMultiplier_apply g, GLGeneralSymplectic.multiplier_eq_iff,
        PaperLib.SymplecticMatrix.isSymplecticSimilitude_unit_iff_transpose]
      exact toMatrix_similitudeAutHom_transpose_mul_J_mul b hb g
  right_inv A := Subtype.ext <|
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv R M).symm.trans
      (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv)).apply_symm_apply
      (A : GL (l ⊕ l) R)
  map_mul' g₁ g₂ := Subtype.ext <| by
    dsimp only
    rw [Subgroup.coe_mul, map_mul, map_mul]

/-- The underlying matrix of `similitudeGroupMulEquivGLGeneralSymplectic b hb g` is the matrix of
`similitudeAutHom B g` in the basis $b$. -/
@[simp, grind =]
theorem coe_matrix_similitudeGroupMulEquivGLGeneralSymplectic (b : Module.Basis (l ⊕ l) R M)
    (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J l R) (g : similitudeGroup B) :
    (((similitudeGroupMulEquivGLGeneralSymplectic b hb g :
        GLGeneralSymplectic l R) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) =
      LinearMap.toMatrix b b (similitudeAutHom B g).toLinearMap := rfl

/-- The first component of `(similitudeGroupMulEquivGLGeneralSymplectic b hb).symm A` has
underlying linear map `Matrix.toLin b b` applied to the matrix of $A$. -/
@[simp, grind =]
theorem fst_similitudeGroupMulEquivGLGeneralSymplectic_symm (b : Module.Basis (l ⊕ l) R M)
    (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J l R)
    (A : GLGeneralSymplectic l R) :
    (((similitudeGroupMulEquivGLGeneralSymplectic b hb).symm A : similitudeGroup B) :
      (M ≃ₗ[R] M) × Rˣ).1.toLinearMap =
      Matrix.toLin b b ((A : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) := rfl

/-- The unit multiplier component of `(similitudeGroupMulEquivGLGeneralSymplectic b hb).symm A`
is `GLGeneralSymplectic.multiplier l R A`. -/
@[simp, grind =]
theorem snd_similitudeGroupMulEquivGLGeneralSymplectic_symm (b : Module.Basis (l ⊕ l) R M)
    (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J l R)
    (A : GLGeneralSymplectic l R) :
    (((similitudeGroupMulEquivGLGeneralSymplectic b hb).symm A : similitudeGroup B) :
      (M ≃ₗ[R] M) × Rˣ).2 =
      GLGeneralSymplectic.multiplier l R A := rfl

/-- The coordinate isomorphism `similitudeGroupMulEquivGLGeneralSymplectic` preserves unit
similitude multipliers: $\mu(\Phi_b(g)) = \mu_B(g)$. -/
@[simp, grind =]
theorem multiplier_similitudeGroupMulEquivGLGeneralSymplectic (b : Module.Basis (l ⊕ l) R M)
    (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J l R) (g : similitudeGroup B) :
    GLGeneralSymplectic.multiplier l R
        (similitudeGroupMulEquivGLGeneralSymplectic b hb g) =
      similitudeMultiplier B g := by
  rw [GLGeneralSymplectic.multiplier_eq_iff,
    PaperLib.SymplecticMatrix.isSymplecticSimilitude_unit_iff_transpose]
  exact toMatrix_similitudeAutHom_transpose_mul_J_mul b hb g

/-- Composing `PaperLib.GLGeneralSymplectic.multiplier` with
`similitudeGroupMulEquivGLGeneralSymplectic` recovers `similitudeMultiplier B`. -/
theorem multiplier_comp_similitudeGroupMulEquivGLGeneralSymplectic (b : Module.Basis (l ⊕ l) R M)
    (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J l R) :
    (GLGeneralSymplectic.multiplier l R).comp
        (similitudeGroupMulEquivGLGeneralSymplectic b hb).toMonoidHom =
      similitudeMultiplier B :=
  MonoidHom.ext (multiplier_similitudeGroupMulEquivGLGeneralSymplectic b hb)

/-- Compatibility of `similitudeGroupMulEquivGLGeneralSymplectic` and
`isometryGroupMulEquivGLSymplectic` along `kerSimilitudeMultiplierEquivIsometryGroup` and the
inclusion `GLSymplectic ≤ GLGeneralSymplectic`. -/
@[simp]
theorem similitudeGroupMulEquivGLGeneralSymplectic_kerSimilitudeMultiplier_symm
    (b : Module.Basis (l ⊕ l) R M) (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J l R)
    (e : B.isometryGroup) :
    similitudeGroupMulEquivGLGeneralSymplectic b hb
        ((kerSimilitudeMultiplierEquivIsometryGroup B).symm e : similitudeGroup B) =
      Subgroup.inclusion GLGeneralSymplectic.le_of_GLSymplectic
        (isometryGroupMulEquivGLSymplectic b hb e) := by
  ext i j
  simp

/-- The coordinate isomorphism `similitudeGroupMulEquivGLGeneralSymplectic` maps
$\ker(\mu_B) \cong \mathrm{Aut}_R(M, B)$ onto `GLSymplectic` inside `GLGeneralSymplectic`. -/
theorem map_ker_similitudeMultiplier_similitudeGroupMulEquivGLGeneralSymplectic
    (b : Module.Basis (l ⊕ l) R M) (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J l R) :
    (similitudeMultiplier B).ker.map
        (similitudeGroupMulEquivGLGeneralSymplectic b hb).toMonoidHom =
      (TauCeti.GLSymplectic l R).subgroupOf (GLGeneralSymplectic l R) := by
  ext A
  simp only [Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.mem_subgroupOf,
    GLGeneralSymplectic.mem_GLSymplectic_iff_multiplier_eq_one]
  refine ⟨?_, fun hA ↦
    ⟨(similitudeGroupMulEquivGLGeneralSymplectic b hb).symm A, ?_,
      (similitudeGroupMulEquivGLGeneralSymplectic b hb).apply_symm_apply A⟩⟩
  · rintro ⟨g, hg, rfl⟩
    exact (multiplier_similitudeGroupMulEquivGLGeneralSymplectic b hb g).trans hg
  · rw [similitudeMultiplier_apply, snd_similitudeGroupMulEquivGLGeneralSymplectic_symm, hA]

end SimilitudeBridge

end SymplecticBasisBridge

end PaperLib.LinearMap.BilinForm

/-! ### 2. Continuous similitude representations and topological abelianization -/

namespace PaperLib.GLGeneralSymplectic

open TauCeti (GLSymplectic zHat)
open PaperLib (GLGeneralSymplectic)
open PaperLib.GLGeneralSymplectic
  (continuousMap continuousMultiplier continuousMultiplier_apply continuousSiegelSection
    det_eq_multiplier_pow map map_comp map_siegelSection mem_GLSymplectic_iff_multiplier_eq_one
    multiplier multiplier_map multiplier_siegelSection siegelSection)

section HasSimilitudeCharacterDefs

variable {G l R : Type*} [Group G] [TopologicalSpace G]
  [DecidableEq l] [Fintype l] [Nonempty l] [CommRing R] [TopologicalSpace R]

/-- A continuous homomorphism $\rho : G \to \mathrm{GSp}(l \oplus l, R)$ *has similitude character*
$\chi : G \to R^\times$ if $\mu(\rho(g)) = \chi(g)$ for every $g \in G$. -/
@[expose] def HasSimilitudeCharacter (χ : G →ₜ* Rˣ) (ρ : G →ₜ* GLGeneralSymplectic l R) : Prop :=
  ∀ g : G, multiplier l R (ρ g) = χ g

/-- Definitional equality unfolding `HasSimilitudeCharacter`. -/
theorem hasSimilitudeCharacter_def (χ : G →ₜ* Rˣ) (ρ : G →ₜ* GLGeneralSymplectic l R) :
    HasSimilitudeCharacter χ ρ = ∀ g : G, multiplier l R (ρ g) = χ g := rfl

variable {χ : G →ₜ* Rˣ} {ρ : G →ₜ* GLGeneralSymplectic l R}

/-- Pointwise characterization of `HasSimilitudeCharacter`. -/
theorem hasSimilitudeCharacter_iff :
    HasSimilitudeCharacter χ ρ ↔ ∀ g : G, multiplier l R (ρ g) = χ g := Iff.rfl

/-- Evaluating `multiplier` on $\rho(g)$ for a representation with similitude character $\chi$
recovers $\chi(g)$. -/
@[grind =>]
theorem HasSimilitudeCharacter.multiplier_eq (hρ : HasSimilitudeCharacter χ ρ) (g : G) :
    multiplier l R (ρ g) = χ g := hρ g

/-- Under `HasSimilitudeCharacter χ ρ`, $\rho(g)$ lies in `GLSymplectic l R` if and only if
$\chi(g) = 1$. -/
theorem HasSimilitudeCharacter.mem_GLSymplectic_iff_eq_one (hρ : HasSimilitudeCharacter χ ρ)
    {g : G} : (ρ g : GL (l ⊕ l) R) ∈ GLSymplectic l R ↔ χ g = 1 := by
  rw [mem_GLSymplectic_iff_multiplier_eq_one, hρ.multiplier_eq]

/-- Under `HasSimilitudeCharacter χ ρ`, $\rho(g)$ lies in `GLSymplectic l R` if and only if
$g \in \ker(\chi)$. -/
theorem HasSimilitudeCharacter.mem_GLSymplectic_iff (hρ : HasSimilitudeCharacter χ ρ) {g : G} :
    (ρ g : GL (l ⊕ l) R) ∈ GLSymplectic l R ↔ g ∈ (χ : G →* Rˣ).ker :=
  hρ.mem_GLSymplectic_iff_eq_one

/-- Under `HasSimilitudeCharacter χ ρ`, the image of $\rho$ lies entirely in `GLSymplectic l R` if
and only if $\chi = 1$. -/
theorem HasSimilitudeCharacter.forall_mem_GLSymplectic_iff (hρ : HasSimilitudeCharacter χ ρ) :
    (∀ g : G, (ρ g : GL (l ⊕ l) R) ∈ GLSymplectic l R) ↔ χ = 1 := by
  simp only [hρ.mem_GLSymplectic_iff_eq_one, DFunLike.ext_iff, ContinuousMonoidHom.coe_one,
    Pi.one_apply]

/-- Restriction of a continuous similitude representation $\rho : G \to \mathrm{GSp}(l \oplus l, R)$
with similitude character $\chi$ to a continuous symplectic representation
$\ker(\chi) \to \mathrm{Sp}(l \oplus l, R)$. -/
@[expose] def HasSimilitudeCharacter.kerToGLSymplectic (hρ : HasSimilitudeCharacter χ ρ) :
    (χ : G →* Rˣ).ker →ₜ* GLSymplectic l R where
  toFun g := ⟨(ρ g.1 : GL (l ⊕ l) R), hρ.mem_GLSymplectic_iff.mpr g.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g₁ g₂ := Subtype.ext (by simp)
  continuous_toFun :=
    (continuous_subtype_val.comp (ρ.continuous.comp continuous_subtype_val)).subtype_mk _

/-- Definitional formula for `HasSimilitudeCharacter.kerToGLSymplectic` applied to an element of
`(χ : G →* Rˣ).ker`. -/
theorem HasSimilitudeCharacter.kerToGLSymplectic_def (hρ : HasSimilitudeCharacter χ ρ)
    (g : (χ : G →* Rˣ).ker) :
    hρ.kerToGLSymplectic g = ⟨(ρ g.1 : GL (l ⊕ l) R), hρ.mem_GLSymplectic_iff.mpr g.2⟩ := rfl

/-- Coercing `hρ.kerToGLSymplectic g` to `GL (l ⊕ l) R` agrees with `(ρ g : GL (l ⊕ l) R)`. -/
@[simp, grind =]
theorem HasSimilitudeCharacter.coe_kerToGLSymplectic_apply (hρ : HasSimilitudeCharacter χ ρ)
    (g : (χ : G →* Rˣ).ker) :
    (hρ.kerToGLSymplectic g : GL (l ⊕ l) R) = (ρ (g : G) : GL (l ⊕ l) R) := rfl

/-- Determinant law $\det(\rho(g)) = \chi(g)^{|l|}$ for a representation $\rho$ with similitude
character $\chi$. -/
theorem HasSimilitudeCharacter.det_eq_pow (hρ : HasSimilitudeCharacter χ ρ) (g : G) :
    Matrix.GeneralLinearGroup.det (ρ g : GL (l ⊕ l) R) = χ g ^ Fintype.card l := by
  rw [det_eq_multiplier_pow, hρ.multiplier_eq]

end HasSimilitudeCharacterDefs

section TopologicalRingRepresentations

/-- The canonical *Siegel similitude representation*
$\rho_{\mathrm{Siegel}, l}(\chi) = s_l \circ \chi : G \to \mathrm{GSp}(l \oplus l, R)$ associated
with a continuous character $\chi : G \to R^\times$. -/
@[expose] def siegelRepresentation (l : Type*) [DecidableEq l] [Fintype l]
    {G R : Type*} [Group G] [TopologicalSpace G]
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] (χ : G →ₜ* Rˣ) :
    G →ₜ* GLGeneralSymplectic l R :=
  (continuousSiegelSection l R).comp χ

section SiegelLemmas

variable {G l R : Type*} [Group G] [TopologicalSpace G] [DecidableEq l] [Fintype l]
  [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- Definitional equality unfolding `siegelRepresentation`. -/
theorem siegelRepresentation_def (χ : G →ₜ* Rˣ) :
    siegelRepresentation l χ = (continuousSiegelSection l R).comp χ := rfl

/-- Evaluating `siegelRepresentation l χ` at $g \in G$ gives `siegelSection l R (χ g)`. -/
@[simp, grind =]
theorem siegelRepresentation_apply (χ : G →ₜ* Rˣ) (g : G) :
    siegelRepresentation l χ g = siegelSection l R (χ g) := rfl

/-- Over a topological commutative ring $R$ and nonempty $l$, `HasSimilitudeCharacter χ ρ` holds if
and only if `(continuousMultiplier l R).comp ρ = χ`. -/
theorem hasSimilitudeCharacter_iff_comp [Nonempty l] {χ : G →ₜ* Rˣ}
    {ρ : G →ₜ* GLGeneralSymplectic l R} :
    HasSimilitudeCharacter χ ρ ↔ (continuousMultiplier l R).comp ρ = χ := by
  simp only [hasSimilitudeCharacter_iff, DFunLike.ext_iff, ContinuousMonoidHom.coe_comp,
    Function.comp_apply, continuousMultiplier_apply]

/-- For nonempty $l$, `siegelRepresentation l χ` has similitude character $\chi$. -/
theorem hasSimilitudeCharacter_siegelRepresentation [Nonempty l] (χ : G →ₜ* Rˣ) :
    HasSimilitudeCharacter χ (siegelRepresentation l χ) :=
  fun g ↦ by simp

end SiegelLemmas

end TopologicalRingRepresentations

section TopologicalAbelianization

section CommutatorContainment

variable {G l R : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [DecidableEq l] [Fintype l] [Nonempty l] [CommRing R] [TopologicalSpace R] [T2Space R]
  {χ : G →ₜ* Rˣ} {ρ : G →ₜ* GLGeneralSymplectic l R}

/-- Over a Hausdorff commutative ring $R$, a continuous similitude representation $\rho$ of a
topological group $G$ maps the topological closure of $[G, G]$ into `GLSymplectic l R`. -/
theorem HasSimilitudeCharacter.topologicalClosure_commutator_mem_GLSymplectic
    (hρ : HasSimilitudeCharacter χ ρ) {g : G}
    (hg : g ∈ (commutator G).topologicalClosure) :
    (ρ g : GL (l ⊕ l) R) ∈ GLSymplectic l R :=
  hρ.mem_GLSymplectic_iff.mpr (TopologicalAbelianization.topologicalClosure_commutator_le_ker χ hg)

end CommutatorContainment

section AbelianizationFactorization

variable {G l R : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [DecidableEq l] [Fintype l] [Nonempty l]
  [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  {χ : G →ₜ* Rˣ} {ρ : G →ₜ* GLGeneralSymplectic l R}

/-- Under `HasSimilitudeCharacter χ ρ`, lifting `(continuousMultiplier l R).comp ρ` to
`TopologicalAbelianization G` agrees with `TopologicalAbelianization.lift χ`. -/
theorem HasSimilitudeCharacter.lift_continuousMultiplier_comp (hρ : HasSimilitudeCharacter χ ρ) :
    TopologicalAbelianization.lift ((continuousMultiplier l R).comp ρ) =
      TopologicalAbelianization.lift χ :=
  congrArg TopologicalAbelianization.lift (hasSimilitudeCharacter_iff_comp.mp hρ)

/-- Under `HasSimilitudeCharacter χ ρ`, `(continuousMultiplier l R).comp ρ` factors through
`TopologicalAbelianization G` via `TopologicalAbelianization.lift χ`. -/
theorem HasSimilitudeCharacter.lift_comp_quotientMk
    (hρ : HasSimilitudeCharacter χ ρ) :
    (TopologicalAbelianization.lift χ).comp
        (Subgroup.quotientMkContinuousMonoidHom (commutator G).topologicalClosure) =
      (continuousMultiplier l R).comp ρ := by
  rw [TopologicalAbelianization.lift_comp_quotientMk, hasSimilitudeCharacter_iff_comp.mp hρ]

/-- Uniqueness of the factorization of `(continuousMultiplier l R).comp ρ` through
`TopologicalAbelianization G`. -/
theorem HasSimilitudeCharacter.eq_lift_of_comp_quotientMk (hρ : HasSimilitudeCharacter χ ρ)
    {ψ : TopologicalAbelianization G →ₜ* Rˣ}
    (hψ : ψ.comp (Subgroup.quotientMkContinuousMonoidHom (commutator G).topologicalClosure) =
      (continuousMultiplier l R).comp ρ) :
    ψ = TopologicalAbelianization.lift χ := by
  refine TopologicalAbelianization.lift_unique χ ψ fun g ↦ ?_
  have hg := DFunLike.congr_fun hψ g
  simpa only [ContinuousMonoidHom.coe_comp, Function.comp_apply,
    Subgroup.quotientMkContinuousMonoidHom_apply, continuousMultiplier_apply,
    hρ.multiplier_eq] using hg

/-- Over a Hausdorff topological commutative ring $R$, the multiplier composite
$\mu \circ \rho : G \to R^\times$ factors uniquely through `TopologicalAbelianization G`. -/
theorem HasSimilitudeCharacter.existsUnique_comp_quotientMk
    (hρ : HasSimilitudeCharacter χ ρ) :
    ∃! ψ : TopologicalAbelianization G →ₜ* Rˣ,
      ψ.comp (Subgroup.quotientMkContinuousMonoidHom (commutator G).topologicalClosure) =
        (continuousMultiplier l R).comp ρ :=
  ⟨TopologicalAbelianization.lift χ, hρ.lift_comp_quotientMk,
    fun _ hψ ↦ hρ.eq_lift_of_comp_quotientMk hψ⟩

end AbelianizationFactorization

end TopologicalAbelianization

section RepresentationWitnesses

/-- Positive witness for `HasSimilitudeCharacter`: on $(\mathbb{Z}/5\mathbb{Z})^\times$, the Siegel
representation attached to the identity character has similitude character $\mathrm{id}$. -/
theorem hasSimilitudeCharacter_zmodFive_id :
    HasSimilitudeCharacter (ContinuousMonoidHom.id (ZMod 5)ˣ)
      (siegelRepresentation (Fin 1) (ContinuousMonoidHom.id (ZMod 5)ˣ)) :=
  hasSimilitudeCharacter_siegelRepresentation (ContinuousMonoidHom.id (ZMod 5)ˣ)

/-- Negative witness for `HasSimilitudeCharacter`: on $(\mathbb{Z}/5\mathbb{Z})^\times$, the
trivial representation into $\mathrm{GSp}_2(\mathbb{Z}/5\mathbb{Z})$ does not have similitude
character $\mathrm{id}$. -/
theorem not_hasSimilitudeCharacter_zmodFive_id_one :
    ¬ HasSimilitudeCharacter (ContinuousMonoidHom.id (ZMod 5)ˣ)
      (1 : (ZMod 5)ˣ →ₜ* GLGeneralSymplectic (Fin 1) (ZMod 5)) := by
  intro h
  have htwo := h.multiplier_eq ⟨2, 3, by decide, by decide⟩
  simp only [ContinuousMonoidHom.coe_one, Pi.one_apply, map_one, ContinuousMonoidHom.coe_id,
    id_eq] at htwo
  exact absurd htwo (by decide)

end RepresentationWitnesses

/-! ### 3. Principal congruence subgroups and profinite towers -/

section PadicTower

open scoped PaperLib.SymplecticMatrix PaperLib.GLGeneralSymplectic

/-- Continuous mod-$p^k$ reduction homomorphism
$\mathrm{red}_{p^k} : \mathrm{GSp}(l \oplus l, \mathbb{Z}_p) \to
\mathrm{GSp}(l \oplus l, \mathbb{Z}/p^k\mathbb{Z})$ induced by `PadicInt.toZModPow k`. -/
@[expose] noncomputable def padicReduction (l : Type*) [DecidableEq l] [Fintype l]
    (p : ℕ) [Fact p.Prime] (k : ℕ) :
    GLGeneralSymplectic l ℤ_[p] →ₜ* GLGeneralSymplectic l (ZMod (p ^ k)) :=
  continuousMap (PadicInt.toZModPow k) (PadicInt.continuous_toZModPow k)

/-- The *principal level-$p^k$ congruence subgroup*
$\Gamma_{\mathrm{GSp}}(l, p^k) = \ker(\mathrm{red}_{p^k}) \trianglelefteq
\mathrm{GSp}(l \oplus l, \mathbb{Z}_p)$. -/
@[expose] noncomputable def padicCongruenceSubgroup (l : Type*) [DecidableEq l] [Fintype l]
    (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Subgroup (GLGeneralSymplectic l ℤ_[p]) :=
  (padicReduction l p k).toMonoidHom.ker

section PadicLemmas

variable {l : Type*} [DecidableEq l] [Fintype l] {p : ℕ} [Fact p.Prime]

/-- Definitional equality unfolding `padicReduction`. -/
theorem padicReduction_def (k : ℕ) :
    padicReduction l p k =
      continuousMap (PadicInt.toZModPow k) (PadicInt.continuous_toZModPow k) := rfl

/-- The underlying `MonoidHom` of `padicReduction l p k` is `map (PadicInt.toZModPow k)`. -/
theorem toMonoidHom_padicReduction (k : ℕ) :
    (padicReduction l p k).toMonoidHom = map (PadicInt.toZModPow k) := rfl

/-- Evaluating `padicReduction l p k` at $M$ applies `map (PadicInt.toZModPow k)`. -/
@[simp, grind =]
theorem padicReduction_apply (k : ℕ) (M : GLGeneralSymplectic l ℤ_[p]) :
    padicReduction l p k M = map (PadicInt.toZModPow k) M := rfl

/-- Transition compatibility for $k \le k'$: reducing modulo $p^{k'}$ and then along
`ZMod.castHom` modulo $p^k$ agrees with `padicReduction l p k`. -/
theorem map_castHom_comp_padicReduction {k k' : ℕ} (hk : k ≤ k') :
    (map (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)))).comp
        (padicReduction l p k').toMonoidHom =
      (padicReduction l p k).toMonoidHom := by
  rw [toMonoidHom_padicReduction, toMonoidHom_padicReduction, ← map_comp,
    PadicInt.zmod_cast_comp_toZModPow k k' hk]

/-- When $l$ is nonempty, `padicReduction` intertwines `multiplier` with unit reduction
$(\mathbb{Z}_p)^\times \to (\mathbb{Z}/p^k\mathbb{Z})^\times$. -/
theorem multiplier_padicReduction [Nonempty l] (k : ℕ) (M : GLGeneralSymplectic l ℤ_[p]) :
    multiplier l (ZMod (p ^ k)) (padicReduction l p k M) =
      Units.map (PadicInt.toZModPow k).toMonoidHom (multiplier l ℤ_[p] M) :=
  multiplier_map (PadicInt.toZModPow k) M

/-- Definitional equality unfolding `padicCongruenceSubgroup`. -/
theorem padicCongruenceSubgroup_def (k : ℕ) :
    padicCongruenceSubgroup l p k = (padicReduction l p k).toMonoidHom.ker := rfl

/-- An element $M \in \mathrm{GSp}(l \oplus l, \mathbb{Z}_p)$ lies in
`padicCongruenceSubgroup l p k` if and only if its mod-$p^k$ reduction is $1$. -/
@[simp, grind =]
theorem mem_padicCongruenceSubgroup_iff {k : ℕ} {M : GLGeneralSymplectic l ℤ_[p]} :
    M ∈ padicCongruenceSubgroup l p k ↔ map (PadicInt.toZModPow k) M = 1 := Iff.rfl

/-- Every principal congruence subgroup `padicCongruenceSubgroup l p k` is normal in
`GLGeneralSymplectic l ℤ_[p]`. -/
instance normal_padicCongruenceSubgroup (k : ℕ) :
    (padicCongruenceSubgroup l p k).Normal :=
  (padicReduction l p k).toMonoidHom.normal_ker

/-- Every principal congruence subgroup `padicCongruenceSubgroup l p k` is open in
`GLGeneralSymplectic l ℤ_[p]`. -/
theorem isOpen_padicCongruenceSubgroup (k : ℕ) :
    IsOpen (padicCongruenceSubgroup l p k : Set (GLGeneralSymplectic l ℤ_[p])) := by
  rw [padicCongruenceSubgroup_def, MonoidHom.coe_ker]
  exact (isOpen_discrete {1}).preimage (padicReduction l p k).continuous

/-- Every principal congruence subgroup `padicCongruenceSubgroup l p k` has finite index in
`GLGeneralSymplectic l ℤ_[p]`. -/
instance finiteIndex_padicCongruenceSubgroup (k : ℕ) :
    (padicCongruenceSubgroup l p k).FiniteIndex := by
  have : Finite (GLGeneralSymplectic l ℤ_[p] ⧸ padicCongruenceSubgroup l p k) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective (padicReduction l p k).toMonoidHom)
  exact Subgroup.finiteIndex_of_finite_quotient

end PadicLemmas

/-- The $p$-adic principal congruence filtration $k \mapsto \Gamma_{\mathrm{GSp}}(l, p^k)$ is
antitone: $k \le k' \implies \Gamma_{\mathrm{GSp}}(l, p^{k'}) \le \Gamma_{\mathrm{GSp}}(l, p^k)$.
-/
theorem padicCongruenceSubgroup_antitone (l : Type*) [DecidableEq l] [Fintype l]
    (p : ℕ) [Fact p.Prime] : Antitone (padicCongruenceSubgroup l p) := by
  intro k k' hk M hM
  rw [mem_padicCongruenceSubgroup_iff] at hM ⊢
  have hcomp := DFunLike.congr_fun (map_castHom_comp_padicReduction (l := l) (p := p) hk) M
  simpa only [MonoidHom.comp_apply, toMonoidHom_padicReduction, hM, map_one, eq_comm] using hcomp

/-- `GLGeneralSymplectic l ℤ_[p]` is a compact topological group. -/
theorem compactSpace_padicInt (l : Type*) [DecidableEq l] [Fintype l] (p : ℕ) [Fact p.Prime] :
    CompactSpace (GLGeneralSymplectic l ℤ_[p]) := inferInstance

/-- `GLGeneralSymplectic l ℤ_[p]` is totally disconnected. -/
theorem totallyDisconnectedSpace_padicInt (l : Type*) [DecidableEq l] [Fintype l]
    (p : ℕ) [Fact p.Prime] : TotallyDisconnectedSpace (GLGeneralSymplectic l ℤ_[p]) := inferInstance

end PadicTower

section ZHatTower

open scoped PaperLib.SymplecticMatrix PaperLib.GLGeneralSymplectic

universe u

/-- Continuous mod-$n$ reduction homomorphism
$\widehat{\mathrm{red}}_n : \mathrm{GSp}(l \oplus l, \widehat{\mathbb{Z}}) \to
\mathrm{GSp}(l \oplus l, \mathbb{Z}/n\mathbb{Z})$ induced by `TauCeti.zHat.toZMod n`. -/
@[expose] noncomputable def zHatReduction (l : Type*) [DecidableEq l] [Fintype l] (n : ℕ+) :
    GLGeneralSymplectic l (Additive zHat.{u}) →ₜ* GLGeneralSymplectic l (ZMod n) :=
  continuousMap (zHat.toZMod n) (zHat.continuous_toZMod n)

/-- Continuous $\ell$-adic component projection
$\pi_\ell : \mathrm{GSp}(l \oplus l, \widehat{\mathbb{Z}}) \to
\mathrm{GSp}(l \oplus l, \mathbb{Z}_\ell)$ induced by `TauCeti.zHat.component ℓ`. -/
@[expose] noncomputable def zHatPadicProj (l : Type*) [DecidableEq l] [Fintype l]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    GLGeneralSymplectic l (Additive zHat.{u}) →ₜ* GLGeneralSymplectic l ℤ_[ℓ] :=
  continuousMap (zHat.component ℓ) (zHat.continuous_component ℓ)

/-- The *principal level-$n$ adelic congruence subgroup*
$\widehat{\Gamma}_{\mathrm{GSp}}(l, n) = \ker(\widehat{\mathrm{red}}_n) \trianglelefteq
\mathrm{GSp}(l \oplus l, \widehat{\mathbb{Z}})$. -/
@[expose] noncomputable def zHatCongruenceSubgroup (l : Type*) [DecidableEq l] [Fintype l]
    (n : ℕ+) :
    Subgroup (GLGeneralSymplectic l (Additive zHat.{u})) :=
  (zHatReduction.{u} l n).toMonoidHom.ker

section ZHatLemmas

variable {l : Type*} [DecidableEq l] [Fintype l]

/-- Definitional equality unfolding `zHatReduction`. -/
theorem zHatReduction_def (n : ℕ+) :
    zHatReduction.{u} l n = continuousMap (zHat.toZMod n) (zHat.continuous_toZMod n) := rfl

/-- The underlying `MonoidHom` of `zHatReduction l n` is `map (zHat.toZMod n)`. -/
theorem toMonoidHom_zHatReduction (n : ℕ+) :
    (zHatReduction.{u} l n).toMonoidHom = map (zHat.toZMod n) := rfl

/-- Evaluating `zHatReduction l n` at $M$ applies `map (zHat.toZMod n)`. -/
@[simp, grind =]
theorem zHatReduction_apply (n : ℕ+) (M : GLGeneralSymplectic l (Additive zHat.{u})) :
    zHatReduction.{u} l n M = map (zHat.toZMod n) M := rfl

/-- Transition compatibility along divisibility $n \mid m$: reducing modulo $m$ and then along
`ZMod.castHom` modulo $n$ agrees with `zHatReduction l n`. -/
theorem map_castHom_comp_zHatReduction {n m : ℕ+} (h : (n : ℕ) ∣ (m : ℕ)) :
    (map (ZMod.castHom h (ZMod n))).comp (zHatReduction.{u} l m).toMonoidHom =
      (zHatReduction.{u} l n).toMonoidHom := by
  rw [toMonoidHom_zHatReduction, toMonoidHom_zHatReduction, ← map_comp,
    zHat.castHom_comp_toZMod h]

/-- When $l$ is nonempty, `zHatReduction` intertwines `multiplier` with unit reduction
$\widehat{\mathbb{Z}}^\times \to (\mathbb{Z}/n\mathbb{Z})^\times$. -/
theorem multiplier_zHatReduction [Nonempty l] (n : ℕ+)
    (M : GLGeneralSymplectic l (Additive zHat.{u})) :
    multiplier l (ZMod n) (zHatReduction.{u} l n M) =
      Units.map (zHat.toZMod n).toMonoidHom (multiplier l (Additive zHat.{u}) M) :=
  multiplier_map (zHat.toZMod n) M

/-- Definitional equality unfolding `zHatPadicProj`. -/
theorem zHatPadicProj_def (ℓ : ℕ) [Fact ℓ.Prime] :
    zHatPadicProj.{u} l ℓ = continuousMap (zHat.component ℓ) (zHat.continuous_component ℓ) := rfl

/-- The underlying `MonoidHom` of `zHatPadicProj l ℓ` is `map (zHat.component ℓ)`. -/
theorem toMonoidHom_zHatPadicProj (ℓ : ℕ) [Fact ℓ.Prime] :
    (zHatPadicProj.{u} l ℓ).toMonoidHom = map (zHat.component ℓ) := rfl

/-- Evaluating `zHatPadicProj l ℓ` at $M$ applies `map (zHat.component ℓ)`. -/
@[simp, grind =]
theorem zHatPadicProj_apply (ℓ : ℕ) [Fact ℓ.Prime]
    (M : GLGeneralSymplectic l (Additive zHat.{u})) :
    zHatPadicProj.{u} l ℓ M = map (zHat.component ℓ) M := rfl

/-- When $l$ is nonempty, `zHatPadicProj` intertwines `multiplier` with the unit projection
$\widehat{\mathbb{Z}}^\times \to \mathbb{Z}_\ell^\times$. -/
theorem multiplier_zHatPadicProj [Nonempty l] (ℓ : ℕ) [Fact ℓ.Prime]
    (M : GLGeneralSymplectic l (Additive zHat.{u})) :
    multiplier l ℤ_[ℓ] (zHatPadicProj.{u} l ℓ M) =
      Units.map (zHat.component ℓ).toMonoidHom (multiplier l (Additive zHat.{u}) M) :=
  multiplier_map (zHat.component ℓ) M

/-- Definitional equality unfolding `zHatCongruenceSubgroup`. -/
theorem zHatCongruenceSubgroup_def (n : ℕ+) :
    zHatCongruenceSubgroup.{u} l n = (zHatReduction.{u} l n).toMonoidHom.ker := rfl

/-- An element $M \in \mathrm{GSp}(l \oplus l, \widehat{\mathbb{Z}})$ lies in
`zHatCongruenceSubgroup l n` if and only if its mod-$n$ reduction is $1$. -/
@[simp, grind =]
theorem mem_zHatCongruenceSubgroup_iff {n : ℕ+}
    {M : GLGeneralSymplectic l (Additive zHat.{u})} :
    M ∈ zHatCongruenceSubgroup.{u} l n ↔ map (zHat.toZMod n) M = 1 := Iff.rfl

/-- Every adelic principal congruence subgroup `zHatCongruenceSubgroup l n` is normal in
`GLGeneralSymplectic l (Additive zHat)`. -/
instance normal_zHatCongruenceSubgroup (n : ℕ+) :
    (zHatCongruenceSubgroup.{u} l n).Normal :=
  (zHatReduction.{u} l n).toMonoidHom.normal_ker

/-- Every adelic principal congruence subgroup `zHatCongruenceSubgroup l n` is open in
`GLGeneralSymplectic l (Additive zHat)`. -/
theorem isOpen_zHatCongruenceSubgroup (n : ℕ+) :
    IsOpen (zHatCongruenceSubgroup.{u} l n : Set (GLGeneralSymplectic l (Additive zHat.{u}))) := by
  rw [zHatCongruenceSubgroup_def, MonoidHom.coe_ker]
  exact (isOpen_discrete {1}).preimage (zHatReduction.{u} l n).continuous

/-- Every adelic principal congruence subgroup `zHatCongruenceSubgroup l n` has finite index in
`GLGeneralSymplectic l (Additive zHat)`. -/
instance finiteIndex_zHatCongruenceSubgroup (n : ℕ+) :
    (zHatCongruenceSubgroup.{u} l n).FiniteIndex := by
  have : Finite (GLGeneralSymplectic l (Additive zHat.{u}) ⧸ zHatCongruenceSubgroup.{u} l n) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective (zHatReduction.{u} l n).toMonoidHom)
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Divisibility monotonicity of adelic congruence subgroups: if $n \mid m$, then
$\widehat{\Gamma}_{\mathrm{GSp}}(l, m) \le \widehat{\Gamma}_{\mathrm{GSp}}(l, n)$. -/
theorem zHatCongruenceSubgroup_le_of_dvd {n m : ℕ+} (h : (n : ℕ) ∣ (m : ℕ)) :
    zHatCongruenceSubgroup.{u} l m ≤ zHatCongruenceSubgroup.{u} l n := by
  intro M hM
  rw [mem_zHatCongruenceSubgroup_iff] at hM ⊢
  have hcomp := DFunLike.congr_fun (map_castHom_comp_zHatReduction.{u} (l := l) h) M
  simpa only [MonoidHom.comp_apply, toMonoidHom_zHatReduction, hM, map_one, eq_comm] using hcomp

end ZHatLemmas

/-- `GLGeneralSymplectic l (Additive zHat)` is a compact topological group. -/
theorem compactSpace_zHat (l : Type*) [DecidableEq l] [Fintype l] :
    CompactSpace (GLGeneralSymplectic l (Additive zHat.{u})) := inferInstance

/-- `GLGeneralSymplectic l (Additive zHat)` is totally disconnected. -/
theorem totallyDisconnectedSpace_zHat (l : Type*) [DecidableEq l] [Fintype l] :
    TotallyDisconnectedSpace (GLGeneralSymplectic l (Additive zHat.{u})) := inferInstance

/-- Compatibility between the $\ell$-adic component projection and finite-level reductions:
$\mathrm{red}_{\ell^k} \circ \pi_\ell = \widehat{\mathrm{red}}_{\ell^k}$. -/
theorem padicReduction_comp_zHatPadicProj (l : Type*) [DecidableEq l] [Fintype l]
    (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) :
    (padicReduction l ℓ k).comp (zHatPadicProj.{u} l ℓ) =
      zHatReduction.{u} l ⟨ℓ ^ k, pow_pos (Fact.out : ℓ.Prime).pos k⟩ := by
  refine ContinuousMonoidHom.ext fun M ↦ ?_
  change map (PadicInt.toZModPow k) (map (zHat.component.{u} ℓ) M) =
    map (zHat.toZMod.{u} ⟨ℓ ^ k, pow_pos (Fact.out : ℓ.Prime).pos k⟩) M
  rw [← MonoidHom.comp_apply, ← map_comp, zHat.toZModPow_comp_component.{u} ℓ k]
  rfl

/-- Preimage of the $\ell$-adic level-$\ell^k$ congruence subgroup along `zHatPadicProj` equals the
adelic level-$\ell^k$ congruence subgroup. -/
theorem comap_padicCongruenceSubgroup_zHatPadicProj (l : Type*) [DecidableEq l] [Fintype l]
    (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) :
    (padicCongruenceSubgroup l ℓ k).comap (zHatPadicProj.{u} l ℓ).toMonoidHom =
      zHatCongruenceSubgroup.{u} l ⟨ℓ ^ k, pow_pos (Fact.out : ℓ.Prime).pos k⟩ :=
  (MonoidHom.comap_ker (padicReduction l ℓ k).toMonoidHom
    (zHatPadicProj.{u} l ℓ).toMonoidHom).symm.trans <|
    congrArg MonoidHom.ker
      (congrArg ContinuousMonoidHom.toMonoidHom (padicReduction_comp_zHatPadicProj.{u} l ℓ k))

end ZHatTower

section PadicTowerWitness

/-- For every prime $p$, $1 + p$ is a unit in $\mathbb{Z}_p$. -/
theorem isUnit_one_add_padicInt (p : ℕ) [hp : Fact p.Prime] : IsUnit (1 + (p : ℤ_[p])) := by
  by_contra h
  have hdvd : (p : ℤ_[p]) ∣ 1 + (p : ℤ_[p]) :=
    (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h)
  have hdvd1 : (p : ℤ_[p]) ∣ 1 := (dvd_add_left dvd_rfl).mp hdvd
  have hz : PadicInt.toZMod (1 : ℤ_[p]) = 0 := (PadicInt.toZMod_eq_zero_iff_dvd 1).mpr hdvd1
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.out.ne_one
  exact one_ne_zero (by simpa only [map_one] using hz)

/-- The principal $1$-unit $1 + p \in \mathbb{Z}_p^\times$ for a prime $p$. -/
@[expose] noncomputable def padicOneAddPrimeUnit (p : ℕ) [Fact p.Prime] : ℤ_[p]ˣ :=
  (isUnit_one_add_padicInt p).unit

/-- Coercing `padicOneAddPrimeUnit p` to $\mathbb{Z}_p$ recovers $1 + p$. -/
@[simp, grind =]
theorem coe_padicOneAddPrimeUnit (p : ℕ) [Fact p.Prime] :
    (padicOneAddPrimeUnit p : ℤ_[p]) = 1 + (p : ℤ_[p]) :=
  (isUnit_one_add_padicInt p).unit_spec

/-- The Siegel diagonal element $s_l(1 + p) \in \mathrm{GSp}(l \oplus l, \mathbb{Z}_p)$ associated
with the unit $1 + p \in \mathbb{Z}_p^\times$. -/
@[expose] noncomputable def padicSiegelOneAddPrime (l : Type*) [DecidableEq l] [Fintype l]
    (p : ℕ) [Fact p.Prime] : GLGeneralSymplectic l ℤ_[p] :=
  siegelSection l ℤ_[p] (padicOneAddPrimeUnit p)

/-- Definitional equality unfolding `padicSiegelOneAddPrime`. -/
theorem padicSiegelOneAddPrime_def (l : Type*) [DecidableEq l] [Fintype l]
    (p : ℕ) [Fact p.Prime] :
    padicSiegelOneAddPrime l p = siegelSection l ℤ_[p] (padicOneAddPrimeUnit p) := rfl

/-- For every prime $p$, $s_l(1 + p)$ lies in the level-$p^1$ congruence subgroup
$\Gamma_{\mathrm{GSp}}(l, p^1)$. -/
theorem padicSiegelOneAddPrime_mem_padicCongruenceSubgroup_one
    (l : Type*) [DecidableEq l] [Fintype l] (p : ℕ) [Fact p.Prime] :
    padicSiegelOneAddPrime l p ∈ padicCongruenceSubgroup l p 1 := by
  rw [mem_padicCongruenceSubgroup_iff, padicSiegelOneAddPrime_def, map_siegelSection]
  have hu : Units.map (PadicInt.toZModPow 1).toMonoidHom (padicOneAddPrimeUnit p) = 1 := by
    ext
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      coe_padicOneAddPrimeUnit, map_add, map_one, map_natCast, Units.val_one, add_eq_left,
      ZMod.natCast_eq_zero_iff, pow_one, dvd_rfl]
  rw [hu, map_one]

/-- When $l$ is nonempty, for every prime $p$, $s_l(1 + p)$ does not lie in the level-$p^2$
congruence subgroup $\Gamma_{\mathrm{GSp}}(l, p^2)$. -/
theorem padicSiegelOneAddPrime_not_mem_padicCongruenceSubgroup_two
    (l : Type*) [DecidableEq l] [Fintype l] [Nonempty l] (p : ℕ) [hp : Fact p.Prime] :
    padicSiegelOneAddPrime l p ∉ padicCongruenceSubgroup l p 2 := by
  intro h
  rw [mem_padicCongruenceSubgroup_iff, padicSiegelOneAddPrime_def, map_siegelSection] at h
  have hmul := congrArg (multiplier l (ZMod (p ^ 2))) h
  rw [multiplier_siegelSection, map_one] at hmul
  have hval := congrArg Units.val hmul
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    coe_padicOneAddPrimeUnit, map_add, map_one, map_natCast, Units.val_one,
    add_eq_left, ZMod.natCast_eq_zero_iff] at hval
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.out.pos hval
  have hlt : p < p ^ 2 := by
    simpa only [pow_one] using Nat.pow_lt_pow_right hp.out.one_lt one_lt_two
  exact not_lt_of_ge hle hlt

/-- Strict level inclusion $\Gamma_{\mathrm{GSp}}(l, p^2) < \Gamma_{\mathrm{GSp}}(l, p^1)$ in
`GLGeneralSymplectic l ℤ_[p]` for every prime $p$ and nonempty finite index type $l$. -/
theorem padicCongruenceSubgroup_two_lt_one
    (l : Type*) [DecidableEq l] [Fintype l] [Nonempty l] (p : ℕ) [Fact p.Prime] :
    padicCongruenceSubgroup l p 2 < padicCongruenceSubgroup l p 1 :=
  lt_of_le_of_ne (padicCongruenceSubgroup_antitone l p (by decide : 1 ≤ 2)) fun h ↦
    padicSiegelOneAddPrime_not_mem_padicCongruenceSubgroup_two l p
      (h ▸ padicSiegelOneAddPrime_mem_padicCongruenceSubgroup_one l p)

end PadicTowerWitness

end PaperLib.GLGeneralSymplectic

end
