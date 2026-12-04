module

public import PaperLib.AlgebraicGeometry.ProjectiveBundle.RuledLattice
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic

/-!
# Projection-Formula Contractions, Picard-Rank Collapse, and Surface Intersection Rigidity

Linear-algebraic and scheme-theoretic projection-formula contraction bounds together with surface
intersection-form rigidity under the Enriques–Kodaira negative-Kodaira dichotomy:

1. **Projection-formula pairings, Picard-rank-one collapse, and scheme bridge**:
   `AlgebraicGeometry.IsProjectionFormulaPair` ($B_X(\pi^* d, \gamma) = B_Y(d, \pi_* \gamma)$),
   kernel orthogonality and range exclusion on $\ker(\pi_*)$, $K$-linear independence of
   $(\pi^* d, H)$ ($d \ne 0$), the dimension drop $\dim_K N_Y + 1 \le \dim_K N_X$, base collapse
   $N_Y = \{0\}$ when $\dim_K N_X \le 1$ (forcing $b = 0$ and $f = n$), scheme-level orthogonality
   `(LineBundleClass.pullback π L).intersectionNumber K i = 0` along curves contracted through
   `Spec (.of K)`, and concrete rank-$1$ (`ℚ`) versus rank-$2$ (`ℚ × ℚ`) contraction models.
2. **Ruled canonical classes and Nakai–Moishezon numerical ampleness**:
   `AlgebraicGeometry.ProjectiveBundle.ruledCanonicalClass` ($K_{e, g} = (-2, 2 g - 2 - e)$),
   Noether's identity $I_e(K_{e, g}, K_{e, g}) = 8(1 - g)$, fiber and minimal-section adjunction,
   and `isRuledNumericallyAmple_iff_intersections` ($0 \le e$).
3. **Anticanonical degree-two surface rigidity and three-way lattice separation**:
   `IsProjectivePlaneForm`, `IsBirationalRulingFiber`, `IsRuledSurfaceForm`, and
   `IsQuadricSurfaceForm` on $(D, B, K)$, irreducible ruling fibers, ruled degree-two rigidity
   ($g = 0$, $e = 0$, $E_{\mathrm{eff}} = (0, 0)$, $A = (2, 2)$), the general dichotomy
   `IsProjectivePlaneForm B K ∨ IsQuadricSurfaceForm B K` (coordinate and intrinsic forms), and
   pairwise non-isometry separating `projPlaneBilinForm`, `ruledIntersectBilinForm e`, and
   `degTwoDelPezzoBilinForm`.

## Main declarations

- `IsProjectionFormulaPair`, `IsProjectionFormulaPair.apply_eq_zero_of_mem_ker`,
  `IsProjectionFormulaPair.notMem_range_of_apply_ne_zero`,
  `IsProjectionFormulaPair.linearIndependent_pair`, `IsProjectionFormulaPair.finrank_add_one_le`,
  `IsProjectionFormulaPair.subsingleton_of_finrank_le_one`,
  `IsProjectionFormulaPair.base_dim_eq_zero_of_finrank_le_one`,
  `intersectionNumber_pullback_eq_zero_of_factors_through_spec`, `ratRankOnePairing`,
  `ratProductPairing`.
- `ProjectiveBundle.ruledCanonicalClass`, `ProjectiveBundle.ruledIntersectBilinForm_canonical_self`,
  `ProjectiveBundle.ruledIntersectBilinForm_canonical_fibre`,
  `ProjectiveBundle.ruledIntersectBilinForm_canonical_section`,
  `ProjectiveBundle.ruledIntersectBilinForm_canonical_section_add_self`,
  `ProjectiveBundle.IsRuledNumericallyAmple`,
  `ProjectiveBundle.isRuledNumericallyAmple_iff_intersections`.
- `IsProjectivePlaneForm`, `IsBirationalRulingFiber`, `IsRuledSurfaceForm`, `IsQuadricSurfaceForm`,
  `not_two_le_and_one_le_of_anticanonical_ruling_decomp`, `ruled_anticanonical_deg_two_rigidity`,
  `anticanonical_deg_two_surface_dichotomy`, `anticanonical_deg_two_surface_dichotomy_intrinsic`,
  `projPlaneBilinForm`, `degTwoDelPezzoBilinForm`.
-/

@[expose] public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-! ### 1. Projection-Formula Contraction Pairings and Picard-Rank-One Collapse -/

section ProjectionFormulaPairings

variable {R : Type*} [CommRing R]
  {N_X C_X N_Y C_Y : Type*}
  [AddCommGroup N_X] [Module R N_X] [AddCommGroup C_X] [Module R C_X]
  [AddCommGroup N_Y] [Module R N_Y] [AddCommGroup C_Y] [Module R C_Y]

/-- A pair of $R$-linear maps `(pull : N_Y →ₗ[R] N_X, push : C_X →ₗ[R] C_Y)` satisfies the
projection formula with respect to bilinear pairings `B_X` and `B_Y` when
`B_X (pull d) γ = B_Y d (push γ)` for all `d : N_Y` and `γ : C_X`. -/
def IsProjectionFormulaPair
    (B_X : N_X →ₗ[R] C_X →ₗ[R] R) (B_Y : N_Y →ₗ[R] C_Y →ₗ[R] R)
    (pull : N_Y →ₗ[R] N_X) (push : C_X →ₗ[R] C_Y) : Prop :=
  ∀ (d : N_Y) (γ : C_X), B_X (pull d) γ = B_Y d (push γ)

/-- Definitional equality unfolding `AlgebraicGeometry.IsProjectionFormulaPair`. -/
theorem isProjectionFormulaPair_def
    (B_X : N_X →ₗ[R] C_X →ₗ[R] R) (B_Y : N_Y →ₗ[R] C_Y →ₗ[R] R)
    (pull : N_Y →ₗ[R] N_X) (push : C_X →ₗ[R] C_Y) :
    IsProjectionFormulaPair B_X B_Y pull push =
      ∀ (d : N_Y) (γ : C_X), B_X (pull d) γ = B_Y d (push γ) := rfl

/-- Characterization of `AlgebraicGeometry.IsProjectionFormulaPair` by the pointwise projection
formula `B_X (pull d) γ = B_Y d (push γ)`. -/
@[grind =]
theorem isProjectionFormulaPair_iff
    (B_X : N_X →ₗ[R] C_X →ₗ[R] R) (B_Y : N_Y →ₗ[R] C_Y →ₗ[R] R)
    (pull : N_Y →ₗ[R] N_X) (push : C_X →ₗ[R] C_Y) :
    IsProjectionFormulaPair B_X B_Y pull push ↔
      ∀ (d : N_Y) (γ : C_X), B_X (pull d) γ = B_Y d (push γ) := Iff.rfl

/-- Pointwise projection-formula identity extracted from `IsProjectionFormulaPair`. -/
theorem IsProjectionFormulaPair.apply
    {B_X : N_X →ₗ[R] C_X →ₗ[R] R} {B_Y : N_Y →ₗ[R] C_Y →ₗ[R] R}
    {pull : N_Y →ₗ[R] N_X} {push : C_X →ₗ[R] C_Y}
    (h : IsProjectionFormulaPair B_X B_Y pull push) (d : N_Y) (γ : C_X) :
    B_X (pull d) γ = B_Y d (push γ) :=
  h d γ

/-- Identity maps form a projection-formula pair for any $R$-bilinear pairing `B_X`. -/
theorem IsProjectionFormulaPair.id (B_X : N_X →ₗ[R] C_X →ₗ[R] R) :
    IsProjectionFormulaPair B_X B_X LinearMap.id LinearMap.id :=
  fun _ _ ↦ rfl

/-- Projection-formula pairs compose contravariantly in `pull` and covariantly in `push`. -/
theorem IsProjectionFormulaPair.comp
    {N_Z C_Z : Type*} [AddCommGroup N_Z] [Module R N_Z] [AddCommGroup C_Z] [Module R C_Z]
    {B_X : N_X →ₗ[R] C_X →ₗ[R] R} {B_Y : N_Y →ₗ[R] C_Y →ₗ[R] R}
    {B_Z : N_Z →ₗ[R] C_Z →ₗ[R] R}
    {pull₁ : N_Y →ₗ[R] N_X} {push₁ : C_X →ₗ[R] C_Y}
    {pull₂ : N_Z →ₗ[R] N_Y} {push₂ : C_Y →ₗ[R] C_Z}
    (h₁ : IsProjectionFormulaPair B_X B_Y pull₁ push₁)
    (h₂ : IsProjectionFormulaPair B_Y B_Z pull₂ push₂) :
    IsProjectionFormulaPair B_X B_Z (pull₁.comp pull₂) (push₂.comp push₁) :=
  fun d γ ↦ (h₁ (pull₂ d) γ).trans (h₂ d (push₁ γ))

/-- **Kernel orthogonality**: every pulled-back class `pull d` pairs to `0` against any contracted
curve class `γ ∈ LinearMap.ker push`. -/
theorem IsProjectionFormulaPair.apply_eq_zero_of_mem_ker
    {B_X : N_X →ₗ[R] C_X →ₗ[R] R} {B_Y : N_Y →ₗ[R] C_Y →ₗ[R] R}
    {pull : N_Y →ₗ[R] N_X} {push : C_X →ₗ[R] C_Y}
    (h : IsProjectionFormulaPair B_X B_Y pull push)
    (d : N_Y) {γ : C_X} (hγ : γ ∈ LinearMap.ker push) :
    B_X (pull d) γ = 0 := by
  rw [h.apply d γ, LinearMap.mem_ker.mp hγ, map_zero]

/-- **Range exclusion**: if `H : N_X` pairs nontrivially (`B_X H γ ≠ 0`) with a contracted class
`γ ∈ LinearMap.ker push`, then `H` does not lie in `LinearMap.range pull`. -/
theorem IsProjectionFormulaPair.notMem_range_of_apply_ne_zero
    {B_X : N_X →ₗ[R] C_X →ₗ[R] R} {B_Y : N_Y →ₗ[R] C_Y →ₗ[R] R}
    {pull : N_Y →ₗ[R] N_X} {push : C_X →ₗ[R] C_Y}
    (h : IsProjectionFormulaPair B_X B_Y pull push)
    {H : N_X} {γ : C_X} (hγ : γ ∈ LinearMap.ker push) (hH : B_X H γ ≠ 0) :
    H ∉ LinearMap.range pull := by
  rintro ⟨d, rfl⟩
  exact hH (h.apply_eq_zero_of_mem_ker d hγ)

end ProjectionFormulaPairings

section PicardRankCollapse

variable {K : Type*} [Field K]
  {N_X C_X N_Y C_Y : Type*}
  [AddCommGroup N_X] [Module K N_X] [AddCommGroup C_X] [Module K C_X]
  [AddCommGroup N_Y] [Module K N_Y] [AddCommGroup C_Y] [Module K C_Y]

/-- Over a field `K`, if `pull` is injective and `H : N_X` satisfies `B_X H γ ≠ 0` on a contracted
class `γ ∈ LinearMap.ker push`, then `![pull d, H]` is `K`-linearly independent for every nonzero
`d : N_Y`. -/
theorem IsProjectionFormulaPair.linearIndependent_pair
    {B_X : N_X →ₗ[K] C_X →ₗ[K] K} {B_Y : N_Y →ₗ[K] C_Y →ₗ[K] K}
    {pull : N_Y →ₗ[K] N_X} {push : C_X →ₗ[K] C_Y}
    (h : IsProjectionFormulaPair B_X B_Y pull push)
    (hpull : Function.Injective pull) {γ : C_X} (hγ : γ ∈ LinearMap.ker push)
    {H : N_X} (hH : B_X H γ ≠ 0) {d : N_Y} (hd : d ≠ 0) :
    LinearIndependent K ![pull d, H] := by
  rw [LinearIndependent.pair_iff]
  intro a c hac
  have hpair : B_X (a • pull d + c • H) γ = 0 := by rw [hac, map_zero, LinearMap.zero_apply]
  rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    h.apply_eq_zero_of_mem_ker d hγ, mul_zero, zero_add, mul_eq_zero] at hpair
  have hc : c = 0 := hpair.resolve_right hH
  subst hc
  rw [zero_smul, add_zero, smul_eq_zero] at hac
  have hpd : pull d ≠ 0 := fun h0 ↦ hd (hpull (h0.trans (map_zero pull).symm))
  exact ⟨hac.resolve_right hpd, rfl⟩

/-- **Picard-rank contraction drop**: over a field `K`, if `N_X` is finite-dimensional, `pull` is
injective, and `H : N_X` pairs nontrivially (`B_X H γ ≠ 0`) with some `γ ∈ LinearMap.ker push`,
then `N_Y` is finite-dimensional over `K` and `Module.finrank K N_Y + 1 ≤ Module.finrank K N_X`. -/
theorem IsProjectionFormulaPair.finrank_add_one_le
    {B_X : N_X →ₗ[K] C_X →ₗ[K] K} {B_Y : N_Y →ₗ[K] C_Y →ₗ[K] K}
    {pull : N_Y →ₗ[K] N_X} {push : C_X →ₗ[K] C_Y}
    [Module.Finite K N_X]
    (h : IsProjectionFormulaPair B_X B_Y pull push)
    (hpull : Function.Injective pull) {γ : C_X} (hγ : γ ∈ LinearMap.ker push)
    {H : N_X} (hH : B_X H γ ≠ 0) :
    Module.Finite K N_Y ∧ Module.finrank K N_Y + 1 ≤ Module.finrank K N_X := by
  have hfin : Module.Finite K N_Y := Module.Finite.of_injective pull hpull
  refine ⟨hfin, ?_⟩
  let φ : N_X →ₗ[K] K := B_X.flip γ
  let codRes : N_Y →ₗ[K] LinearMap.ker φ :=
    pull.codRestrict (LinearMap.ker φ) fun d ↦
      LinearMap.mem_ker.mpr (h.apply_eq_zero_of_mem_ker d hγ)
  have hinj : Function.Injective codRes := fun x y hxy ↦ hpull (congrArg Subtype.val hxy)
  have hle : Module.finrank K N_Y ≤ Module.finrank K (LinearMap.ker φ) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have hlt_sub : LinearMap.ker φ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hmem : H ∈ LinearMap.ker φ := htop ▸ Submodule.mem_top
    exact hH (LinearMap.mem_ker.mp hmem)
  have hlt : Module.finrank K (LinearMap.ker φ) < Module.finrank K N_X := by
    simpa [finrank_top] using Submodule.finrank_lt_finrank_of_lt hlt_sub
  omega

/-- **Picard-rank-one base collapse**: if `Module.finrank K N_X ≤ 1`, `pull` is injective, and some
contracted class `γ ∈ LinearMap.ker push` satisfies `B_X H γ ≠ 0`, then `N_Y` is a subsingleton. -/
theorem IsProjectionFormulaPair.subsingleton_of_finrank_le_one
    {B_X : N_X →ₗ[K] C_X →ₗ[K] K} {B_Y : N_Y →ₗ[K] C_Y →ₗ[K] K}
    {pull : N_Y →ₗ[K] N_X} {push : C_X →ₗ[K] C_Y}
    [Module.Finite K N_X]
    (h : IsProjectionFormulaPair B_X B_Y pull push)
    (hpull : Function.Injective pull) {γ : C_X} (hγ : γ ∈ LinearMap.ker push)
    {H : N_X} (hH : B_X H γ ≠ 0) (hrk : Module.finrank K N_X ≤ 1) :
    Subsingleton N_Y := by
  obtain ⟨hfin, hdim⟩ := h.finrank_add_one_le hpull hγ hH
  have hzero : Module.finrank K N_Y = 0 := by omega
  exact (Module.finrank_zero_iff (R := K) (M := N_Y)).mp hzero

/-- Elementwise zero form of Picard-rank-one base collapse: under `Module.finrank K N_X ≤ 1`, every
`d : N_Y` equals `0`. -/
theorem IsProjectionFormulaPair.eq_zero_of_finrank_le_one
    {B_X : N_X →ₗ[K] C_X →ₗ[K] K} {B_Y : N_Y →ₗ[K] C_Y →ₗ[K] K}
    {pull : N_Y →ₗ[K] N_X} {push : C_X →ₗ[K] C_Y}
    [Module.Finite K N_X]
    (h : IsProjectionFormulaPair B_X B_Y pull push)
    (hpull : Function.Injective pull) {γ : C_X} (hγ : γ ∈ LinearMap.ker push)
    {H : N_X} (hH : B_X H γ ≠ 0) (hrk : Module.finrank K N_X ≤ 1) (d : N_Y) :
    d = 0 :=
  have := h.subsingleton_of_finrank_le_one hpull hγ hH hrk
  Subsingleton.elim d 0

/-- **Fiber-dimension collapse corollary**: under the hypotheses of Picard-rank-one base collapse,
if positive base dimension `1 ≤ b` supplies a nonzero class in `N_Y` and `b + f = n`, then `b = 0`
and `f = n`. -/
theorem IsProjectionFormulaPair.base_dim_eq_zero_of_finrank_le_one
    {B_X : N_X →ₗ[K] C_X →ₗ[K] K} {B_Y : N_Y →ₗ[K] C_Y →ₗ[K] K}
    {pull : N_Y →ₗ[K] N_X} {push : C_X →ₗ[K] C_Y}
    [Module.Finite K N_X]
    (h : IsProjectionFormulaPair B_X B_Y pull push)
    (hpull : Function.Injective pull) {γ : C_X} (hγ : γ ∈ LinearMap.ker push)
    {H : N_X} (hH : B_X H γ ≠ 0) (hrk : Module.finrank K N_X ≤ 1)
    {b f n : ℕ} (hpol : 1 ≤ b → ∃ d : N_Y, d ≠ 0) (hadd : b + f = n) :
    b = 0 ∧ f = n := by
  have hb : b = 0 := by
    by_contra hb0
    obtain ⟨d, hd⟩ := hpol (Nat.one_le_iff_ne_zero.mpr hb0)
    exact hd (h.eq_zero_of_finrank_le_one hpull hγ hH hrk d)
  exact ⟨hb, by omega⟩

end PicardRankCollapse

section SchemeContractedCurveAndModels

/-- **Scheme-level contracted-curve orthogonality**: for any scheme `C` over `Spec (.of K)` (in
particular any proper curve over `K`) with morphisms `i : C ⟶ X` and `π : X ⟶ Y` such that `i ≫ π`
factors through `C ↘ Spec (.of K)` followed by a point `s : Spec (.of K) ⟶ Y`, every line-bundle
class `L : LineBundleClass Y` satisfies `(LineBundleClass.pullback π L).intersectionNumber K i = 0`.
-/
theorem intersectionNumber_pullback_eq_zero_of_factors_through_spec
    (K : Type u) [Field K] {X Y C : Scheme.{u}} [C.Over (Spec (.of K))]
    (i : C ⟶ X) (π : X ⟶ Y) (s : Spec (.of K) ⟶ Y)
    (hfac : i ≫ π = (C ↘ Spec (.of K)) ≫ s) (L : LineBundleClass Y) :
    (LineBundleClass.pullback π L).intersectionNumber K i = 0 := by
  rw [LineBundleClass.intersectionNumber_pullback]
  exact LineBundleClass.intersectionNumber_eq_zero_of_eq_comp K (i ≫ π)
    (C ↘ Spec (.of K)) s hfac IsLocalRing.specializes_closedPoint L

/-- Standard rank-one multiplication pairing `(x, y) ↦ x * y` on `ℚ`. -/
def ratRankOnePairing : LinearMap.BilinForm ℚ ℚ := LinearMap.mul ℚ ℚ

/-- Definitional equality for `AlgebraicGeometry.ratRankOnePairing`. -/
theorem ratRankOnePairing_def : ratRankOnePairing = LinearMap.mul ℚ ℚ := rfl

/-- Pointwise evaluation of `AlgebraicGeometry.ratRankOnePairing`. -/
@[simp, grind =] theorem ratRankOnePairing_apply (x y : ℚ) : ratRankOnePairing x y = x * y := rfl

/-- Rank-one contraction model over `ℚ` collapsing `N_X = ℚ` onto a trivial base `N_Y = PUnit`. -/
theorem isProjectionFormulaPair_ratRankOne :
    IsProjectionFormulaPair ratRankOnePairing (0 : PUnit →ₗ[ℚ] PUnit →ₗ[ℚ] ℚ)
      (0 : PUnit →ₗ[ℚ] ℚ) (0 : ℚ →ₗ[ℚ] PUnit) :=
  fun _ _ ↦ by simp

/-- On the rank-one `ℚ` contraction model (`Module.finrank ℚ ℚ = 1`), any injective pullback into
`ℚ` with contracted curve `γ = 1` and ample class `H = 1` forces `Subsingleton N_Y`. -/
theorem subsingleton_base_of_ratRankOne
    {N_Y C_Y : Type*} [AddCommGroup N_Y] [Module ℚ N_Y] [AddCommGroup C_Y] [Module ℚ C_Y]
    {B_Y : N_Y →ₗ[ℚ] C_Y →ₗ[ℚ] ℚ} {pull : N_Y →ₗ[ℚ] ℚ} {push : ℚ →ₗ[ℚ] C_Y}
    (h : IsProjectionFormulaPair ratRankOnePairing B_Y pull push)
    (hpull : Function.Injective pull) (hker : (1 : ℚ) ∈ LinearMap.ker push) :
    Subsingleton N_Y ∧ Module.finrank ℚ ℚ = 1 :=
  ⟨h.subsingleton_of_finrank_le_one hpull hker (H := 1) (by simp) (by simp), Module.finrank_self ℚ⟩

/-- Coordinate dot-product pairing `((a₁, a₂), (c₁, c₂)) ↦ a₁ * c₁ + a₂ * c₂` on `ℚ × ℚ`. -/
def ratProductPairing : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun p q ↦ p.1 * q.1 + p.2 * q.2)
    (fun p₁ p₂ q ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun r p q ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun p q₁ q₂ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun r p q ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- Definitional equality for `AlgebraicGeometry.ratProductPairing`. -/
theorem ratProductPairing_def :
    ratProductPairing =
      LinearMap.mk₂ ℚ (fun p q ↦ p.1 * q.1 + p.2 * q.2)
        (fun p₁ p₂ q ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
        (fun r p q ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
        (fun p q₁ q₂ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
        (fun r p q ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring) := rfl

/-- Pointwise evaluation of `AlgebraicGeometry.ratProductPairing`. -/
@[simp, grind =] theorem ratProductPairing_apply (p q : ℚ × ℚ) :
    ratProductPairing p q = p.1 * q.1 + p.2 * q.2 := rfl

/-- First-factor pullback `d ↦ (d, 0)` from `ℚ` into `ℚ × ℚ`. -/
def ratProductPull : ℚ →ₗ[ℚ] ℚ × ℚ := LinearMap.inl ℚ ℚ ℚ

/-- Definitional equality for `AlgebraicGeometry.ratProductPull`. -/
theorem ratProductPull_def : ratProductPull = LinearMap.inl ℚ ℚ ℚ := rfl

/-- Pointwise evaluation of `AlgebraicGeometry.ratProductPull`. -/
@[simp, grind =] theorem ratProductPull_apply (d : ℚ) : ratProductPull d = (d, 0) := rfl

/-- First-factor pushforward `(c₁, c₂) ↦ c₁` from `ℚ × ℚ` onto `ℚ`. -/
def ratProductPush : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ

/-- Definitional equality for `AlgebraicGeometry.ratProductPush`. -/
theorem ratProductPush_def : ratProductPush = LinearMap.fst ℚ ℚ ℚ := rfl

/-- Pointwise evaluation of `AlgebraicGeometry.ratProductPush`. -/
@[simp, grind =] theorem ratProductPush_apply (c : ℚ × ℚ) : ratProductPush c = c.1 := rfl

/-- The product projection maps `(ratProductPull, ratProductPush)` satisfy `IsProjectionFormulaPair`
between `ratProductPairing` on `ℚ × ℚ` and `ratRankOnePairing` on `ℚ`. -/
theorem isProjectionFormulaPair_ratProduct :
    IsProjectionFormulaPair ratProductPairing ratRankOnePairing ratProductPull ratProductPush :=
  fun d c ↦ by simp

/-- Sharpness of `finrank_add_one_le` on `N_X = ℚ × ℚ` and `N_Y = ℚ` (`Nontrivial`): `pull` is
injective, `γ = (0, 1) ∈ ker push`, `B_X (1, 1) γ = 1 ≠ 0`, and
`finrank ℚ ℚ + 1 = 2 = finrank ℚ (ℚ × ℚ)`. -/
theorem finrank_ratProduct_collapse_sharp :
    Nontrivial ℚ ∧
      Function.Injective ratProductPull ∧
      ((0 : ℚ), (1 : ℚ)) ∈ LinearMap.ker ratProductPush ∧
      ratProductPairing (1, 1) (0, 1) = 1 ∧
      LinearIndependent ℚ ![ratProductPull 1, ((1 : ℚ), (1 : ℚ))] ∧
      Module.finrank ℚ ℚ + 1 = 2 ∧
      Module.finrank ℚ (ℚ × ℚ) = 2 := by
  refine ⟨inferInstance, fun x y h ↦ congrArg Prod.fst h, by simp, by simp, ?_, by simp,
    by simp [Module.finrank_prod]⟩
  exact isProjectionFormulaPair_ratProduct.linearIndependent_pair
    (fun x y h ↦ congrArg Prod.fst h) (γ := (0, 1)) (by simp) (H := (1, 1)) (by simp) one_ne_zero

/-- Non-vacuity and non-tautology witness for `IsProjectionFormulaPair` on nontrivial `ℚ`-modules
`N_X = C_X = ℚ × ℚ` and `N_Y = C_Y = ℚ`. -/
theorem exists_isProjectionFormulaPair_and_not_rat :
    (∃ (pull : ℚ →ₗ[ℚ] ℚ × ℚ) (push : ℚ × ℚ →ₗ[ℚ] ℚ),
      IsProjectionFormulaPair ratProductPairing ratRankOnePairing pull push) ∧
    (∃ (pull : ℚ →ₗ[ℚ] ℚ × ℚ) (push : ℚ × ℚ →ₗ[ℚ] ℚ),
      ¬ IsProjectionFormulaPair ratProductPairing ratRankOnePairing pull push) := by
  refine ⟨⟨ratProductPull, ratProductPush, isProjectionFormulaPair_ratProduct⟩,
    ⟨ratProductPull, LinearMap.snd ℚ ℚ ℚ, fun h ↦ ?_⟩⟩
  have h1 := h 1 (1, 0)
  norm_num at h1

end SchemeContractedCurveAndModels

/-! ### 2. Ruled Canonical Classes and the Nakai–Moishezon Ampleness Criterion -/

namespace ProjectiveBundle

section RuledCanonical

variable {R : Type*} [CommRing R]

/-- Ruled canonical class $K_{e, g} = (-2, 2 g - 2 - e)$ in the rank-two ruled numerical module
$R \times R$ of invariant $e$ and base genus parameter $g$. -/
def ruledCanonicalClass (e g : R) : R × R := (-2, 2 * g - 2 - e)

/-- Definitional formula for `AlgebraicGeometry.ProjectiveBundle.ruledCanonicalClass`. -/
theorem ruledCanonicalClass_def (e g : R) : ruledCanonicalClass e g = (-2, 2 * g - 2 - e) := rfl

/-- First coordinate of `AlgebraicGeometry.ProjectiveBundle.ruledCanonicalClass`. -/
@[simp, grind =] theorem ruledCanonicalClass_fst (e g : R) : (ruledCanonicalClass e g).1 = -2 := rfl

/-- Second coordinate of `AlgebraicGeometry.ProjectiveBundle.ruledCanonicalClass`. -/
@[simp, grind =] theorem ruledCanonicalClass_snd (e g : R) :
    (ruledCanonicalClass e g).2 = 2 * g - 2 - e := rfl

/-- Anticanonical class $-K_{e, g} = (2, 2 - 2 g + e)$ in $R \times R$. -/
theorem neg_ruledCanonicalClass (e g : R) :
    -ruledCanonicalClass e g = (2, 2 - 2 * g + e) := by
  ext
  · simp
  · simp only [Prod.snd_neg, ruledCanonicalClass_snd]; ring

/-- **Noether self-intersection identity** on ruled numerical lattices:
$I_e(K_{e, g}, K_{e, g}) = 8(1 - g)$. -/
theorem ruledIntersectBilinForm_canonical_self (e g : R) :
    ruledIntersectBilinForm e (ruledCanonicalClass e g) (ruledCanonicalClass e g) =
      8 * (1 - g) := by
  simp only [ruledIntersectBilinForm_apply, ruledCanonicalClass_fst, ruledCanonicalClass_snd]
  ring

/-- **Fiber adjunction identity** on ruled numerical lattices: $I_e(K_{e, g}, F) = -2$. -/
theorem ruledIntersectBilinForm_canonical_fibre (e g : R) :
    ruledIntersectBilinForm e (ruledCanonicalClass e g) ruledFibreClass = -2 := by
  simp only [ruledIntersectBilinForm_apply, ruledCanonicalClass_fst, ruledCanonicalClass_snd,
    ruledFibreClass_fst, ruledFibreClass_snd]
  ring

/-- Canonical intersection against the minimal section $C_0 = (1, 0)$:
$I_e(K_{e, g}, C_0) = 2 g - 2 + e$. -/
theorem ruledIntersectBilinForm_canonical_section (e g : R) :
    ruledIntersectBilinForm e (ruledCanonicalClass e g) ruledSectionClass = 2 * g - 2 + e := by
  simp only [ruledIntersectBilinForm_apply, ruledCanonicalClass_fst, ruledCanonicalClass_snd,
    ruledSectionClass_fst, ruledSectionClass_snd]
  ring

/-- **Minimal-section adjunction identity**:
$I_e(K_{e, g}, C_0) + I_e(C_0, C_0) = 2 g - 2$. -/
theorem ruledIntersectBilinForm_canonical_section_add_self (e g : R) :
    ruledIntersectBilinForm e (ruledCanonicalClass e g) ruledSectionClass +
      ruledIntersectBilinForm e ruledSectionClass ruledSectionClass = 2 * g - 2 := by
  rw [ruledIntersectBilinForm_canonical_section]
  simp only [ruledIntersectBilinForm_apply, ruledSectionClass_fst, ruledSectionClass_snd]
  ring

end RuledCanonical

section RuledAmpleDef

variable {R : Type*} [CommRing R] [LinearOrder R]

/-- Numerical ampleness predicate $0 < p_1 \land e p_1 < p_2$ on the ruled numerical module
$R \times R$ of invariant $e$. -/
def IsRuledNumericallyAmple (e : R) (p : R × R) : Prop := 0 < p.1 ∧ e * p.1 < p.2

/-- Definitional equality unfolding
`AlgebraicGeometry.ProjectiveBundle.IsRuledNumericallyAmple`. -/
theorem isRuledNumericallyAmple_def (e : R) (p : R × R) :
    IsRuledNumericallyAmple e p = (0 < p.1 ∧ e * p.1 < p.2) := rfl

/-- Coordinate characterization of
`AlgebraicGeometry.ProjectiveBundle.IsRuledNumericallyAmple`. -/
@[grind =]
theorem isRuledNumericallyAmple_iff (e : R) (p : R × R) :
    IsRuledNumericallyAmple e p ↔ 0 < p.1 ∧ e * p.1 < p.2 := Iff.rfl

end RuledAmpleDef

section NakaiMoishezon

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Ruled Nakai–Moishezon numerical ampleness criterion**: over a strictly ordered commutative
ring $R$ with $0 \le e$, a class $p \in R \times R$ satisfies `IsRuledNumericallyAmple e p` if and
only if $0 < I_e(p, F)$, $0 < I_e(p, C_0)$, and $0 < I_e(p, p)$. -/
theorem isRuledNumericallyAmple_iff_intersections {e : R} (he : 0 ≤ e) (p : R × R) :
    IsRuledNumericallyAmple e p ↔
      0 < ruledIntersectBilinForm e p ruledFibreClass ∧
      0 < ruledIntersectBilinForm e p ruledSectionClass ∧
      0 < ruledIntersectBilinForm e p p := by
  have hf : ruledIntersectBilinForm e p ruledFibreClass = p.1 := by simp
  have hs : ruledIntersectBilinForm e p ruledSectionClass = p.2 - e * p.1 := by
    simp only [ruledIntersectBilinForm_apply, ruledSectionClass_fst, ruledSectionClass_snd]; ring
  rw [isRuledNumericallyAmple_iff, hf, hs]
  refine ⟨fun ⟨hp1, hp2⟩ ↦ ⟨hp1, sub_pos.mpr hp2, ?_⟩,
    fun ⟨hp1, hspos, _⟩ ↦ ⟨hp1, sub_pos.mp hspos⟩⟩
  have hsub : 0 < p.2 - e * p.1 := sub_pos.mpr hp2
  have hb : 0 < p.2 := lt_of_le_of_lt (mul_nonneg he hp1.le) hp2
  have hdecomp : ruledIntersectBilinForm e p p = p.1 * (p.2 - e * p.1) + p.1 * p.2 := by
    simp only [ruledIntersectBilinForm_apply]; ring
  rw [hdecomp]
  exact add_pos (mul_pos hp1 hsub) (mul_pos hp1 hb)

/-- Positive and negative witnesses for `IsRuledNumericallyAmple` on $\mathbb{Z} \times \mathbb{Z}$
for every invariant $e \in \mathbb{Z}$. -/
theorem exists_isRuledNumericallyAmple_and_not_int (e : ℤ) :
    (∃ p : ℤ × ℤ, IsRuledNumericallyAmple e p) ∧
    (∃ p : ℤ × ℤ, ¬ IsRuledNumericallyAmple e p) :=
  ⟨⟨(1, e + 1), by simp [isRuledNumericallyAmple_iff]⟩,
    ⟨ruledFibreClass, by simp [isRuledNumericallyAmple_iff]⟩⟩

end NakaiMoishezon

end ProjectiveBundle

/-! ### 3. Surface Intersection Rigidity and Three-Way Lattice Separation -/

section SurfaceIntersectionForms

variable {D : Type*} [AddCommGroup D] (B : LinearMap.BilinForm ℤ D) (K : D)

/-- A triple `(D, B, K)` has projective-plane intersection form ($\mathbb{P}^2$) when there exists
an additive equivalence `φ : D ≃+ ℤ` carrying `B` to multiplication and `K` to `-3`. -/
def IsProjectivePlaneForm : Prop :=
  ∃ φ : D ≃+ ℤ, (∀ x y : D, B x y = φ x * φ y) ∧ φ K = -3

/-- Definitional equality unfolding `AlgebraicGeometry.IsProjectivePlaneForm`. -/
theorem isProjectivePlaneForm_def :
    IsProjectivePlaneForm B K =
      ∃ φ : D ≃+ ℤ, (∀ x y : D, B x y = φ x * φ y) ∧ φ K = -3 := rfl

/-- Characterization of `AlgebraicGeometry.IsProjectivePlaneForm` by an isometry to
$(\mathbb{Z}, (x, y) \mapsto x y, -3)$. -/
@[grind =]
theorem isProjectivePlaneForm_iff :
    IsProjectivePlaneForm B K ↔
      ∃ φ : D ≃+ ℤ, (∀ x y : D, B x y = φ x * φ y) ∧ φ K = -3 := Iff.rfl

/-- A class `f : D` is a birational ruling fiber for `(B, K)` when `B f f = 0` and `B K f = -2`. -/
def IsBirationalRulingFiber (f : D) : Prop := B f f = 0 ∧ B K f = -2

/-- Definitional equality unfolding `AlgebraicGeometry.IsBirationalRulingFiber`. -/
theorem isBirationalRulingFiber_def (f : D) :
    IsBirationalRulingFiber B K f = (B f f = 0 ∧ B K f = -2) := rfl

/-- Intersection-pairing characterization of `AlgebraicGeometry.IsBirationalRulingFiber`. -/
@[grind =]
theorem isBirationalRulingFiber_iff (f : D) :
    IsBirationalRulingFiber B K f ↔ B f f = 0 ∧ B K f = -2 := Iff.rfl

/-- A triple `(D, B, K)` has ruled-surface intersection form of invariant `(e, g)` ($e \in
\mathbb{Z}$, $g \in \mathbb{N}$) when there exists an additive equivalence `ψ : D ≃+ ℤ × ℤ`
carrying `B` to `ruledIntersectBilinForm e` and `K` to `ruledCanonicalClass e (g : ℤ)`. -/
def IsRuledSurfaceForm (e : ℤ) (g : ℕ) : Prop :=
  ∃ ψ : D ≃+ ℤ × ℤ,
    (∀ x y : D, B x y = ProjectiveBundle.ruledIntersectBilinForm e (ψ x) (ψ y)) ∧
    ψ K = ProjectiveBundle.ruledCanonicalClass e (g : ℤ)

/-- Definitional equality unfolding `AlgebraicGeometry.IsRuledSurfaceForm`. -/
theorem isRuledSurfaceForm_def (e : ℤ) (g : ℕ) :
    IsRuledSurfaceForm B K e g =
      ∃ ψ : D ≃+ ℤ × ℤ,
        (∀ x y : D, B x y = ProjectiveBundle.ruledIntersectBilinForm e (ψ x) (ψ y)) ∧
        ψ K = ProjectiveBundle.ruledCanonicalClass e (g : ℤ) := rfl

/-- Characterization of `AlgebraicGeometry.IsRuledSurfaceForm` by an isometry to
$(\mathbb{Z} \times \mathbb{Z}, I_e, K_{e, g})$. -/
@[grind =]
theorem isRuledSurfaceForm_iff (e : ℤ) (g : ℕ) :
    IsRuledSurfaceForm B K e g ↔
      ∃ ψ : D ≃+ ℤ × ℤ,
        (∀ x y : D, B x y = ProjectiveBundle.ruledIntersectBilinForm e (ψ x) (ψ y)) ∧
        ψ K = ProjectiveBundle.ruledCanonicalClass e (g : ℤ) := Iff.rfl

/-- A triple `(D, B, K)` has quadric-surface intersection form ($\mathbb{F}_0 \cong \mathbb{P}^1
\times \mathbb{P}^1$) when it has ruled-surface form with `e = 0` and `g = 0`. -/
def IsQuadricSurfaceForm : Prop := IsRuledSurfaceForm B K 0 0

/-- Definitional equality unfolding `AlgebraicGeometry.IsQuadricSurfaceForm`. -/
theorem isQuadricSurfaceForm_def : IsQuadricSurfaceForm B K = IsRuledSurfaceForm B K 0 0 := rfl

/-- Equivalence identifying `AlgebraicGeometry.IsQuadricSurfaceForm` with
`IsRuledSurfaceForm B K 0 0`. -/
@[grind =]
theorem isQuadricSurfaceForm_iff :
    IsQuadricSurfaceForm B K ↔ IsRuledSurfaceForm B K 0 0 := Iff.rfl

end SurfaceIntersectionForms

section SurfaceRigidity

variable {D : Type*} [AddCommGroup D]

/-- **Irreducible ruling fiber lemma**: if `B K f = -2`, `-K = A + E_eff`, and `0 ≤ B E_eff f`, then
no decomposition `f = e₁ + e₂` can satisfy both `2 ≤ B A e₁` and `1 ≤ B A e₂`. -/
theorem not_two_le_and_one_le_of_anticanonical_ruling_decomp
    {B : LinearMap.BilinForm ℤ D} {K f A E_eff e₁ e₂ : D}
    (hKf : B K f = -2) (hanti : -K = A + E_eff) (hE : 0 ≤ B E_eff f) (hf : f = e₁ + e₂) :
    ¬ (2 ≤ B A e₁ ∧ 1 ≤ B A e₂) := by
  rintro ⟨h₁, h₂⟩
  have hpair : B (-K) f = B A e₁ + B A e₂ + B E_eff f := by
    calc
      B (-K) f = B (A + E_eff) f := by rw [hanti]
      _ = B A f + B E_eff f := by simp
      _ = B A (e₁ + e₂) + B E_eff f := by rw [hf]
      _ = B A e₁ + B A e₂ + B E_eff f := by simp [add_assoc]
  have hneg : B (-K) f = 2 := by simp [hKf]
  omega

/-- Specialization of `not_two_le_and_one_le_of_anticanonical_ruling_decomp` to any
`IsBirationalRulingFiber B K f`. -/
theorem IsBirationalRulingFiber.not_two_le_and_one_le_of_anticanonical_decomp
    {B : LinearMap.BilinForm ℤ D} {K f A E_eff e₁ e₂ : D}
    (hrul : IsBirationalRulingFiber B K f) (hanti : -K = A + E_eff) (hE : 0 ≤ B E_eff f)
    (hf : f = e₁ + e₂) :
    ¬ (2 ≤ B A e₁ ∧ 1 ≤ B A e₂) :=
  not_two_le_and_one_le_of_anticanonical_ruling_decomp hrul.2 hanti hE hf

/-- **Ruled anticanonical degree-two rigidity**: on `ℤ × ℤ` with `0 ≤ e` and `g : ℕ`, if
`-ruledCanonicalClass e (g : ℤ) = A + E_eff` with `IsRuledNumericallyAmple e A`,
`2 ≤ I_e(A, F)`, `(g = 0 → 2 ≤ I_e(A, C_0))`, and `0 ≤ E_eff.1 ∧ 0 ≤ E_eff.2`, then
`g = 0 ∧ e = 0 ∧ E_eff = (0, 0) ∧ A = (2, 2)`. -/
theorem ruled_anticanonical_deg_two_rigidity
    {e : ℤ} {g : ℕ} {A E_eff : ℤ × ℤ} (he : 0 ≤ e)
    (hanti : -ProjectiveBundle.ruledCanonicalClass e (g : ℤ) = A + E_eff)
    (hamp : ProjectiveBundle.IsRuledNumericallyAmple e A)
    (hAF : 2 ≤ ProjectiveBundle.ruledIntersectBilinForm e A ProjectiveBundle.ruledFibreClass)
    (hAC : g = 0 →
      2 ≤ ProjectiveBundle.ruledIntersectBilinForm e A ProjectiveBundle.ruledSectionClass)
    (hE : 0 ≤ E_eff.1 ∧ 0 ≤ E_eff.2) :
    g = 0 ∧ e = 0 ∧ E_eff = (0, 0) ∧ A = (2, 2) := by
  rw [ProjectiveBundle.neg_ruledCanonicalClass] at hanti
  have h1 : (2 : ℤ) = A.1 + E_eff.1 := congrArg Prod.fst hanti
  have h2 : 2 - 2 * (g : ℤ) + e = A.2 + E_eff.2 := congrArg Prod.snd hanti
  have hAF' : 2 ≤ A.1 := by simpa using hAF
  rcases hE with ⟨hE1, hE2⟩
  have hA1 : A.1 = 2 := by omega
  have hE1_eq : E_eff.1 = 0 := by omega
  have hamp2 : 2 * e < A.2 := by
    have hlt := hamp.2
    rw [hA1, mul_comm] at hlt
    exact hlt
  have hg0 : g = 0 := by omega
  have hAC2 : 2 ≤ A.2 - 2 * e := by
    have hsec := hAC hg0
    simp only [ProjectiveBundle.ruledIntersectBilinForm_apply,
      ProjectiveBundle.ruledSectionClass_fst, ProjectiveBundle.ruledSectionClass_snd] at hsec
    rw [hA1] at hsec
    linarith
  have he0 : e = 0 := by omega
  have hE2_eq : E_eff.2 = 0 := by omega
  have hA2 : A.2 = 2 := by omega
  exact ⟨hg0, he0, Prod.ext hE1_eq hE2_eq, Prod.ext hA1 hA2⟩

/-- **General `(D, B, K)` anticanonical degree-two dichotomy (coordinate form)**: if `(D, B, K)`
either has projective-plane form or admits an additive equivalence `ψ : D ≃+ ℤ × ℤ` witnessing
`IsRuledSurfaceForm B K e g` (`0 ≤ e`, `g : ℕ`) under which `-K = A + E_eff` satisfies the
degree-two ampleness and effective bounds, then `IsProjectivePlaneForm B K ∨
IsQuadricSurfaceForm B K`. -/
theorem anticanonical_deg_two_surface_dichotomy
    {B : LinearMap.BilinForm ℤ D} {K : D}
    (h : IsProjectivePlaneForm B K ∨
      ∃ (e : ℤ) (g : ℕ) (ψ : D ≃+ ℤ × ℤ) (A E_eff : D),
        0 ≤ e ∧
        (∀ x y : D, B x y = ProjectiveBundle.ruledIntersectBilinForm e (ψ x) (ψ y)) ∧
        ψ K = ProjectiveBundle.ruledCanonicalClass e (g : ℤ) ∧
        -K = A + E_eff ∧
        ProjectiveBundle.IsRuledNumericallyAmple e (ψ A) ∧
        2 ≤ ProjectiveBundle.ruledIntersectBilinForm e (ψ A) ProjectiveBundle.ruledFibreClass ∧
        (g = 0 →
          2 ≤ ProjectiveBundle.ruledIntersectBilinForm e (ψ A) ProjectiveBundle.ruledSectionClass) ∧
        0 ≤ (ψ E_eff).1 ∧ 0 ≤ (ψ E_eff).2) :
    IsProjectivePlaneForm B K ∨ IsQuadricSurfaceForm B K := by
  rcases h with hP2 | ⟨e, g, ψ, A, E_eff, he, hB, hK, hanti, hamp, hAF, hAC, hE1, hE2⟩
  · exact Or.inl hP2
  · right
    have hanti_ψ : -ProjectiveBundle.ruledCanonicalClass e (g : ℤ) = ψ A + ψ E_eff := by
      rw [← hK, ← map_neg, hanti, map_add]
    obtain ⟨hg0, he0, _, _⟩ :=
      ruled_anticanonical_deg_two_rigidity he hanti_ψ hamp hAF hAC ⟨hE1, hE2⟩
    subst hg0 he0
    exact ⟨ψ, hB, hK⟩

/-- **General `(D, B, K)` anticanonical degree-two dichotomy (intrinsic `B`-pairing form)**:
same classification with all intersection inequalities stated directly through `B` on `D` against
`f₀ = ψ.symm ruledFibreClass`, `c₀ = ψ.symm ruledSectionClass`, and
`c₊ = ψ.symm (ruledPosSectionClass e)`. -/
theorem anticanonical_deg_two_surface_dichotomy_intrinsic
    {B : LinearMap.BilinForm ℤ D} {K : D}
    (h : IsProjectivePlaneForm B K ∨
      ∃ (e : ℤ) (g : ℕ) (ψ : D ≃+ ℤ × ℤ) (A E_eff : D),
        0 ≤ e ∧
        (∀ x y : D, B x y = ProjectiveBundle.ruledIntersectBilinForm e (ψ x) (ψ y)) ∧
        ψ K = ProjectiveBundle.ruledCanonicalClass e (g : ℤ) ∧
        -K = A + E_eff ∧
        0 < B A (ψ.symm ProjectiveBundle.ruledSectionClass) ∧
        2 ≤ B A (ψ.symm ProjectiveBundle.ruledFibreClass) ∧
        (g = 0 → 2 ≤ B A (ψ.symm ProjectiveBundle.ruledSectionClass)) ∧
        0 ≤ B E_eff (ψ.symm ProjectiveBundle.ruledFibreClass) ∧
        0 ≤ B E_eff (ψ.symm (ProjectiveBundle.ruledPosSectionClass e))) :
    IsProjectivePlaneForm B K ∨ IsQuadricSurfaceForm B K := by
  rcases h with hP2 | ⟨e, g, ψ, A, E_eff, he, hB, hK, hanti, hAC_pos, hAF, hAC, hEF, hECpos⟩
  · exact Or.inl hP2
  · refine anticanonical_deg_two_surface_dichotomy (Or.inr ⟨e, g, ψ, A, E_eff, he, hB, hK, hanti,
      ?_, ?_, ?_, ?_, ?_⟩)
    · rw [hB A (ψ.symm ProjectiveBundle.ruledSectionClass), ψ.apply_symm_apply] at hAC_pos
      rw [hB A (ψ.symm ProjectiveBundle.ruledFibreClass), ψ.apply_symm_apply] at hAF
      simp only [ProjectiveBundle.ruledIntersectBilinForm_apply,
        ProjectiveBundle.ruledSectionClass_fst, ProjectiveBundle.ruledSectionClass_snd,
        ProjectiveBundle.ruledFibreClass_fst, ProjectiveBundle.ruledFibreClass_snd] at hAC_pos hAF
      rw [ProjectiveBundle.isRuledNumericallyAmple_iff]
      exact ⟨by linarith, by linarith⟩
    · rwa [hB A (ψ.symm ProjectiveBundle.ruledFibreClass), ψ.apply_symm_apply] at hAF
    · intro hg
      have hsec := hAC hg
      rwa [hB A (ψ.symm ProjectiveBundle.ruledSectionClass), ψ.apply_symm_apply] at hsec
    · rw [hB E_eff (ψ.symm ProjectiveBundle.ruledFibreClass), ψ.apply_symm_apply] at hEF
      simpa using hEF
    · rw [hB E_eff (ψ.symm (ProjectiveBundle.ruledPosSectionClass e)),
        ψ.apply_symm_apply] at hECpos
      simp only [ProjectiveBundle.ruledIntersectBilinForm_apply,
        ProjectiveBundle.ruledPosSectionClass_fst,
        ProjectiveBundle.ruledPosSectionClass_snd] at hECpos
      linarith

end SurfaceRigidity

section ThreeWayLatticeSeparation

/-- Projective-plane $\mathbb{Z}$-bilinear intersection form $(x, y) \mapsto x y$ on $\mathbb{Z}$.
-/
def projPlaneBilinForm : LinearMap.BilinForm ℤ ℤ := LinearMap.mul ℤ ℤ

/-- Definitional equality for `AlgebraicGeometry.projPlaneBilinForm`. -/
theorem projPlaneBilinForm_def : projPlaneBilinForm = LinearMap.mul ℤ ℤ := rfl

/-- Pointwise evaluation of `AlgebraicGeometry.projPlaneBilinForm`. -/
@[simp, grind =] theorem projPlaneBilinForm_apply (x y : ℤ) : projPlaneBilinForm x y = x * y := rfl

/-- Picard-rank-$1$ degree-$2$ del Pezzo $\mathbb{Z}$-bilinear form $(x, y) \mapsto 2 x y$ on
$\mathbb{Z}$ (with canonical class $K = -1$). -/
def degTwoDelPezzoBilinForm : LinearMap.BilinForm ℤ ℤ :=
  LinearMap.mk₂ ℤ (fun x y ↦ 2 * x * y)
    (fun x₁ x₂ y ↦ by ring)
    (fun r x y ↦ by simp only [smul_eq_mul]; ring)
    (fun x y₁ y₂ ↦ by ring)
    (fun r x y ↦ by simp only [smul_eq_mul]; ring)

/-- Definitional equality for `AlgebraicGeometry.degTwoDelPezzoBilinForm`. -/
theorem degTwoDelPezzoBilinForm_def :
    degTwoDelPezzoBilinForm =
      LinearMap.mk₂ ℤ (fun x y ↦ 2 * x * y)
        (fun x₁ x₂ y ↦ by ring)
        (fun r x y ↦ by simp only [smul_eq_mul]; ring)
        (fun x y₁ y₂ ↦ by ring)
        (fun r x y ↦ by simp only [smul_eq_mul]; ring) := rfl

/-- Pointwise evaluation of `AlgebraicGeometry.degTwoDelPezzoBilinForm`. -/
@[simp, grind =] theorem degTwoDelPezzoBilinForm_apply (x y : ℤ) :
    degTwoDelPezzoBilinForm x y = 2 * x * y := rfl

/-- `(ℤ, projPlaneBilinForm, -3)` satisfies `IsProjectivePlaneForm`. -/
theorem isProjectivePlaneForm_projPlaneBilinForm :
    IsProjectivePlaneForm projPlaneBilinForm (-3 : ℤ) :=
  ⟨AddEquiv.refl ℤ, fun _ _ ↦ rfl, rfl⟩

/-- `(ℤ, projPlaneBilinForm, -3)` admits no birational ruling fiber. -/
theorem not_exists_isBirationalRulingFiber_projPlaneBilinForm :
    ¬ ∃ f : ℤ, IsBirationalRulingFiber projPlaneBilinForm (-3 : ℤ) f := by
  rintro ⟨f, hff, hKf⟩
  simp only [projPlaneBilinForm_apply, mul_self_eq_zero] at hff hKf
  omega

/-- `(ℤ, projPlaneBilinForm, -3)` does not satisfy `IsRuledSurfaceForm` for any `(e, g)`. -/
theorem not_isRuledSurfaceForm_projPlaneBilinForm (e : ℤ) (g : ℕ) :
    ¬ IsRuledSurfaceForm projPlaneBilinForm (-3 : ℤ) e g := by
  rintro ⟨ψ, hB, hK⟩
  refine not_exists_isBirationalRulingFiber_projPlaneBilinForm
    ⟨ψ.symm ProjectiveBundle.ruledFibreClass, ?_, ?_⟩
  · rw [hB, ψ.apply_symm_apply]; simp
  · rw [hB, hK, ψ.apply_symm_apply, ProjectiveBundle.ruledIntersectBilinForm_canonical_fibre]

/-- `(ℤ × ℤ, ruledIntersectBilinForm e, ruledCanonicalClass e 0)` satisfies
`IsRuledSurfaceForm` of invariant `(e, 0)`. -/
theorem isRuledSurfaceForm_ruledIntersectBilinForm (e : ℤ) :
    IsRuledSurfaceForm (ProjectiveBundle.ruledIntersectBilinForm e)
      (ProjectiveBundle.ruledCanonicalClass e 0) e 0 :=
  ⟨AddEquiv.refl (ℤ × ℤ), fun _ _ ↦ rfl, by simp⟩

/-- `(ℤ × ℤ, ruledIntersectBilinForm 0, ruledCanonicalClass 0 0)` satisfies
`IsQuadricSurfaceForm`. -/
theorem isQuadricSurfaceForm_ruledIntersectBilinForm_zero :
    IsQuadricSurfaceForm (ProjectiveBundle.ruledIntersectBilinForm (0 : ℤ))
      (ProjectiveBundle.ruledCanonicalClass (0 : ℤ) 0) :=
  isRuledSurfaceForm_ruledIntersectBilinForm 0

/-- `(ℤ × ℤ, ruledIntersectBilinForm e, ruledCanonicalClass e (g : ℤ))` never satisfies
`IsProjectivePlaneForm` because `ruledFibreClass = (0, 1)` is a nonzero isotropic class. -/
theorem not_isProjectivePlaneForm_ruledIntersectBilinForm (e : ℤ) (g : ℕ) :
    ¬ IsProjectivePlaneForm (ProjectiveBundle.ruledIntersectBilinForm e)
      (ProjectiveBundle.ruledCanonicalClass e (g : ℤ)) := by
  rintro ⟨φ, hB, _⟩
  have h0 : φ ProjectiveBundle.ruledFibreClass * φ ProjectiveBundle.ruledFibreClass = 0 := by
    simpa using (hB ProjectiveBundle.ruledFibreClass ProjectiveBundle.ruledFibreClass).symm
  have hφ0 : φ ProjectiveBundle.ruledFibreClass = 0 := mul_self_eq_zero.mp h0
  have hf0 : (ProjectiveBundle.ruledFibreClass : ℤ × ℤ) = 0 :=
    φ.injective (hφ0.trans (map_zero φ).symm)
  have hsnd : (1 : ℤ) = 0 := by simpa using congrArg Prod.snd hf0
  exact one_ne_zero hsnd

/-- For odd `e : ℤ`, `(ℤ × ℤ, ruledIntersectBilinForm e, ruledCanonicalClass e 0)` does not satisfy
`IsQuadricSurfaceForm` because `I_0` has only even self-intersections whereas `I_e(C_0, C_0) = -e`
is odd. -/
theorem not_isQuadricSurfaceForm_ruledIntersectBilinForm_of_odd {e : ℤ} (he : Odd e) :
    ¬ IsQuadricSurfaceForm (ProjectiveBundle.ruledIntersectBilinForm e)
      (ProjectiveBundle.ruledCanonicalClass e 0) := by
  rintro ⟨ψ, hB, _⟩
  have heven : Even (ProjectiveBundle.ruledIntersectBilinForm (0 : ℤ)
      (ψ ProjectiveBundle.ruledSectionClass) (ψ ProjectiveBundle.ruledSectionClass)) :=
    (ProjectiveBundle.forall_even_ruledIntersectBilinForm_self_iff_even (0 : ℤ)).mpr
      ⟨0, rfl⟩ (ψ ProjectiveBundle.ruledSectionClass)
  rw [← hB] at heven
  have hneg : Even (-e) := by simpa using heven
  exact Int.not_even_iff_odd.mpr he (even_neg.mp hneg)

/-- On `(ℤ, degTwoDelPezzoBilinForm, -1)`, the class `1 : ℤ` has negative canonical intersection
`degTwoDelPezzoBilinForm (-1) 1 = -2 < 0`. -/
theorem degTwoDelPezzoBilinForm_canonical_one :
    degTwoDelPezzoBilinForm (-1 : ℤ) 1 = -2 ∧ degTwoDelPezzoBilinForm (-1 : ℤ) 1 < 0 := by
  decide

/-- `(ℤ, degTwoDelPezzoBilinForm, -1)` does not satisfy `IsProjectivePlaneForm` because every
self-intersection `2 * x * x` is even, whereas `IsProjectivePlaneForm` produces odd self-squares
(and in particular cannot represent `1`). -/
theorem not_isProjectivePlaneForm_degTwoDelPezzoBilinForm :
    ¬ IsProjectivePlaneForm degTwoDelPezzoBilinForm (-1 : ℤ) := by
  rintro ⟨φ, hB, _⟩
  let x : ℤ := φ.symm 1
  have hx : 2 * (x * x) = 1 := by
    have h1 := hB x x
    rw [degTwoDelPezzoBilinForm_apply, φ.apply_symm_apply] at h1
    linarith
  have hdvd : (2 : ℤ) ∣ 1 := ⟨x * x, hx.symm⟩
  omega

/-- `(ℤ, degTwoDelPezzoBilinForm, -1)` admits no birational ruling fiber. -/
theorem not_exists_isBirationalRulingFiber_degTwoDelPezzoBilinForm :
    ¬ ∃ f : ℤ, IsBirationalRulingFiber degTwoDelPezzoBilinForm (-1 : ℤ) f := by
  rintro ⟨f, hff, hKf⟩
  simp only [degTwoDelPezzoBilinForm_apply] at hff hKf
  have hf0 : f = 0 := by nlinarith
  subst hf0
  omega

/-- Positive and negative witnesses for `IsProjectivePlaneForm` on the nontrivial carrier `ℤ`. -/
theorem exists_isProjectivePlaneForm_and_not_int :
    (∃ (B : LinearMap.BilinForm ℤ ℤ) (K : ℤ), IsProjectivePlaneForm B K) ∧
    (∃ (B : LinearMap.BilinForm ℤ ℤ) (K : ℤ), ¬ IsProjectivePlaneForm B K) :=
  ⟨⟨projPlaneBilinForm, -3, isProjectivePlaneForm_projPlaneBilinForm⟩,
    ⟨degTwoDelPezzoBilinForm, -1, not_isProjectivePlaneForm_degTwoDelPezzoBilinForm⟩⟩

/-- Positive and negative witnesses for `IsBirationalRulingFiber` on `ℤ × ℤ` for every `(e, g)`. -/
theorem exists_isBirationalRulingFiber_and_not_intProd (e g : ℤ) :
    (∃ f : ℤ × ℤ, IsBirationalRulingFiber (ProjectiveBundle.ruledIntersectBilinForm e)
      (ProjectiveBundle.ruledCanonicalClass e g) f) ∧
    (∃ f : ℤ × ℤ, ¬ IsBirationalRulingFiber (ProjectiveBundle.ruledIntersectBilinForm e)
      (ProjectiveBundle.ruledCanonicalClass e g) f) :=
  ⟨⟨ProjectiveBundle.ruledFibreClass, by simp [isBirationalRulingFiber_iff]⟩,
    ⟨0, by simp [isBirationalRulingFiber_iff]⟩⟩

/-- Positive and negative witnesses for `IsQuadricSurfaceForm` on `ℤ × ℤ` separating `I_0` from
`I_1`. -/
theorem exists_isQuadricSurfaceForm_and_not_intProd :
    (∃ (B : LinearMap.BilinForm ℤ (ℤ × ℤ)) (K : ℤ × ℤ), IsQuadricSurfaceForm B K) ∧
    (∃ (B : LinearMap.BilinForm ℤ (ℤ × ℤ)) (K : ℤ × ℤ), ¬ IsQuadricSurfaceForm B K) :=
  ⟨⟨ProjectiveBundle.ruledIntersectBilinForm 0, ProjectiveBundle.ruledCanonicalClass 0 0,
      isQuadricSurfaceForm_ruledIntersectBilinForm_zero⟩,
    ⟨ProjectiveBundle.ruledIntersectBilinForm 1, ProjectiveBundle.ruledCanonicalClass 1 0,
      not_isQuadricSurfaceForm_ruledIntersectBilinForm_of_odd odd_one⟩⟩

end ThreeWayLatticeSeparation

end AlgebraicGeometry
