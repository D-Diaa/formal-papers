module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Borel–Serre Boundary Exactness, Eisenstein Cohomology, and Lagrangian Duality

This module develops the linear-algebraic and cohomological framework of the Borel–Serre boundary
exact sequence, Hecke-invariant inner and Eisenstein cohomology submodules, right orthogonal
complements under bilinear pairings, Lagrangian submodules, and the Poincaré–Lefschetz boundary
Lagrangian theorem:

1. **Borel–Serre boundary exactness and Hecke invariance**: the exactness predicate
   `Function.IsBoundaryExact` on a boundary triple $(\iota_q, r_q, \delta_q)$, kernel-range
   identities identifying $\mathrm{im}(\iota_q) = \ker(r_q)$ (inner cohomology) and
   $\mathrm{im}(r_q) = \ker(\delta_q)$ (Eisenstein cohomology), stability of $\ker(r_q)$ and
   $\mathrm{im}(r_q)$ under intertwined endomorphisms $r_q \circ T = T_{\mathrm{bd}} \circ r_q$,
   and the finite-dimensional dimension decomposition
   $\dim_K H = \dim_K \mathrm{im}(\iota_q) + \dim_K \ker(\delta_q)$.
2. **Right orthogonal complements and perfect pairings**: characterization of
   `Submodule.orthogonalBilin` via `Submodule.dualRestrict` and `Submodule.dualAnnihilator`,
   equivalence of `LinearMap.IsPerfPair` with bijectivity of `LinearMap.flip` when the left
   carrier is finite-dimensional over a field, and the orthogonal rank-nullity identities
   $\dim_K E + \dim_K E^{\perp_B} = \dim_K W$ and $\dim_K E + \dim_K E^{\perp_B} = \dim_K V$.
3. **Lagrangian submodules, the symplectic plane, and Poincaré–Lefschetz boundary duality**:
   the self-orthogonality predicate `LinearMap.IsLagrangian`, the half-dimension law
   $2 \dim_K L = \dim_K V$, the standard symplectic plane pairing `LinearMap.symplecticPlane` on
   $R \times R$ with its `LinearMap.IsPerfPair` instance and Lagrangian coordinate axes, and the
   Poincaré–Lefschetz criterion showing that $\mathrm{im}(r_q)$ is Lagrangian whenever $(r_q,
   \delta_q)$ is exact and $B_{\mathrm{bd}}(r_q(x), z) = B_{\mathrm{PL}}(\delta_q(z), x)$ for a
   left-separating pairing $B_{\mathrm{PL}}$.

## Main declarations

- `Function.IsBoundaryExact`: exactness of $(\iota_q, r_q)$ and $(r_q, \delta_q)$, with
  `Function.isBoundaryExact_iff`, `Function.IsBoundaryExact.exact_left`,
  `Function.IsBoundaryExact.exact_right`, `Function.IsBoundaryExact.range_eq_ker`,
  `Function.IsBoundaryExact.range_right_eq_ker`,
  `Function.IsBoundaryExact.comp_left_eq_zero`, `Function.IsBoundaryExact.comp_right_eq_zero`,
  `Function.IsBoundaryExact.iff_of_ladder_linearEquiv`,
  `Function.IsBoundaryExact.finrank_eq_finrank_range_add_finrank_ker`,
  `Function.isBoundaryExact_inl_snd`, and `Function.not_isBoundaryExact_id`.
- `LinearMap.map_ker_le_ker_of_comp_eq`, `LinearMap.map_range_le_range_of_comp_eq`: invariance of
  inner ($\ker r_q$) and Eisenstein ($\mathrm{im}\, r_q$) cohomology submodules under intertwined
  Hecke endomorphisms $r_q \circ T = T_{\mathrm{bd}} \circ r_q$.
- `Submodule.orthogonalBilin_eq_ker_dualRestrict_comp_flip`,
  `LinearMap.isPerfPair_iff_bijective_flip`,
  `Submodule.finrank_add_finrank_orthogonalBilin_of_surjective_flip`,
  `Submodule.finrank_add_finrank_orthogonalBilin`: dual-annihilator characterizations and
  rank-nullity formulas for `Submodule.orthogonalBilin`.
- `LinearMap.IsLagrangian`: Lagrangian submodule predicate $L^{\perp_B} = L$, with
  `LinearMap.isLagrangian_iff`, `LinearMap.IsLagrangian.orthogonalBilin_eq`,
  `LinearMap.IsLagrangian.apply_eq_zero`, `LinearMap.isLagrangian_compl₁₂_iff`,
  `LinearMap.IsLagrangian.two_mul_finrank`, and
  `LinearMap.IsLagrangian.two_mul_finrank_of_bijective_flip`.
- `LinearMap.symplecticPlane`: standard alternating bilinear form on $R \times R$, with
  `LinearMap.symplecticPlane_apply`, `LinearMap.instIsPerfPairSymplecticPlane`,
  `LinearMap.isLagrangian_symplecticPlane_ker_snd`,
  `LinearMap.isLagrangian_symplecticPlane_ker_fst`,
  `LinearMap.not_isLagrangian_symplecticPlane_bot`, and
  `LinearMap.not_isLagrangian_symplecticPlane_top`.
- `LinearMap.isLagrangian_range_of_exact_of_adjoint`,
  `LinearMap.two_mul_finrank_range_of_exact_of_adjoint`,
  `LinearMap.isLagrangian_symplecticPlane_range_inl`: Poincaré–Lefschetz boundary Lagrangian
  theorem, half-dimension corollary, and symplectic plane realization.
-/

@[expose] public section

/-! ### Borel–Serre boundary exactness and Hecke invariance -/

namespace Function

section ZeroBoundaryExact

variable {Hc H Hbd HcNext : Type*} [Zero Hbd] [Zero HcNext]

/-- A boundary triple $(\iota_q : H_c \to H,\, r_q : H \to H_{\mathrm{bd}},\,
\delta_q : H_{\mathrm{bd}} \to H_{c,\mathrm{next}})$ is boundary exact if $(\iota_q, r_q)$ is exact
at $H$ and $(r_q, \delta_q)$ is exact at $H_{\mathrm{bd}}$. -/
def IsBoundaryExact (ι_q : Hc → H) (r_q : H → Hbd) (δ_q : Hbd → HcNext) : Prop :=
  Function.Exact ι_q r_q ∧ Function.Exact r_q δ_q

/-- `Function.IsBoundaryExact` holds if and only if both $(\iota_q, r_q)$ and $(r_q, \delta_q)$ are
exact pairs. -/
@[simp, grind =]
theorem isBoundaryExact_iff (ι_q : Hc → H) (r_q : H → Hbd) (δ_q : Hbd → HcNext) :
    IsBoundaryExact ι_q r_q δ_q ↔ Function.Exact ι_q r_q ∧ Function.Exact r_q δ_q :=
  Iff.rfl

/-- Left exactness projection from `Function.IsBoundaryExact`: $(\iota_q, r_q)$ is exact at $H$. -/
theorem IsBoundaryExact.exact_left {ι_q : Hc → H} {r_q : H → Hbd} {δ_q : Hbd → HcNext}
    (h : IsBoundaryExact ι_q r_q δ_q) : Function.Exact ι_q r_q :=
  h.1

/-- Right exactness projection from `Function.IsBoundaryExact`: $(r_q, \delta_q)$ is exact at
$H_{\mathrm{bd}}$. -/
theorem IsBoundaryExact.exact_right {ι_q : Hc → H} {r_q : H → Hbd} {δ_q : Hbd → HcNext}
    (h : IsBoundaryExact ι_q r_q δ_q) : Function.Exact r_q δ_q :=
  h.2

end ZeroBoundaryExact

section SemiringBoundaryExact

variable {R Hc H Hbd HcNext : Type*} [Semiring R]
  [AddCommMonoid Hc] [AddCommMonoid H] [AddCommMonoid Hbd] [AddCommMonoid HcNext]
  [Module R Hc] [Module R H] [Module R Hbd] [Module R HcNext]

/-- Under `Function.IsBoundaryExact` for $R$-linear maps over a semiring $R$, the image of
$\iota_q$ equals the inner cohomology submodule $\ker(r_q)$. -/
theorem IsBoundaryExact.range_eq_ker {ι_q : Hc →ₗ[R] H} {r_q : H →ₗ[R] Hbd}
    {δ_q : Hbd →ₗ[R] HcNext} (h : IsBoundaryExact ι_q r_q δ_q) :
    LinearMap.range ι_q = LinearMap.ker r_q :=
  h.1.linearMap_ker_eq.symm

/-- Under `Function.IsBoundaryExact` for $R$-linear maps over a semiring $R$, the Eisenstein
cohomology submodule $\mathrm{im}(r_q)$ equals $\ker(\delta_q)$. -/
theorem IsBoundaryExact.range_right_eq_ker {ι_q : Hc →ₗ[R] H} {r_q : H →ₗ[R] Hbd}
    {δ_q : Hbd →ₗ[R] HcNext} (h : IsBoundaryExact ι_q r_q δ_q) :
    LinearMap.range r_q = LinearMap.ker δ_q :=
  h.2.linearMap_ker_eq.symm

/-- Under `Function.IsBoundaryExact` for $R$-linear maps over a semiring $R$, the composite
$r_q \circ \iota_q$ vanishes. -/
theorem IsBoundaryExact.comp_left_eq_zero {ι_q : Hc →ₗ[R] H} {r_q : H →ₗ[R] Hbd}
    {δ_q : Hbd →ₗ[R] HcNext} (h : IsBoundaryExact ι_q r_q δ_q) :
    r_q.comp ι_q = 0 :=
  h.1.linearMap_comp_eq_zero

/-- Under `Function.IsBoundaryExact` for $R$-linear maps over a semiring $R$, the composite
$\delta_q \circ r_q$ vanishes. -/
theorem IsBoundaryExact.comp_right_eq_zero {ι_q : Hc →ₗ[R] H} {r_q : H →ₗ[R] Hbd}
    {δ_q : Hbd →ₗ[R] HcNext} (h : IsBoundaryExact ι_q r_q δ_q) :
    δ_q.comp r_q = 0 :=
  h.2.linearMap_comp_eq_zero

/-- `Function.IsBoundaryExact` is invariant along any commuting ladder of $R$-linear equivalences
over a semiring $R$. -/
theorem IsBoundaryExact.iff_of_ladder_linearEquiv
    {Hc' H' Hbd' HcNext' : Type*}
    [AddCommMonoid Hc'] [AddCommMonoid H'] [AddCommMonoid Hbd'] [AddCommMonoid HcNext']
    [Module R Hc'] [Module R H'] [Module R Hbd'] [Module R HcNext']
    {ι_q : Hc →ₗ[R] H} {r_q : H →ₗ[R] Hbd} {δ_q : Hbd →ₗ[R] HcNext}
    {ι_q' : Hc' →ₗ[R] H'} {r_q' : H' →ₗ[R] Hbd'} {δ_q' : Hbd' →ₗ[R] HcNext'}
    {e_c : Hc ≃ₗ[R] Hc'} {e : H ≃ₗ[R] H'} {e_bd : Hbd ≃ₗ[R] Hbd'}
    {e_next : HcNext ≃ₗ[R] HcNext'}
    (h₁ : ι_q'.comp (e_c : Hc →ₗ[R] Hc') = (e : H →ₗ[R] H').comp ι_q)
    (h₂ : r_q'.comp (e : H →ₗ[R] H') = (e_bd : Hbd →ₗ[R] Hbd').comp r_q)
    (h₃ : δ_q'.comp (e_bd : Hbd →ₗ[R] Hbd') = (e_next : HcNext →ₗ[R] HcNext').comp δ_q) :
    IsBoundaryExact ι_q' r_q' δ_q' ↔ IsBoundaryExact ι_q r_q δ_q :=
  and_congr (Exact.iff_of_ladder_linearEquiv h₁ h₂) (Exact.iff_of_ladder_linearEquiv h₂ h₃)

end SemiringBoundaryExact

section DivisionRingBoundaryExact

variable {K Hc H Hbd HcNext : Type*} [DivisionRing K]
  [AddCommGroup Hc] [AddCommGroup H] [AddCommGroup Hbd] [AddCommGroup HcNext]
  [Module K Hc] [Module K H] [Module K Hbd] [Module K HcNext]

/-- Over a division ring $K$, if $(\iota_q, r_q, \delta_q)$ is boundary exact and $H$ is finite
over $K$, then $\dim_K H = \dim_K \mathrm{im}(\iota_q) + \dim_K \ker(\delta_q)$. -/
theorem IsBoundaryExact.finrank_eq_finrank_range_add_finrank_ker [Module.Finite K H]
    {ι_q : Hc →ₗ[K] H} {r_q : H →ₗ[K] Hbd} {δ_q : Hbd →ₗ[K] HcNext}
    (h : IsBoundaryExact ι_q r_q δ_q) :
    Module.finrank K H =
      Module.finrank K (LinearMap.range ι_q) + Module.finrank K (LinearMap.ker δ_q) := by
  rw [h.range_eq_ker, ← h.range_right_eq_ker, add_comm, LinearMap.finrank_range_add_finrank_ker]

end DivisionRingBoundaryExact

section BoundaryExactWitnesses

/-- Concrete positive witness for `Function.IsBoundaryExact` over any semiring $R$: the triple
$(x \mapsto (x, 0),\, (x, y) \mapsto (y, 0),\, (u, v) \mapsto v)$ on $R$ and $R \times R$ is
boundary exact. -/
theorem isBoundaryExact_inl_snd {R : Type*} [Semiring R] :
    IsBoundaryExact (LinearMap.inl R R R)
      ((LinearMap.inl R R R).comp (LinearMap.snd R R R)) (LinearMap.snd R R R) := by
  refine ⟨fun ⟨x, y⟩ ↦ ?_, fun ⟨u, v⟩ ↦ ?_⟩
  · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply, LinearMap.inl_apply,
      Prod.mk_eq_zero, and_true, Set.mem_range, Prod.mk.injEq]
    exact ⟨fun hy ↦ ⟨x, rfl, hy.symm⟩, fun ⟨_, _, hy⟩ ↦ hy.symm⟩
  · simp only [LinearMap.snd_apply, Set.mem_range, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.inl_apply, Prod.exists, Prod.mk.injEq]
    exact ⟨fun hv ↦ ⟨0, u, rfl, hv.symm⟩, fun ⟨_, _, _, hv⟩ ↦ hv.symm⟩

/-- Negative non-tautology witness for `Function.IsBoundaryExact`: on any nontrivial type $R$ with
zero, three identity maps are not boundary exact. -/
theorem not_isBoundaryExact_id {R : Type*} [Zero R] [Nontrivial R] :
    ¬ IsBoundaryExact (id : R → R) (id : R → R) (id : R → R) := by
  rintro ⟨h₁, _⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : R)
  exact hx ((h₁ x).mpr ⟨x, rfl⟩)

end BoundaryExactWitnesses

end Function

namespace LinearMap

section HeckeInvariance

variable {R H Hbd : Type*} [Semiring R] [AddCommMonoid H] [AddCommMonoid Hbd]
  [Module R H] [Module R Hbd]

/-- If $r_q : H \to_R H_{\mathrm{bd}}$ intertwines endomorphisms $T : H \to_R H$ and
$T_{\mathrm{bd}} : H_{\mathrm{bd}} \to_R H_{\mathrm{bd}}$ over a semiring $R$ via
$r_q \circ T = T_{\mathrm{bd}} \circ r_q$, then the inner cohomology submodule $\ker(r_q)$ is
$T$-invariant. -/
theorem map_ker_le_ker_of_comp_eq {r_q : H →ₗ[R] Hbd} {T : H →ₗ[R] H} {T_bd : Hbd →ₗ[R] Hbd}
    (hcomm : r_q.comp T = T_bd.comp r_q) :
    (LinearMap.ker r_q).map T ≤ LinearMap.ker r_q := by
  rw [Submodule.map_le_iff_le_comap]
  intro x hx
  rw [mem_ker] at hx
  rw [Submodule.mem_comap, mem_ker]
  have hx' : (r_q.comp T) x = (T_bd.comp r_q) x := DFunLike.congr_fun hcomm x
  simpa only [comp_apply, hx, map_zero] using hx'

/-- If $r_q : H \to_R H_{\mathrm{bd}}$ intertwines endomorphisms $T : H \to_R H$ and
$T_{\mathrm{bd}} : H_{\mathrm{bd}} \to_R H_{\mathrm{bd}}$ over a semiring $R$ via
$r_q \circ T = T_{\mathrm{bd}} \circ r_q$, then the Eisenstein cohomology submodule
$\mathrm{im}(r_q)$ is $T_{\mathrm{bd}}$-invariant. -/
theorem map_range_le_range_of_comp_eq {r_q : H →ₗ[R] Hbd} {T : H →ₗ[R] H}
    {T_bd : Hbd →ₗ[R] Hbd} (hcomm : r_q.comp T = T_bd.comp r_q) :
    (LinearMap.range r_q).map T_bd ≤ LinearMap.range r_q := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  refine ⟨T x, ?_⟩
  simpa only [comp_apply] using DFunLike.congr_fun hcomm x

end HeckeInvariance

end LinearMap

/-! ### Right orthogonal complements and perfect pairings -/

namespace Submodule

section CommSemiringOrthogonal

variable {R V W : Type*} [CommSemiring R] [AddCommMonoid V] [AddCommMonoid W]
  [Module R V] [Module R W]

/-- Over a commutative semiring $R$, the right orthogonal complement `Submodule.orthogonalBilin` of
$E \le V$ with respect to $B : V \to_R W \to_R R$ equals the kernel of
$\mathrm{res}_E \circ B^{\mathrm{flip}}$. -/
theorem orthogonalBilin_eq_ker_dualRestrict_comp_flip (B : V →ₗ[R] W →ₗ[R] R)
    (E : Submodule R V) :
    E.orthogonalBilin B = LinearMap.ker ((Submodule.dualRestrict E).comp B.flip) := by
  rw [LinearMap.ker_comp, E.dualRestrict_ker_eq_dualAnnihilator,
    comap_dualAnnihilator_eq_orthogonalBilin]

end CommSemiringOrthogonal

section FieldOrthogonalFinrank

variable {K V W : Type*} [Field K] [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]

/-- Over a field $K$, when $V$ is finite-dimensional over $K$, a bilinear pairing
$B : V \to_K W \to_K K$ satisfies `LinearMap.IsPerfPair` if and only if $B^{\mathrm{flip}}$ is
bijective. -/
theorem _root_.LinearMap.isPerfPair_iff_bijective_flip [Module.Finite K V]
    (B : V →ₗ[K] W →ₗ[K] K) :
    B.IsPerfPair ↔ Function.Bijective B.flip :=
  ⟨fun h ↦ h.bijective_right, fun h ↦ ⟨B.flip_bijective_iff₁.mp h, h⟩⟩

/-- Over a field $K$, if $W$ is finite-dimensional over $K$ and
$B^{\mathrm{flip}} : W \to_K \mathrm{Dual}_K(V)$ is surjective, then every subspace $E \le V$
satisfies $\dim_K E + \dim_K E^{\perp_B} = \dim_K W$. -/
theorem finrank_add_finrank_orthogonalBilin_of_surjective_flip {E : Submodule K V}
    [Module.Finite K W] {B : V →ₗ[K] W →ₗ[K] K}
    (hB : Function.Surjective B.flip) :
    Module.finrank K E + Module.finrank K (E.orthogonalBilin B) = Module.finrank K W := by
  let f : W →ₗ[K] Module.Dual K E := (Submodule.dualRestrict E).comp B.flip
  have hrange : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.mpr ((Subspace.dualRestrict_surjective (W := E)).comp hB)
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rwa [hrange, finrank_top, Subspace.dual_finrank_eq,
    ← orthogonalBilin_eq_ker_dualRestrict_comp_flip] at hrn

/-- Over a field $K$, if $V$ is finite-dimensional over $K$ and $B : V \to_K W \to_K K$ is a
perfect pairing, then every subspace $E \le V$ satisfies
$\dim_K E + \dim_K E^{\perp_B} = \dim_K V$. -/
theorem finrank_add_finrank_orthogonalBilin [Module.Finite K V] (B : V →ₗ[K] W →ₗ[K] K)
    [B.IsPerfPair] (E : Submodule K V) :
    Module.finrank K E + Module.finrank K (E.orthogonalBilin B) = Module.finrank K V := by
  have : Module.Finite K W := Module.Finite.equiv B.flip.toPerfPair.symm
  rw [Module.finrank_of_isPerfPair B]
  exact finrank_add_finrank_orthogonalBilin_of_surjective_flip
    (LinearMap.IsPerfPair.bijective_right B).surjective

end FieldOrthogonalFinrank

end Submodule

/-! ### Lagrangian submodules, the symplectic plane, and Poincaré–Lefschetz boundary duality -/

namespace LinearMap

section CommSemiringLagrangian

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- For an $R$-bilinear self-pairing $B : V \to_R V \to_R R$ over a commutative semiring $R$, an
$R$-submodule $L \le V$ is Lagrangian (`LinearMap.IsLagrangian`) if its right orthogonal complement
`Submodule.orthogonalBilin` equals $L$ itself. -/
def IsLagrangian (B : V →ₗ[R] V →ₗ[R] R) (L : Submodule R V) : Prop :=
  L.orthogonalBilin B = L

/-- `LinearMap.IsLagrangian` holds if and only if `L.orthogonalBilin B = L`. -/
@[simp, grind =]
theorem isLagrangian_iff (B : V →ₗ[R] V →ₗ[R] R) (L : Submodule R V) :
    B.IsLagrangian L ↔ L.orthogonalBilin B = L :=
  Iff.rfl

/-- Equality `L.orthogonalBilin B = L` extracted from `LinearMap.IsLagrangian`. -/
theorem IsLagrangian.orthogonalBilin_eq {B : V →ₗ[R] V →ₗ[R] R} {L : Submodule R V}
    (hL : B.IsLagrangian L) : L.orthogonalBilin B = L :=
  hL

/-- Every Lagrangian submodule $L \le V$ is isotropic: $B(x, y) = 0$ for all $x, y \in L$. -/
theorem IsLagrangian.apply_eq_zero {B : V →ₗ[R] V →ₗ[R] R} {L : Submodule R V}
    (hL : B.IsLagrangian L) {x y : V} (hx : x ∈ L) (hy : y ∈ L) : B x y = 0 :=
  Submodule.mem_orthogonalBilin.mp (hL.orthogonalBilin_eq.symm ▸ hy) x hx

/-- Equivalence invariance of `LinearMap.IsLagrangian` along an $R$-linear equivalence
$e : V' \simeq_R V$. -/
theorem isLagrangian_compl₁₂_iff {V' : Type*} [AddCommMonoid V'] [Module R V']
    (B : V →ₗ[R] V →ₗ[R] R) (e : V' ≃ₗ[R] V) (L : Submodule R V') :
    (B.compl₁₂ (e : V' →ₗ[R] V) (e : V' →ₗ[R] V)).IsLagrangian L ↔
      B.IsLagrangian (L.map (e : V' →ₗ[R] V)) := by
  have hmap :
      (L.orthogonalBilin (B.compl₁₂ (e : V' →ₗ[R] V) (e : V' →ₗ[R] V))).map (e : V' →ₗ[R] V) =
        (L.map (e : V' →ₗ[R] V)).orthogonalBilin B := by
    ext y
    obtain ⟨y', rfl⟩ := e.surjective y
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, EmbeddingLike.apply_eq_iff_eq,
      exists_eq_right, Submodule.mem_orthogonalBilin, compl₁₂_apply, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
  rw [isLagrangian_iff, isLagrangian_iff, ← hmap]
  exact (Submodule.map_injective_of_injective e.injective).eq_iff.symm

end CommSemiringLagrangian

section FieldLagrangian

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over a field $K$, every Lagrangian subspace $L \le V$ of a finite-dimensional space $V$ under a
perfect self-pairing $B : V \to_K V \to_K K$ has half the dimension of $V$:
$2 \dim_K L = \dim_K V$. -/
theorem IsLagrangian.two_mul_finrank [Module.Finite K V] {B : V →ₗ[K] V →ₗ[K] K} [B.IsPerfPair]
    {L : Submodule K V} (hL : B.IsLagrangian L) :
    2 * Module.finrank K L = Module.finrank K V := by
  have h := Submodule.finrank_add_finrank_orthogonalBilin B L
  rw [hL.orthogonalBilin_eq, ← two_mul] at h
  exact h

/-- Over a field $K$, if $V$ is finite-dimensional over $K$, $B : V \to_K V \to_K K$ has bijective
transpose $B^{\mathrm{flip}}$, and $L \le V$ is Lagrangian under $B$, then
$2 \dim_K L = \dim_K V$. -/
theorem IsLagrangian.two_mul_finrank_of_bijective_flip [Module.Finite K V]
    {B : V →ₗ[K] V →ₗ[K] K} {L : Submodule K V} (hL : B.IsLagrangian L)
    (hB : Function.Bijective B.flip) :
    2 * Module.finrank K L = Module.finrank K V := by
  let : B.IsPerfPair := (B.isPerfPair_iff_bijective_flip).mpr hB
  exact hL.two_mul_finrank

end FieldLagrangian

section SymplecticPlane

/-- The standard symplectic plane pairing $((x_1, x_2), (y_1, y_2)) \mapsto x_1 y_2 - x_2 y_1$ on
$R \times R$ over a commutative ring $R$. -/
def symplecticPlane (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] R :=
  (LinearMap.mul R R).compl₁₂ (LinearMap.fst R R R) (LinearMap.snd R R R) -
    (LinearMap.mul R R).compl₁₂ (LinearMap.snd R R R) (LinearMap.fst R R R)

/-- Evaluating `LinearMap.symplecticPlane` at $x, y \in R \times R$ gives $x_1 y_2 - x_2 y_1$. -/
@[simp, grind =]
theorem symplecticPlane_apply {R : Type*} [CommRing R] (x y : R × R) :
    symplecticPlane R x y = x.1 * y.2 - x.2 * y.1 :=
  rfl

/-- Over any commutative ring $R$, `LinearMap.symplecticPlane` is a perfect pairing on
$R \times R$. -/
instance instIsPerfPairSymplecticPlane {R : Type*} [CommRing R] :
    (symplecticPlane R).IsPerfPair where
  bijective_left := by
    refine ⟨fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ h ↦ ?_,
      fun φ ↦ ⟨(φ (0, 1), -φ (1, 0)), LinearMap.ext fun ⟨u, v⟩ ↦ ?_⟩⟩
    · have h₁ : x₁ = y₁ := by simpa using DFunLike.congr_fun h (0, 1)
      have h₂ : x₂ = y₂ := by simpa using DFunLike.congr_fun h (-1, 0)
      exact Prod.ext h₁ h₂
    · have huv : (u, v) = u • ((1 : R), (0 : R)) + v • ((0 : R), (1 : R)) := by
        ext <;> simp
      conv_rhs => rw [huv, map_add, map_smul, map_smul]
      simp only [symplecticPlane_apply, smul_eq_mul]
      ring
  bijective_right := by
    refine ⟨fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ h ↦ ?_,
      fun φ ↦ ⟨(-φ (0, 1), φ (1, 0)), LinearMap.ext fun ⟨u, v⟩ ↦ ?_⟩⟩
    · have h₂ : x₂ = y₂ := by simpa using DFunLike.congr_fun h (1, 0)
      have h₁ : x₁ = y₁ := by simpa using DFunLike.congr_fun h (0, -1)
      exact Prod.ext h₁ h₂
    · have huv : (u, v) = u • ((1 : R), (0 : R)) + v • ((0 : R), (1 : R)) := by
        ext <;> simp
      conv_rhs => rw [huv, map_add, map_smul, map_smul]
      simp only [flip_apply, symplecticPlane_apply, smul_eq_mul]
      ring

/-- Over any commutative ring $R$, the first coordinate axis $\ker(\mathrm{snd}) = R \times \{0\}$
is Lagrangian under `LinearMap.symplecticPlane`. -/
theorem isLagrangian_symplecticPlane_ker_snd {R : Type*} [CommRing R] :
    (symplecticPlane R).IsLagrangian (LinearMap.ker (LinearMap.snd R R R)) := by
  ext ⟨y₁, y₂⟩
  simp only [Submodule.mem_orthogonalBilin, mem_ker, snd_apply, symplecticPlane_apply, Prod.forall]
  refine ⟨fun h ↦ by simpa using h 1 0 rfl, fun hy₂ a b hb ↦ ?_⟩
  rw [hb, hy₂, mul_zero, zero_mul, sub_self]

/-- Over any commutative ring $R$, the second coordinate axis $\ker(\mathrm{fst}) = \{0\} \times R$
is Lagrangian under `LinearMap.symplecticPlane`. -/
theorem isLagrangian_symplecticPlane_ker_fst {R : Type*} [CommRing R] :
    (symplecticPlane R).IsLagrangian (LinearMap.ker (LinearMap.fst R R R)) := by
  ext ⟨y₁, y₂⟩
  simp only [Submodule.mem_orthogonalBilin, mem_ker, fst_apply, symplecticPlane_apply, Prod.forall]
  refine ⟨fun h ↦ by simpa using h 0 (-1) rfl, fun hy₁ a b ha ↦ ?_⟩
  rw [ha, hy₁, zero_mul, mul_zero, sub_self]

/-- Over any nontrivial commutative ring $R$, the zero submodule $\bot \le R \times R$ is not
Lagrangian under `LinearMap.symplecticPlane`. -/
theorem not_isLagrangian_symplecticPlane_bot {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ (symplecticPlane R).IsLagrangian (⊥ : Submodule R (R × R)) := by
  rw [isLagrangian_iff, Submodule.orthogonalBilin_bot]
  exact top_ne_bot

/-- Over any nontrivial commutative ring $R$, the full module $\top \le R \times R$ is not
Lagrangian under `LinearMap.symplecticPlane`. -/
theorem not_isLagrangian_symplecticPlane_top {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ (symplecticPlane R).IsLagrangian (⊤ : Submodule R (R × R)) := by
  rw [isLagrangian_iff, Submodule.orthogonalBilin_top_eq_ker,
    ker_eq_bot_of_injective (IsPerfPair.bijective_right (symplecticPlane R)).injective]
  exact bot_ne_top

end SymplecticPlane

section PoincareLefschetzBoundary

/-- **Poincaré–Lefschetz Boundary Lagrangian Theorem**: over a commutative semiring $R$, if
$(r_q : H \to_R H_{\mathrm{bd}},\, \delta_q : H_{\mathrm{bd}} \to_R H_{c,\mathrm{next}})$ is exact,
$B_{\mathrm{bd}}(r_q(x), z) = B_{\mathrm{PL}}(\delta_q(z), x)$ for all $x \in H$ and
$z \in H_{\mathrm{bd}}$, and $B_{\mathrm{PL}}$ is left-separating (`LinearMap.SeparatingLeft`), then
the Eisenstein image $\mathrm{im}(r_q) \le H_{\mathrm{bd}}$ is Lagrangian under
$B_{\mathrm{bd}}$. -/
theorem isLagrangian_range_of_exact_of_adjoint {R H Hbd HcNext : Type*} [CommSemiring R]
    [AddCommMonoid H] [AddCommMonoid Hbd] [AddCommMonoid HcNext]
    [Module R H] [Module R Hbd] [Module R HcNext]
    {r_q : H →ₗ[R] Hbd} {δ_q : Hbd →ₗ[R] HcNext}
    {B_bd : Hbd →ₗ[R] Hbd →ₗ[R] R} {B_PL : HcNext →ₗ[R] H →ₗ[R] R}
    (hexact : Function.Exact r_q δ_q)
    (hadj : ∀ (x : H) (z : Hbd), B_bd (r_q x) z = B_PL (δ_q z) x)
    (hsep : B_PL.SeparatingLeft) :
    B_bd.IsLagrangian (LinearMap.range r_q) := by
  rw [isLagrangian_iff]
  ext z
  simp only [Submodule.mem_orthogonalBilin, mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine ⟨fun hz ↦ (hexact z).mp (hsep (δ_q z) fun x ↦ by rw [← hadj x z]; exact hz x), ?_⟩
  intro hz x
  rw [hadj x z, (hexact z).mpr hz, map_zero, LinearMap.zero_apply]

/-- Over a field $K$, if $H_{\mathrm{bd}}$ is finite-dimensional over $K$, $B_{\mathrm{bd}}$ is a
perfect pairing on $H_{\mathrm{bd}}$, $(r_q, \delta_q)$ is exact, and
$B_{\mathrm{bd}}(r_q(x), z) = B_{\mathrm{PL}}(\delta_q(z), x)$ for a left-separating pairing
$B_{\mathrm{PL}}$, then $2 \dim_K \mathrm{im}(r_q) = \dim_K H_{\mathrm{bd}}$. -/
theorem two_mul_finrank_range_of_exact_of_adjoint {K H Hbd HcNext : Type*} [Field K]
    [AddCommGroup H] [AddCommGroup Hbd] [AddCommGroup HcNext]
    [Module K H] [Module K Hbd] [Module K HcNext] [Module.Finite K Hbd]
    {r_q : H →ₗ[K] Hbd} {δ_q : Hbd →ₗ[K] HcNext}
    {B_bd : Hbd →ₗ[K] Hbd →ₗ[K] K} [B_bd.IsPerfPair] {B_PL : HcNext →ₗ[K] H →ₗ[K] K}
    (hexact : Function.Exact r_q δ_q)
    (hadj : ∀ (x : H) (z : Hbd), B_bd (r_q x) z = B_PL (δ_q z) x)
    (hsep : B_PL.SeparatingLeft) :
    2 * Module.finrank K (LinearMap.range r_q) = Module.finrank K Hbd :=
  (isLagrangian_range_of_exact_of_adjoint hexact hadj hsep).two_mul_finrank

/-- Concrete instantiation of `LinearMap.isLagrangian_range_of_exact_of_adjoint` on
$(\mathrm{inl}, \mathrm{snd})$ over a commutative ring $R$ with $B_{\mathrm{bd}} =
\mathrm{symplecticPlane}\, R$ and $B_{\mathrm{PL}} = (\mathrm{mul}\, R\, R)^{\mathrm{flip}}$,
realizing $\mathrm{im}(\mathrm{inl})$ as a Lagrangian submodule of $R \times R$. -/
theorem isLagrangian_symplecticPlane_range_inl {R : Type*} [CommRing R] :
    (symplecticPlane R).IsLagrangian (LinearMap.range (LinearMap.inl R R R)) := by
  refine isLagrangian_range_of_exact_of_adjoint (δ_q := LinearMap.snd R R R)
    (B_PL := (LinearMap.mul R R).flip)
    (fun ⟨u, v⟩ ↦ ?_) (fun x ⟨u, v⟩ ↦ ?_) (fun y hy ↦ ?_)
  · simp only [snd_apply, Set.mem_range, inl_apply, Prod.mk.injEq]
    exact ⟨fun hv ↦ ⟨u, rfl, hv.symm⟩, fun ⟨_, _, hv⟩ ↦ hv.symm⟩
  · simp only [inl_apply, symplecticPlane_apply, zero_mul, sub_zero, snd_apply, flip_apply,
      mul_apply']
  · simpa only [flip_apply, mul_apply', one_mul] using hy 1

end PoincareLefschetzBoundary

end LinearMap
