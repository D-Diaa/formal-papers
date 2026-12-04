module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.Connected.GroupScheme
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Equalizer
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic

/-!
# Group Involutions, Richardson Symmetrization, Descendants, and Fixed Group Schemes

Let $G$ be a group equipped with an involutive automorphism $\theta \in \mathrm{Aut}(G)$
($\theta^2 = 1$). The fixed subgroup $G^\theta = \{g \in G \mid \theta(g) = g\}$ forms a symmetric
subgroup of $G$, and Richardson's symmetrization map $s_\theta : G \to G$,
$s_\theta(g) = g^{-1}\,\theta(g)$, embeds the right coset space $G^\theta \backslash G$ injectively
into the $\theta$-anti-fixed locus $\{x \in G \mid \theta(x) = x^{-1}\}$ while intertwining right
multiplication on $G^\theta \backslash G$ with $\theta$-twisted conjugation
$x \mapsto g^{-1}\,x\,\theta(g)$.

For any $x \in G$ with symmetrization $s = s_\theta(x) = x^{-1}\,\theta(x)$, the centralizer
$G_s \coloneqq Z_G(s)$ is $\theta$-stable, carries the restricted involution $\theta|_{G_s}$
(which agrees on $G_s$ with the descendant twisted involution $\theta_s = \mathrm{conj}(s) \circ
\theta$), and fits into the **descendant symmetrization square**: left translation by $x$ induces
an injective map on right cosets $(G_s)^{\theta|_{G_s}} \backslash G_s \hookrightarrow
G^\theta \backslash G$ whose composition with $s_\theta$ coincides with $s_{\theta|_{G_s}}$
followed by right multiplication by $s$.

In the commutative case $T$, $s_\theta$ is a group homomorphism $T \to T$ with kernel $T^\theta$
taking values in the anti-fixed subgroup $T^{-\theta} = \{t \in T \mid \theta(t) = t^{-1}\}$ and
containing $(T^{-\theta})^2$ in its image. At the level of finite-type affine group schemes
(`TauCeti.FiniteTypeCommHopfAlgCat`), we construct the coordinate Hopf algebras of the fixed
subgroup scheme $G^\theta$ (via `equalizerHopfIdeal`) and, over an algebraically closed field, its
identity component $(G^\theta)^\circ$.

## Main definitions

- `PaperLib.MulAut.IsInvolution`, `PaperLib.MulAut.fixedPointSubgroup`,
  `PaperLib.MulAut.symmetrization`, `PaperLib.MulAut.rightTwistedConj`: group involutions,
  symmetric fixed subgroups $G^\theta$, Richardson symmetrization $g \mapsto g^{-1}\theta(g)$, and
  $\theta$-twisted right conjugation.
- `PaperLib.MulAut.descendantInvolution`, `PaperLib.MulAut.IsInvolution.centralizerInvolution`:
  descendant twisted automorphism $\theta_s = \mathrm{conj}(s) \circ \theta$ and restricted
  involution on the centralizer $Z_G(s)$.
- `PaperLib.MulAut.antiFixedSubgroup`, `PaperLib.MulAut.symmetrizationHom`: commutative torus
  anti-fixed subgroup $T^{-\theta}$ and symmetrization homomorphism $t \mapsto t^{-1}\theta(t)$.
- `PaperLib.FiniteTypeCommHopfAlgCat.fixedSubgroupHopfIdeal`,
  `PaperLib.FiniteTypeCommHopfAlgCat.fixedSubgroupCoordAlg`,
  `PaperLib.FiniteTypeCommHopfAlgCat.fixedSubgroupCoordMap`,
  `PaperLib.FiniteTypeCommHopfAlgCat.liftFixedSubgroupCoordAlg`,
  `PaperLib.FiniteTypeCommHopfAlgCat.fixedIdentityComponentCoordAlg`,
  `PaperLib.FiniteTypeCommHopfAlgCat.fixedIdentityComponentCoordMap`: scheme-theoretic fixed
  subgroup $G^\theta$ and identity component $(G^\theta)^\circ$.

## Main results

- `PaperLib.MulAut.symmetrization_eq_iff`, `PaperLib.MulAut.IsInvolution.theta_symmetrization`,
  `PaperLib.MulAut.IsInvolution.conj_mem_fixedPointSubgroup_iff_of_centralizer`,
  `PaperLib.MulAut.IsInvolution.symmetrization_mul_centralizer`: coset injectivity of
  symmetrization, $\theta$-stability of centralizers $Z_G(s)$ for $\theta(s) = s^{-1}$, injectivity
  of the descendant coset map, and exact commutativity of the descendant symmetrization square
  $s_\theta(x z) = s_{\theta|_{G_s}}(z) \cdot s_\theta(x)$.
- `PaperLib.MulAut.ker_symmetrizationHom`, `PaperLib.MulAut.sq_mem_range_symmetrizationHom`:
  kernel and image properties of $t \mapsto t^{-1}\theta(t)$ on an abelian group.
- `PaperLib.FiniteTypeCommHopfAlgCat.comp_fixedSubgroupCoordMap`,
  `PaperLib.FiniteTypeCommHopfAlgCat.fixedSubgroupCoordMap_comp_lift`,
  `PaperLib.FiniteTypeCommHopfAlgCat.liftFixedSubgroupCoordAlg_unique`: universal coequalizer
  property of the fixed subgroup coordinate Hopf algebra.

## References

- R. W. Richardson, *Orbits, invariants, and representations associated to involutions of
  reductive groups*, Invent. Math. 66 (1982), 287–312.
- T. A. Springer, *Linear Algebraic Groups*, Birkhäuser (1998).
- A. Borel, *Linear Algebraic Groups*, Springer-Verlag (1991).
- J. S. Milne, *Algebraic Groups*, Cambridge University Press (2017).
-/

public section

namespace PaperLib.MulAut

section GroupInvolution

variable {G : Type*} [Group G]

/-- A group automorphism `θ : MulAut G` is an **involution** if `θ (θ g) = g` for every `g : G`. -/
def IsInvolution (θ : MulAut G) : Prop :=
  ∀ g : G, θ (θ g) = g

/-- Equivalence characterising `IsInvolution θ`: `θ (θ g) = g` for all `g : G`. -/
theorem isInvolution_iff {θ : MulAut G} :
    IsInvolution θ ↔ ∀ g : G, θ (θ g) = g :=
  Iff.rfl

/-- `θ : MulAut G` is an involution if and only if `θ ^ 2 = 1` in `MulAut G`. -/
theorem isInvolution_iff_sq_eq_one {θ : MulAut G} :
    IsInvolution θ ↔ θ ^ 2 = 1 := by
  rw [sq, MulEquiv.ext_iff]
  rfl

/-- An involutive automorphism equals its inverse. -/
theorem IsInvolution.symm_eq {θ : MulAut G} (hθ : IsInvolution θ) : θ.symm = θ :=
  MulEquiv.ext fun g ↦ (θ.symm_apply_eq).mpr (hθ g).symm

/-- The **fixed-point subgroup** `G^θ = {g ∈ G | θ g = g}` of an automorphism `θ : MulAut G`. -/
def fixedPointSubgroup (θ : MulAut G) : Subgroup G :=
  MonoidHom.eqLocus θ.toMonoidHom (MonoidHom.id G)

/-- Membership criterion for `fixedPointSubgroup`: `g ∈ G^θ` if and only if `θ g = g`. -/
@[simp, grind =]
theorem mem_fixedPointSubgroup_iff {θ : MulAut G} {g : G} :
    g ∈ fixedPointSubgroup θ ↔ θ g = g :=
  (Iff.rfl)

/-- **Richardson symmetrization** `s_θ(g) = g⁻¹ * θ g` sending right cosets `G^θ \ G` into `G`. -/
def symmetrization (θ : MulAut G) (g : G) : G :=
  g⁻¹ * θ g

/-- Evaluation formula `symmetrization θ g = g⁻¹ * θ g`. -/
@[grind =]
theorem symmetrization_apply (θ : MulAut G) (g : G) :
    symmetrization θ g = g⁻¹ * θ g :=
  (rfl)

/-- Richardson symmetrization maps the identity `1 : G` to `1`. -/
theorem symmetrization_one (θ : MulAut G) : symmetrization θ 1 = 1 := by
  simp [symmetrization_apply]

/-- **$\theta$-twisted right conjugation** `(g, x) ↦ g⁻¹ * x * θ g` on `G`. -/
def rightTwistedConj (θ : MulAut G) (g x : G) : G :=
  g⁻¹ * x * θ g

/-- Evaluation formula `rightTwistedConj θ g x = g⁻¹ * x * θ g`. -/
@[grind =]
theorem rightTwistedConj_apply (θ : MulAut G) (g x : G) :
    rightTwistedConj θ g x = g⁻¹ * x * θ g :=
  (rfl)

/-- Right `θ`-twisted conjugation by the identity `1 : G` acts trivially. -/
theorem rightTwistedConj_one (θ : MulAut G) (x : G) : rightTwistedConj θ 1 x = x := by
  simp [rightTwistedConj_apply]

/-- Right `θ`-twisted conjugation is a right group action of `G` on itself. -/
theorem rightTwistedConj_mul (θ : MulAut G) (g₁ g₂ x : G) :
    rightTwistedConj θ (g₁ * g₂) x = rightTwistedConj θ g₂ (rightTwistedConj θ g₁ x) := by
  simp only [rightTwistedConj_apply, map_mul]
  group

/-- Equivariance of Richardson symmetrization: `s_θ(u * g) = g⁻¹ * s_θ(u) * θ g`. -/
theorem symmetrization_mul (θ : MulAut G) (u g : G) :
    symmetrization θ (u * g) = rightTwistedConj θ g (symmetrization θ u) := by
  simp only [symmetrization_apply, rightTwistedConj_apply, map_mul]
  group

/-- Left invariance of `symmetrization θ` under `h ∈ fixedPointSubgroup θ`. -/
theorem symmetrization_mul_of_mem_fixedPointSubgroup {θ : MulAut G} {h : G}
    (hh : h ∈ fixedPointSubgroup θ) (g : G) :
    symmetrization θ (h * g) = symmetrization θ g := by
  rw [symmetrization_mul, symmetrization_apply, mem_fixedPointSubgroup_iff.mp hh, inv_mul_cancel,
    rightTwistedConj_apply, mul_one, ← symmetrization_apply]

/-- **Coset injectivity of Richardson symmetrization**: `s_θ(g₁) = s_θ(g₂)` if and only if
`g₂ * g₁⁻¹ ∈ G^θ` (i.e., `G^θ g₁ = G^θ g₂`). -/
theorem symmetrization_eq_iff (θ : MulAut G) (g₁ g₂ : G) :
    symmetrization θ g₁ = symmetrization θ g₂ ↔ g₂ * g₁⁻¹ ∈ fixedPointSubgroup θ := by
  rw [mem_fixedPointSubgroup_iff, symmetrization_apply, symmetrization_apply, map_mul, map_inv]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      θ g₂ * (θ g₁)⁻¹ = g₂ * (g₂⁻¹ * θ g₂) * (g₁⁻¹ * θ g₁)⁻¹ * g₁⁻¹ := by group
      _ = g₂ * (g₁⁻¹ * θ g₁) * (g₁⁻¹ * θ g₁)⁻¹ * g₁⁻¹ := by rw [h]
      _ = g₂ * g₁⁻¹ := by group
  · calc
      g₁⁻¹ * θ g₁ = g₂⁻¹ * (g₂ * g₁⁻¹) * θ g₁ := by group
      _ = g₂⁻¹ * (θ g₂ * (θ g₁)⁻¹) * θ g₁ := by rw [← h]
      _ = g₂⁻¹ * θ g₂ := by group

/-- For an involution `θ`, every symmetrization element `s_θ(g)` is `θ`-anti-fixed:
`θ (s_θ(g)) = s_θ(g)⁻¹`. -/
theorem IsInvolution.theta_symmetrization {θ : MulAut G} (hθ : IsInvolution θ) (g : G) :
    θ (symmetrization θ g) = (symmetrization θ g)⁻¹ := by
  rw [symmetrization_apply, map_mul, map_inv, hθ g, mul_inv_rev, inv_inv]

/-- Right twisted conjugation preserves the `θ`-anti-fixed locus `{x : G | θ x = x⁻¹}`. -/
theorem IsInvolution.theta_rightTwistedConj_of_antiFixed {θ : MulAut G} (hθ : IsInvolution θ)
    {x : G} (hx : θ x = x⁻¹) (g : G) :
    θ (rightTwistedConj θ g x) = (rightTwistedConj θ g x)⁻¹ := by
  rw [rightTwistedConj_apply, map_mul, map_mul, map_inv, hx, hθ g]
  group

/-- **Descendant twisted automorphism** `θ_s = conj(s) * θ`, sending `g ↦ s * θ g * s⁻¹`. -/
def descendantInvolution (θ : MulAut G) (s : G) : MulAut G :=
  _root_.MulAut.conj s * θ

/-- Evaluation formula `descendantInvolution θ s g = s * θ g * s⁻¹`. -/
theorem descendantInvolution_apply (θ : MulAut G) (s g : G) :
    descendantInvolution θ s g = s * θ g * s⁻¹ :=
  (rfl)

/-- Whenever `θ s = s⁻¹`, the twisted automorphism `θ_s = conj(s) * θ` is an involution on `G`. -/
theorem IsInvolution.isInvolution_descendantInvolution {θ : MulAut G} (hθ : IsInvolution θ)
    {s : G} (hs : θ s = s⁻¹) : IsInvolution (descendantInvolution θ s) := fun g ↦ by
  simp only [descendantInvolution_apply, map_mul, map_inv, hs, hθ g]
  group

/-- Whenever `θ s = s⁻¹`, `θ` stabilizes the centralizer `Subgroup.centralizer {s}` (`Z_G(s)`). -/
theorem centralizer_theta_mem {θ : MulAut G} {s : G} (hs : θ s = s⁻¹) {z : G}
    (hz : z ∈ Subgroup.centralizer ({s} : Set G)) :
    θ z ∈ Subgroup.centralizer ({s} : Set G) := by
  rw [Subgroup.mem_centralizer_iff] at hz ⊢
  intro y hy
  have hys : y = s := hy
  rw [hys]
  have hsz : s * z = z * s := hz s rfl
  have hθsz : θ (s * z) = θ (z * s) := congrArg θ hsz
  rw [map_mul, map_mul, hs] at hθsz
  calc
    s * θ z = s * (θ z * s⁻¹) * s := by group
    _ = s * (s⁻¹ * θ z) * s := by rw [← hθsz]
    _ = θ z * s := by group

/-- **Restricted involution on the centralizer `Z_G(s)`** for any `θ`-anti-fixed element `s`. -/
def IsInvolution.centralizerInvolution {θ : MulAut G} (hθ : IsInvolution θ)
    {s : G} (hs : θ s = s⁻¹) : MulAut (Subgroup.centralizer ({s} : Set G)) where
  toFun z := ⟨θ z.1, centralizer_theta_mem hs z.2⟩
  invFun z := ⟨θ z.1, centralizer_theta_mem hs z.2⟩
  left_inv z := Subtype.ext (hθ z.1)
  right_inv z := Subtype.ext (hθ z.1)
  map_mul' z₁ z₂ := Subtype.ext (map_mul θ z₁.1 z₂.1)

/-- Coercion of `hθ.centralizerInvolution hs z` back to `G` equals `θ z.1`. -/
theorem IsInvolution.coe_centralizerInvolution_apply {θ : MulAut G} (hθ : IsInvolution θ)
    {s : G} (hs : θ s = s⁻¹) (z : Subgroup.centralizer ({s} : Set G)) :
    (hθ.centralizerInvolution hs z : G) = θ z.1 :=
  (rfl)

/-- The restricted automorphism `hθ.centralizerInvolution hs` on `Z_G(s)` is an involution. -/
theorem IsInvolution.isInvolution_centralizerInvolution {θ : MulAut G} (hθ : IsInvolution θ)
    {s : G} (hs : θ s = s⁻¹) : IsInvolution (hθ.centralizerInvolution hs) :=
  fun z ↦ Subtype.ext (hθ z.1)

/-- On the centralizer `Z_G(s)` of a `θ`-anti-fixed element `s`, the descendant twisted involution
`θ_s = conj(s) * θ` coincides with `θ` (and hence with the restricted involution `θ|_{Z_G(s)}`). -/
theorem descendantInvolution_eq_of_mem_centralizer {θ : MulAut G} {s : G} (hs : θ s = s⁻¹)
    {z : G} (hz : z ∈ Subgroup.centralizer ({s} : Set G)) :
    descendantInvolution θ s z = θ z := by
  have hcomm : s * θ z = θ z * s :=
    Subgroup.mem_centralizer_iff.mp (centralizer_theta_mem hs hz) s rfl
  rw [descendantInvolution_apply, hcomm]
  group

/-- **Descendant coset injectivity criterion**: for `x : G` and `s = s_θ(x) = x⁻¹ * θ x`, an
element `z ∈ Z_G(s)` satisfies `x * z * x⁻¹ ∈ G^θ` if and only if `z ∈ (Z_G(s))^θ`. Consequently,
`z ↦ G^θ (x * z)` induces a well-defined injective map `(Z_G(s))^θ \ Z_G(s) → G^θ \ G`. -/
theorem IsInvolution.conj_mem_fixedPointSubgroup_iff_of_centralizer {θ : MulAut G}
    (hθ : IsInvolution θ) (x : G) (z : Subgroup.centralizer ({symmetrization θ x} : Set G)) :
    x * z.1 * x⁻¹ ∈ fixedPointSubgroup θ ↔
      z ∈ fixedPointSubgroup (hθ.centralizerInvolution (hθ.theta_symmetrization x)) := by
  rw [mem_fixedPointSubgroup_iff, mem_fixedPointSubgroup_iff, Subtype.ext_iff,
    coe_centralizerInvolution_apply, map_mul, map_mul, map_inv]
  have hθx : θ x = x * symmetrization θ x := by
    rw [symmetrization_apply]
    group
  have hθz_mem := centralizer_theta_mem (hθ.theta_symmetrization x) z.2
  have hcomm : symmetrization θ x * θ z.1 = θ z.1 * symmetrization θ x :=
    Subgroup.mem_centralizer_iff.mp hθz_mem (symmetrization θ x) rfl
  have hlhs : θ x * θ z.1 * (θ x)⁻¹ = x * θ z.1 * x⁻¹ := by
    rw [hθx, mul_inv_rev, mul_assoc x (symmetrization θ x) (θ z.1), hcomm]
    group
  rw [hlhs]
  exact ⟨fun h ↦ by
      have h' := congrArg (fun u ↦ x⁻¹ * u * x) h
      simpa [mul_assoc] using h',
    fun h ↦ by rw [h]⟩

/-- **Descendant symmetrization commutative square**: for `x : G`, `s = s_θ(x)`, and any
`z ∈ Z_G(s)`, `s_θ(x * z) = s_{θ|_{Z_G(s)}}(z) * s_θ(x)`. -/
theorem IsInvolution.symmetrization_mul_centralizer {θ : MulAut G} (hθ : IsInvolution θ)
    (x : G) (z : Subgroup.centralizer ({symmetrization θ x} : Set G)) :
    symmetrization θ (x * z.1) =
      (↑(symmetrization (hθ.centralizerInvolution (hθ.theta_symmetrization x)) z) : G) *
        symmetrization θ x := by
  have hθz_mem := centralizer_theta_mem (hθ.theta_symmetrization x) z.2
  have hcomm : symmetrization θ x * θ z.1 = θ z.1 * symmetrization θ x :=
    Subgroup.mem_centralizer_iff.mp hθz_mem (symmetrization θ x) rfl
  change (x * z.1)⁻¹ * θ (x * z.1) = (z.1⁻¹ * θ z.1) * symmetrization θ x
  calc
    (x * z.1)⁻¹ * θ (x * z.1) = z.1⁻¹ * (x⁻¹ * θ x) * θ z.1 := by
      rw [map_mul]
      group
    _ = z.1⁻¹ * (symmetrization θ x * θ z.1) := by
      rw [← symmetrization_apply]
      group
    _ = (z.1⁻¹ * θ z.1) * symmetrization θ x := by
      rw [hcomm]
      group

/-- Coordinate-swap involution on `A × A`. -/
theorem isInvolution_prodComm (A : Type*) [Group A] :
    IsInvolution (MulEquiv.prodComm : MulAut (A × A)) :=
  fun _ ↦ rfl

end GroupInvolution

/-! ### Commutative Torus Fixed/Anti-Fixed Subgroups and Symmetrization Homomorphism -/

section CommGroupInvolution

variable {T : Type*} [CommGroup T]

/-- The **anti-fixed subgroup** `T^{-θ} = {t ∈ T | θ t = t⁻¹}` of an abelian group `T`. -/
def antiFixedSubgroup (θ : MulAut T) : Subgroup T where
  carrier := {t : T | θ t = t⁻¹}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change θ (a * b) = (a * b)⁻¹
    rw [map_mul, ha, hb, mul_inv_rev, mul_comm]
  inv_mem' {a} ha := by
    change θ a⁻¹ = (a⁻¹)⁻¹
    rw [map_inv, ha]

/-- Membership criterion for `antiFixedSubgroup`: `t ∈ T^{-θ}` if and only if `θ t = t⁻¹`. -/
@[simp, grind =]
theorem mem_antiFixedSubgroup_iff {θ : MulAut T} {t : T} :
    t ∈ antiFixedSubgroup θ ↔ θ t = t⁻¹ :=
  (Iff.rfl)

/-- On an abelian group `T`, Richardson symmetrization `t ↦ t⁻¹ * θ t` is a group homomorphism. -/
def symmetrizationHom (θ : MulAut T) : T →* T where
  toFun := symmetrization θ
  map_one' := symmetrization_one θ
  map_mul' a b := by
    simp only [symmetrization_apply, map_mul, mul_inv_rev]
    rw [mul_comm b⁻¹ a⁻¹, mul_mul_mul_comm]

/-- Evaluation formula `symmetrizationHom θ t = t⁻¹ * θ t`. -/
theorem symmetrizationHom_apply (θ : MulAut T) (t : T) :
    symmetrizationHom θ t = t⁻¹ * θ t :=
  (rfl)

/-- The kernel of `symmetrizationHom θ : T →* T` is `fixedPointSubgroup θ` (`T^θ`). -/
@[simp]
theorem ker_symmetrizationHom (θ : MulAut T) :
    (symmetrizationHom θ).ker = fixedPointSubgroup θ := by
  ext t
  rw [MonoidHom.mem_ker, symmetrizationHom_apply, inv_mul_eq_one, eq_comm,
    mem_fixedPointSubgroup_iff]

/-- For an involution `θ` on `T`, `symmetrizationHom θ` lands inside `antiFixedSubgroup θ`. -/
theorem IsInvolution.symmetrizationHom_mem_antiFixedSubgroup {θ : MulAut T} (hθ : IsInvolution θ)
    (t : T) : symmetrizationHom θ t ∈ antiFixedSubgroup θ :=
  hθ.theta_symmetrization t

/-- Every square `t ^ 2` of an anti-fixed element `t ∈ T^{-θ}` lies in the range of
`symmetrizationHom θ` (via `symmetrizationHom θ t⁻¹ = t ^ 2`). -/
theorem sq_mem_range_symmetrizationHom {θ : MulAut T} {t : T} (ht : t ∈ antiFixedSubgroup θ) :
    t ^ 2 ∈ (symmetrizationHom θ).range := by
  refine ⟨t⁻¹, ?_⟩
  rw [symmetrizationHom_apply, inv_inv, map_inv, mem_antiFixedSubgroup_iff.mp ht, inv_inv, sq]

end CommGroupInvolution

end PaperLib.MulAut

/-! ### Fixed Subgroup Schemes $G^\theta$ and Identity Component $(G^\theta)^\circ$ -/

namespace PaperLib.FiniteTypeCommHopfAlgCat

open CategoryTheory
open TauCeti
open TauCeti.FiniteTypeCommHopfAlgCat

universe u

section FixedSubgroupScheme

variable {R : Type u} [CommRing R] {G : FiniteTypeCommHopfAlgCat.{u, u} R}

/-- The **fixed-subgroup Hopf ideal** of `G` cut out by equalizing an endomorphism `θ : G ⟶ G` with
`𝟙 G`. -/
noncomputable def fixedSubgroupHopfIdeal (θ : G ⟶ G) : HopfIdeal R G :=
  TauCeti.CommHopfAlgCat.equalizerHopfIdeal θ.hom (𝟙 G.obj)

/-- The **coordinate Hopf algebra of the fixed subgroup scheme $G^\theta$** in
`FiniteTypeCommHopfAlgCat R`. -/
noncomputable abbrev fixedSubgroupCoordAlg (θ : G ⟶ G) : FiniteTypeCommHopfAlgCat.{u, u} R :=
  quotient G (fixedSubgroupHopfIdeal θ)

/-- Coordinate quotient morphism `G ⟶ fixedSubgroupCoordAlg θ`, contravariantly dual to the closed
subgroup immersion $G^\theta \hookrightarrow G$. -/
noncomputable def fixedSubgroupCoordMap (θ : G ⟶ G) : G ⟶ fixedSubgroupCoordAlg θ :=
  mkQuotient G (fixedSubgroupHopfIdeal θ)

/-- The quotient morphism `fixedSubgroupCoordMap θ` coequalizes `θ` and `𝟙 G`. -/
@[simp, reassoc]
theorem comp_fixedSubgroupCoordMap (θ : G ⟶ G) :
    θ ≫ fixedSubgroupCoordMap θ = fixedSubgroupCoordMap θ := by
  apply (forget₂ (FiniteTypeCommHopfAlgCat.{u, u} R) (_root_.CommHopfAlgCat.{u} R)).map_injective
  rw [Functor.map_comp]
  have h := TauCeti.CommHopfAlgCat.comp_mkQuotient_equalizerHopfIdeal θ.hom (𝟙 G.obj)
  rw [Category.id_comp] at h
  exact h

/-- Universal coequalizer factorization for `fixedSubgroupCoordAlg θ`: any `p : G ⟶ T` satisfying
`θ ≫ p = p` factors uniquely through `fixedSubgroupCoordMap θ`. -/
noncomputable def liftFixedSubgroupCoordAlg {T : FiniteTypeCommHopfAlgCat.{u, u} R}
    (θ : G ⟶ G) (p : G ⟶ T) (hp : θ ≫ p = p) : fixedSubgroupCoordAlg θ ⟶ T :=
  ObjectProperty.homMk <|
    TauCeti.CommHopfAlgCat.liftQuotient (fixedSubgroupHopfIdeal θ) p.hom <|
      (TauCeti.CommHopfAlgCat.equalizerHopfIdeal_toIdeal_le_ker_iff θ.hom (𝟙 G.obj) p.hom).mpr <| by
        have hp' := congrArg
          ((forget₂ (FiniteTypeCommHopfAlgCat.{u, u} R) (_root_.CommHopfAlgCat.{u} R)).map) hp
        rw [Functor.map_comp] at hp'
        rw [Category.id_comp]
        exact hp'

/-- Precomposing `liftFixedSubgroupCoordAlg θ p hp` with `fixedSubgroupCoordMap θ` recovers `p`. -/
@[simp, reassoc]
theorem fixedSubgroupCoordMap_comp_lift {T : FiniteTypeCommHopfAlgCat.{u, u} R}
    (θ : G ⟶ G) (p : G ⟶ T) (hp : θ ≫ p = p) :
    fixedSubgroupCoordMap θ ≫ liftFixedSubgroupCoordAlg θ p hp = p := by
  apply (forget₂ (FiniteTypeCommHopfAlgCat.{u, u} R) (_root_.CommHopfAlgCat.{u} R)).map_injective
  exact CommHopfAlgCat.mkQuotient_comp_liftQuotient (fixedSubgroupHopfIdeal θ) p.hom _

/-- Uniqueness of the universal coequalizer factorization through `fixedSubgroupCoordMap θ`. -/
theorem liftFixedSubgroupCoordAlg_unique {T : FiniteTypeCommHopfAlgCat.{u, u} R}
    (θ : G ⟶ G) (p : G ⟶ T) (hp : θ ≫ p = p)
    (q : fixedSubgroupCoordAlg θ ⟶ T) (hq : fixedSubgroupCoordMap θ ≫ q = p) :
    q = liftFixedSubgroupCoordAlg θ p hp :=
  mkQuotient_hom_ext (hq.trans (fixedSubgroupCoordMap_comp_lift θ p hp).symm)

end FixedSubgroupScheme

section IdentityComponent

variable {k : Type u} [Field k] [IsAlgClosed k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- Coordinate Hopf algebra of the **connected fixed subgroup scheme $(G^\theta)^\circ$** over an
algebraically closed field `k`. -/
noncomputable abbrev fixedIdentityComponentCoordAlg (θ : G ⟶ G) :
    FiniteTypeCommHopfAlgCat.{u, u} k :=
  identityComponent (fixedSubgroupCoordAlg θ)

/-- Composite coordinate morphism `G ⟶ fixedSubgroupCoordAlg θ ⟶ fixedIdentityComponentCoordAlg θ`,
contravariantly dual to the closed immersion $(G^\theta)^\circ \hookrightarrow G^\theta
\hookrightarrow G$. -/
noncomputable def fixedIdentityComponentCoordMap (θ : G ⟶ G) :
    G ⟶ fixedIdentityComponentCoordAlg θ :=
  fixedSubgroupCoordMap θ ≫ identityComponentCoordinateMap (fixedSubgroupCoordAlg θ)

/-- The composite morphism `fixedIdentityComponentCoordMap θ` coequalizes `θ` and `𝟙 G`. -/
@[simp, reassoc]
theorem comp_fixedIdentityComponentCoordMap (θ : G ⟶ G) :
    θ ≫ fixedIdentityComponentCoordMap θ = fixedIdentityComponentCoordMap θ := by
  rw [fixedIdentityComponentCoordMap, comp_fixedSubgroupCoordMap_assoc]

end IdentityComponent

end PaperLib.FiniteTypeCommHopfAlgCat
