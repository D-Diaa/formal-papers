module

public import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Brauer Configurations, Polygons, Vertices, Valencies, and Mixin Classes

This module defines ribbon-angle Brauer configurations $\Gamma = (H, \sigma, \psi, \mathfrak{m})$
on a half-edge (angle) type $H$ directly on canonical `Mathlib` permutation and quotient carriers:
cyclic vertex permutations $\sigma \in \mathrm{Perm}(H)$, polygon partitions $\psi$, vertices as
$\sigma$-orbits $H / \langle \sigma \rangle$, positive vertex multiplicities $\mathfrak{m}$,
valencies $\mathrm{val}(w)$, special cycle lengths $\ell(h)$, polygon sizes and edges, partner
angle involutions, occurrence numbers $\mathrm{occ}(w, U)$, self-folded polygons, external and
truncated vertices, and `Prop`-valued mixin typeclasses for multiplicity-freeness, angle
connectedness, nondegeneracy, and Brauer graphs.

## Main declarations

- `BrauerConfiguration`: a ribbon-angle Brauer configuration $(H, \sigma, \psi, \mathfrak{m})$ on a
  half-edge type $H$ with non-empty angle set, positive vertex multiplicities, and polygons of
  cardinality at least $2$.
- `BrauerConfiguration.Vertex`, `BrauerConfiguration.s`, `BrauerConfiguration.Polygon`,
  `BrauerConfiguration.polygonOf`: vertex quotient $H / \langle \sigma \rangle$, canonical vertex
  projection $s$, polygon quotient $H / \psi$, and polygon projection $h \mapsto [h]$.
- `BrauerConfiguration.valency`, `BrauerConfiguration.specialCycleLength`,
  `BrauerConfiguration.polygonSize`, `BrauerConfiguration.IsNGon`, `BrauerConfiguration.IsEdge`,
  `BrauerConfiguration.partner`, `BrauerConfiguration.occ`, `BrauerConfiguration.IsSelfFolded`:
  vertex valency, special cycle length $\ell(h) = \mathfrak{m}(s(h))\,\mathrm{val}(s(h))$, polygon
  cardinality, $n$-gons, edges ($2$-gons), edge-partner involution $\overline{h}$, occurrence
  numbers $\mathrm{occ}(w, U)$, and self-folded polygons.
- `BrauerConfiguration.IsExternal`, `BrauerConfiguration.IsTruncated`,
  `BrauerConfiguration.IsMultiplicityFree`, `BrauerConfiguration.componentSetoid`,
  `BrauerConfiguration.IsConnected`, `BrauerConfiguration.isConnected_iff_subsingleton_quotient`,
  `BrauerConfiguration.IsNondegenerate`, `BrauerConfiguration.IsBrauerGraph`: external and
  truncated vertex predicates, connected-component setoid, and idiomatic `Prop`-valued mixin
  classes on Brauer configurations.
-/

@[expose] public section

section BrauerConfigurationFoundations

/-- A *Brauer configuration* $\Gamma = (H, \sigma, \psi, \mathfrak{m})$ in ribbon-angle
presentation on a half-edge (angle) type $H$:
- `BrauerConfiguration.σ` is a permutation $\sigma \in \mathrm{Perm}(H)$ encoding the cyclic
  ordering of angles around each vertex orbit in $H / \langle \sigma \rangle$;
- `BrauerConfiguration.ψ` is a `Setoid` on $H$ partitioning $H$ into polygons $H / \psi$;
- `BrauerConfiguration.m` assigns a positive integer multiplicity $\mathfrak{m}(w) \ge 1$ to each
  vertex orbit $w \in H / \langle \sigma \rangle$ (`Quotient (Equiv.Perm.SameCycle.setoid σ)`);
- $H$ is non-empty and every polygon contains at least two distinct angles.

Nondegeneracy (the absence of polygons whose incident vertices are all truncated), connectedness,
multiplicity-freeness, and the $2$-gon Brauer graph condition are expressed as `Prop`-valued mixin
typeclasses (`BrauerConfiguration.IsNondegenerate`, `BrauerConfiguration.IsConnected`,
`BrauerConfiguration.IsMultiplicityFree`, `BrauerConfiguration.IsBrauerGraph`). -/
@[ext]
structure BrauerConfiguration (H : Type*) where
  /-- Permutation $\sigma : H \simeq H$ giving the cyclic ordering around each vertex. -/
  σ : Equiv.Perm H
  /-- Equivalence relation $\psi$ partitioning $H$ into polygons. -/
  ψ : Setoid H
  /-- Vertex multiplicity map $\mathfrak{m} : H / \langle \sigma \rangle \to \mathbb{N}$. -/
  m : Quotient (Equiv.Perm.SameCycle.setoid σ) → ℕ
  /-- Angle non-emptiness: $H$ has at least one half-edge. -/
  nonempty_angle : Nonempty H
  /-- Multiplicity positivity: every vertex orbit $w \in H / \langle \sigma \rangle$ satisfies
  $\mathfrak{m}(w) \ge 1$. -/
  m_pos : ∀ w : Quotient (Equiv.Perm.SameCycle.setoid σ), 0 < m w
  /-- Polygon non-degeneracy: every angle $h \in H$ shares its polygon with at least one distinct
  angle $h' \neq h$. -/
  exists_ne_ψ : ∀ h : H, ∃ h' : H, h' ≠ h ∧ ψ h h'

namespace BrauerConfiguration

/-- Projection of `BrauerConfiguration.σ` on a constructor application `BrauerConfiguration.mk`. -/
@[simp]
lemma mk_σ {H : Type*} (σ : Equiv.Perm H) (ψ : Setoid H)
    (m : Quotient (Equiv.Perm.SameCycle.setoid σ) → ℕ) (hne : Nonempty H)
    (hm : ∀ w : Quotient (Equiv.Perm.SameCycle.setoid σ), 0 < m w)
    (hψ : ∀ h : H, ∃ h' : H, h' ≠ h ∧ ψ h h') :
    (BrauerConfiguration.mk σ ψ m hne hm hψ).σ = σ := rfl

/-- Projection of `BrauerConfiguration.ψ` on a constructor application `BrauerConfiguration.mk`. -/
@[simp]
lemma mk_ψ {H : Type*} (σ : Equiv.Perm H) (ψ : Setoid H)
    (m : Quotient (Equiv.Perm.SameCycle.setoid σ) → ℕ) (hne : Nonempty H)
    (hm : ∀ w : Quotient (Equiv.Perm.SameCycle.setoid σ), 0 < m w)
    (hψ : ∀ h : H, ∃ h' : H, h' ≠ h ∧ ψ h h') :
    (BrauerConfiguration.mk σ ψ m hne hm hψ).ψ = ψ := rfl

/-- Projection of `BrauerConfiguration.m` on a constructor application `BrauerConfiguration.mk`. -/
@[simp]
lemma mk_m {H : Type*} (σ : Equiv.Perm H) (ψ : Setoid H)
    (m : Quotient (Equiv.Perm.SameCycle.setoid σ) → ℕ) (hne : Nonempty H)
    (hm : ∀ w : Quotient (Equiv.Perm.SameCycle.setoid σ), 0 < m w)
    (hψ : ∀ h : H, ∃ h' : H, h' ≠ h ∧ ψ h h') :
    (BrauerConfiguration.mk σ ψ m hne hm hψ).m = m := rfl

variable {H : Type*}

/-- Every Brauer configuration on $H$ has a non-empty angle type $H$. -/
theorem nonempty (Γ : BrauerConfiguration H) : Nonempty H := Γ.nonempty_angle

/-- Every Brauer configuration on $H$ forces $H$ to have at least two distinct angles (`Nontrivial
H`), since $H$ is non-empty and every polygon has at least two distinct angles. -/
theorem nontrivial (Γ : BrauerConfiguration H) : Nontrivial H :=
  let ⟨h⟩ := Γ.nonempty_angle; let ⟨h', hne, _⟩ := Γ.exists_ne_ψ h; ⟨⟨h', h, hne⟩⟩

/-- The type of *vertices* $\Gamma_0 = H / \langle \sigma \rangle$ of a Brauer configuration
$\Gamma$, defined as the quotient of $H$ by `Equiv.Perm.SameCycle.setoid` $\Gamma.\sigma$. -/
def Vertex (Γ : BrauerConfiguration H) : Type _ := Quotient (Equiv.Perm.SameCycle.setoid Γ.σ)

/-- Definitional unfolding of `BrauerConfiguration.Vertex` as the quotient by
`Equiv.Perm.SameCycle.setoid Γ.σ`. -/
lemma vertex_def (Γ : BrauerConfiguration H) :
    Γ.Vertex = Quotient (Equiv.Perm.SameCycle.setoid Γ.σ) := rfl

/-- Decidable `Equiv.Perm.SameCycle` instance for $\Gamma.\sigma$ on a finite decidable half-edge
type. -/
instance instDecidableRelSameCycle [Fintype H] [DecidableEq H] (Γ : BrauerConfiguration H) :
    DecidableRel (Equiv.Perm.SameCycle.setoid Γ.σ).r :=
  inferInstanceAs (DecidableRel Γ.σ.SameCycle)

/-- `Fintype` instance for `BrauerConfiguration.Vertex` when $H$ is finite and decidable. -/
instance instFintypeVertex [Fintype H] [DecidableEq H] (Γ : BrauerConfiguration H) :
    Fintype Γ.Vertex :=
  Quotient.fintype (Equiv.Perm.SameCycle.setoid Γ.σ)

/-- Decidable equality on `BrauerConfiguration.Vertex` when $H$ is finite and decidable. -/
instance instDecidableEqVertex [Fintype H] [DecidableEq H] (Γ : BrauerConfiguration H) :
    DecidableEq Γ.Vertex :=
  inferInstanceAs (DecidableEq (Quotient (Equiv.Perm.SameCycle.setoid Γ.σ)))

/-- The canonical vertex-orbit projection $s : H \to H / \langle \sigma \rangle$ sending each angle
$h \in H$ to the vertex orbit containing $h$. -/
def s (Γ : BrauerConfiguration H) (h : H) : Γ.Vertex :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid Γ.σ) h

/-- Definitional unfolding of `BrauerConfiguration.s` as the quotient map
`Quotient.mk (Equiv.Perm.SameCycle.setoid Γ.σ)`. -/
lemma s_def (Γ : BrauerConfiguration H) (h : H) :
    Γ.s h = Quotient.mk (Equiv.Perm.SameCycle.setoid Γ.σ) h := rfl

/-- The vertex projection `BrauerConfiguration.s` is surjective onto
`BrauerConfiguration.Vertex`. -/
theorem s_surjective (Γ : BrauerConfiguration H) : Function.Surjective Γ.s :=
  Quotient.mk_surjective

/-- Finite vertex type instance for `BrauerConfiguration.Vertex` when $H$ is finite. -/
instance instFiniteVertex [Finite H] (Γ : BrauerConfiguration H) : Finite Γ.Vertex :=
  Finite.of_surjective Γ.s Γ.s_surjective

/-- The vertex type $\Gamma_0$ of any Brauer configuration $\Gamma$ is non-empty. -/
theorem vertex_nonempty (Γ : BrauerConfiguration H) : Nonempty Γ.Vertex :=
  let ⟨h⟩ := Γ.nonempty_angle; ⟨Γ.s h⟩

/-- Every vertex $w \in \Gamma_0$ of a Brauer configuration satisfies $1 \le \mathfrak{m}(w)$. -/
theorem one_le_m (Γ : BrauerConfiguration H) (w : Γ.Vertex) : 1 ≤ Γ.m w := Γ.m_pos w

/-- Every vertex $w \in \Gamma_0$ of a Brauer configuration has nonzero multiplicity
$\mathfrak{m}(w) \neq 0$. -/
theorem m_ne_zero (Γ : BrauerConfiguration H) (w : Γ.Vertex) : Γ.m w ≠ 0 := (Γ.m_pos w).ne'

/-- Two angles $h_1, h_2 \in H$ lie at the same vertex ($s(h_1) = s(h_2)$) if and only if they lie
in the same $\sigma$-cycle (`Equiv.Perm.SameCycle`). -/
@[simp, grind =]
theorem s_eq_iff (Γ : BrauerConfiguration H) {h₁ h₂ : H} :
    Γ.s h₁ = Γ.s h₂ ↔ Γ.σ.SameCycle h₁ h₂ := Quotient.eq

/-- Applying $\sigma$ preserves the incident vertex: $s(\sigma(h)) = s(h)$. -/
@[simp, grind =]
theorem s_σ (Γ : BrauerConfiguration H) (h : H) : Γ.s (Γ.σ h) = Γ.s h :=
  (Γ.s_eq_iff).mpr ⟨-1, by simp⟩

/-- Applying $\sigma^{-1}$ preserves the incident vertex: $s(\sigma^{-1}(h)) = s(h)$. -/
@[simp, grind =]
theorem s_σ_symm (Γ : BrauerConfiguration H) (h : H) : Γ.s (Γ.σ.symm h) = Γ.s h := by
  simpa using (Γ.s_σ (Γ.σ.symm h)).symm

/-- Iterating $\sigma$ preserves the incident vertex: $s(\sigma^k(h)) = s(h)$ for all
$k \in \mathbb{N}$. -/
@[simp, grind =]
theorem s_σ_pow (Γ : BrauerConfiguration H) (k : ℕ) (h : H) : Γ.s ((Γ.σ ^ k) h) = Γ.s h :=
  (Γ.s_eq_iff).mpr Equiv.Perm.SameCycle.rfl.pow_left

/-- Iterating $\sigma^{-1}$ preserves the incident vertex: $s((\sigma^{-1})^k(h)) = s(h)$ for all
$k \in \mathbb{N}$. -/
@[simp, grind =]
lemma s_σ_symm_pow (Γ : BrauerConfiguration H) (k : ℕ) (h : H) :
    Γ.s ((Γ.σ.symm ^ k) h) = Γ.s h := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, Γ.s_σ_symm, ih]

/-- Integer powers of $\sigma$ preserve the incident vertex: $s(\sigma^z(h)) = s(h)$ for all
$z \in \mathbb{Z}$. -/
@[simp, grind =]
theorem s_σ_zpow (Γ : BrauerConfiguration H) (z : ℤ) (h : H) : Γ.s ((Γ.σ ^ z) h) = Γ.s h :=
  (Γ.s_eq_iff).mpr Equiv.Perm.SameCycle.rfl.zpow_left

/-- Two Brauer configurations on $H$ with equal permutations, equal polygon partitions, and equal
multiplicities evaluated at every angle $h \in H$ are equal. -/
lemma ext_of_σ_ψ_m_s {Γ₁ Γ₂ : BrauerConfiguration H} (hσ : Γ₁.σ = Γ₂.σ) (hψ : Γ₁.ψ = Γ₂.ψ)
    (hm : ∀ h : H, Γ₁.m (Γ₁.s h) = Γ₂.m (Γ₂.s h)) : Γ₁ = Γ₂ := by
  rcases Γ₁ with ⟨σ₁, ψ₁, m₁, _, _, _⟩; rcases Γ₂ with ⟨σ₂, ψ₂, m₂, _, _, _⟩
  dsimp only at hσ hψ hm; subst hσ; subst hψ
  congr 1; funext w
  obtain ⟨h, rfl⟩ := Quotient.mk_surjective w
  exact hm h

/-- The type of *polygons* $\Gamma_1 = H / \psi$ of a Brauer configuration $\Gamma$. -/
def Polygon (Γ : BrauerConfiguration H) : Type _ := Quotient Γ.ψ

/-- Definitional unfolding of `BrauerConfiguration.Polygon` as `Quotient Γ.ψ`. -/
lemma polygon_def (Γ : BrauerConfiguration H) : Γ.Polygon = Quotient Γ.ψ := rfl

/-- `Fintype` instance on `BrauerConfiguration.Polygon` when $H$ is finite and $\psi$ is
decidable. -/
instance instFintypePolygon [Fintype H] (Γ : BrauerConfiguration H) [DecidableRel Γ.ψ.r] :
    Fintype Γ.Polygon := Quotient.fintype Γ.ψ

/-- Decidable equality on `BrauerConfiguration.Polygon` when $\psi$ is decidable. -/
instance instDecidableEqPolygon (Γ : BrauerConfiguration H) [DecidableRel Γ.ψ.r] :
    DecidableEq Γ.Polygon := inferInstanceAs (DecidableEq (Quotient Γ.ψ))

/-- The canonical polygon projection $h \mapsto [h]$ sending an angle $h \in H$ to its polygon in
$H / \psi$. -/
def polygonOf (Γ : BrauerConfiguration H) (h : H) : Γ.Polygon := Quotient.mk Γ.ψ h

/-- Definitional unfolding of `BrauerConfiguration.polygonOf` as `Quotient.mk Γ.ψ h`. -/
lemma polygonOf_def (Γ : BrauerConfiguration H) (h : H) : Γ.polygonOf h = Quotient.mk Γ.ψ h := rfl

/-- The polygon projection `BrauerConfiguration.polygonOf` is surjective onto
`BrauerConfiguration.Polygon`. -/
theorem polygonOf_surjective (Γ : BrauerConfiguration H) : Function.Surjective Γ.polygonOf :=
  Quotient.mk_surjective

/-- Finite polygon type instance for `BrauerConfiguration.Polygon` when $H$ is finite. -/
instance instFinitePolygon [Finite H] (Γ : BrauerConfiguration H) : Finite Γ.Polygon :=
  Finite.of_surjective Γ.polygonOf Γ.polygonOf_surjective

/-- The polygon type $\Gamma_1$ of any Brauer configuration $\Gamma$ is non-empty. -/
theorem polygon_nonempty (Γ : BrauerConfiguration H) : Nonempty Γ.Polygon :=
  let ⟨h⟩ := Γ.nonempty_angle; ⟨Γ.polygonOf h⟩

/-- Two angles $h_1, h_2 \in H$ belong to the same polygon ($[h_1] = [h_2]$) if and only if they
are related by $\psi$. -/
@[simp, grind =]
theorem polygonOf_eq_iff (Γ : BrauerConfiguration H) {h₁ h₂ : H} :
    Γ.polygonOf h₁ = Γ.polygonOf h₂ ↔ Γ.ψ h₁ h₂ := Quotient.eq

/-- Every polygon $U \in H / \psi$ has at least one member angle $h \in H$ with $[h] = U$. -/
theorem exists_polygonOf_eq (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    ∃ h : H, Γ.polygonOf h = U := Γ.polygonOf_surjective U

/-- Every angle $h \in H$ shares its polygon $[h]$ with at least one distinct angle $h' \neq h$. -/
theorem exists_ne_polygonOf_eq (Γ : BrauerConfiguration H) (h : H) :
    ∃ h' : H, h' ≠ h ∧ Γ.polygonOf h' = Γ.polygonOf h :=
  let ⟨h', hne, hψ⟩ := Γ.exists_ne_ψ h; ⟨h', hne, (Γ.polygonOf_eq_iff).mpr (Γ.ψ.symm hψ)⟩

/-- Set of angles incident to a vertex $w \in \Gamma_0$: $s^{-1}(w) = \{h \in H \mid s(h) = w\}$. -/
def vertexAngles (Γ : BrauerConfiguration H) (w : Γ.Vertex) : Set H := {h : H | Γ.s h = w}

/-- Definitional unfolding of `BrauerConfiguration.vertexAngles`. -/
lemma vertexAngles_def (Γ : BrauerConfiguration H) (w : Γ.Vertex) :
    Γ.vertexAngles w = {h : H | Γ.s h = w} := rfl

/-- Membership characterization for `BrauerConfiguration.vertexAngles`. -/
@[simp, grind =]
lemma mem_vertexAngles_iff (Γ : BrauerConfiguration H) {w : Γ.Vertex} {h : H} :
    h ∈ Γ.vertexAngles w ↔ Γ.s h = w := Iff.rfl

/-- Set of angles belonging to a polygon $U \in \Gamma_1$: $\{h \in H \mid [h] = U\}$. -/
def polygonAngles (Γ : BrauerConfiguration H) (U : Γ.Polygon) : Set H :=
  {h : H | Γ.polygonOf h = U}

/-- Definitional unfolding of `BrauerConfiguration.polygonAngles`. -/
lemma polygonAngles_def (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    Γ.polygonAngles U = {h : H | Γ.polygonOf h = U} := rfl

/-- Membership characterization for `BrauerConfiguration.polygonAngles`. -/
@[simp, grind =]
lemma mem_polygonAngles_iff (Γ : BrauerConfiguration H) {U : Γ.Polygon} {h : H} :
    h ∈ Γ.polygonAngles U ↔ Γ.polygonOf h = U := Iff.rfl

/-- Every polygon $U \in \Gamma_1$ of a Brauer configuration has at least two distinct angles in
`BrauerConfiguration.polygonAngles` $U$. -/
theorem nontrivial_polygonAngles (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    (Γ.polygonAngles U).Nontrivial := by
  obtain ⟨h, rfl⟩ := Γ.exists_polygonOf_eq U
  obtain ⟨h', hne, hp⟩ := Γ.exists_ne_polygonOf_eq h
  exact ⟨h', hp, h, rfl, hne⟩

end BrauerConfiguration

end BrauerConfigurationFoundations

section ValencyTruncationAndMultiplicity

namespace BrauerConfiguration

variable {H : Type*}

private lemma minimalPeriod_dvd_of_sameCycle {σ : Equiv.Perm H} {h₁ h₂ : H}
    (hsc : σ.SameCycle h₁ h₂) :
    Function.minimalPeriod σ h₂ ∣ Function.minimalPeriod σ h₁ := by
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  rcases hsc with ⟨k, rfl⟩
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
  have hcomm : (σ ^ Function.minimalPeriod σ h₁) ((σ ^ k) h₁) =
      (σ ^ k) ((σ ^ Function.minimalPeriod σ h₁) h₁) := by
    simp only [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_comm]
  rw [hcomm, Equiv.Perm.coe_pow, Function.isPeriodicPt_minimalPeriod σ h₁]

/-- Minimal period $\mathrm{val}(s(h))$ of an angle $h \in H$ under $\sigma$, equal to
`Function.minimalPeriod` $\Gamma.\sigma$ $h$. -/
noncomputable def anglePeriod (Γ : BrauerConfiguration H) (h : H) : ℕ :=
  Function.minimalPeriod Γ.σ h

/-- Definitional unfolding of `BrauerConfiguration.anglePeriod` as
`Function.minimalPeriod Γ.σ h`. -/
lemma anglePeriod_def (Γ : BrauerConfiguration H) (h : H) :
    Γ.anglePeriod h = Function.minimalPeriod Γ.σ h := rfl

/-- `BrauerConfiguration.anglePeriod` is invariant along $\sigma$-orbits. -/
theorem anglePeriod_eq_of_sameCycle (Γ : BrauerConfiguration H) {h₁ h₂ : H}
    (hsc : Γ.σ.SameCycle h₁ h₂) : Γ.anglePeriod h₁ = Γ.anglePeriod h₂ :=
  Nat.dvd_antisymm (minimalPeriod_dvd_of_sameCycle hsc.symm) (minimalPeriod_dvd_of_sameCycle hsc)

/-- The *valency* $\mathrm{val}(w)$ of a vertex $w \in H / \langle \sigma \rangle$, well-defined as
the minimal period of any angle $h \in s^{-1}(w)$ under $\sigma$. -/
noncomputable def valency (Γ : BrauerConfiguration H) (w : Γ.Vertex) : ℕ :=
  Quotient.liftOn w Γ.anglePeriod fun _ _ hsc ↦ Γ.anglePeriod_eq_of_sameCycle hsc

/-- Definitional unfolding of `BrauerConfiguration.valency` via `Quotient.liftOn`. -/
lemma valency_def (Γ : BrauerConfiguration H) (w : Γ.Vertex) :
    Γ.valency w =
      Quotient.liftOn w Γ.anglePeriod fun _ _ hsc ↦ Γ.anglePeriod_eq_of_sameCycle hsc := rfl

/-- Evaluating `BrauerConfiguration.valency` at $s(h)$ yields
`BrauerConfiguration.anglePeriod` $h$. -/
@[simp, grind =]
theorem valency_s (Γ : BrauerConfiguration H) (h : H) : Γ.valency (Γ.s h) = Γ.anglePeriod h := rfl

/-- Iterating $\sigma$ by the vertex valency $\mathrm{val}(s(h))$ fixes $h$. -/
theorem σ_pow_valency_apply (Γ : BrauerConfiguration H) (h : H) :
    (Γ.σ ^ Γ.valency (Γ.s h)) h = h := by
  rw [valency_s, anglePeriod, Equiv.Perm.coe_pow]
  exact Function.isPeriodicPt_minimalPeriod Γ.σ h

/-- For any angle $h \in H$ and $k \in \mathbb{N}$, $\sigma^k(h) = h$ if and only if
$\mathrm{val}(s(h)) \mid k$. -/
theorem σ_pow_apply_eq_self_iff (Γ : BrauerConfiguration H) (h : H) (k : ℕ) :
    (Γ.σ ^ k) h = h ↔ Γ.valency (Γ.s h) ∣ k := by
  rw [valency_s, anglePeriod, Equiv.Perm.coe_pow, ← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  rfl

/-- For any angle $h \in H$ and $z \in \mathbb{Z}$, $\sigma^z(h) = h$ if and only if
$\mathrm{val}(s(h)) \mid z$ in $\mathbb{Z}$. -/
theorem σ_zpow_apply_eq_self_iff (Γ : BrauerConfiguration H) (h : H) (z : ℤ) :
    (Γ.σ ^ z) h = h ↔ (Γ.valency (Γ.s h) : ℤ) ∣ z := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · rw [zpow_natCast, Γ.σ_pow_apply_eq_self_iff, Int.ofNat_dvd]
  · rw [zpow_neg, Equiv.Perm.inv_eq_iff_eq, eq_comm, zpow_natCast, Γ.σ_pow_apply_eq_self_iff,
      dvd_neg, Int.ofNat_dvd]

/-- Integer powers of $\sigma$ agree at $h \in H$ if and only if their exponents are congruent
modulo $\mathrm{val}(s(h))$. -/
theorem σ_zpow_eq_zpow_iff_modeq_valency (Γ : BrauerConfiguration H) (h : H) (a b : ℤ) :
    (Γ.σ ^ a) h = (Γ.σ ^ b) h ↔ a ≡ b [ZMOD (Γ.valency (Γ.s h) : ℤ)] := by
  rw [Int.modEq_iff_dvd, ← Γ.σ_zpow_apply_eq_self_iff h (b - a)]
  constructor
  · intro heq
    apply (Γ.σ ^ a).injective
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel, heq]
  · intro hfix
    calc (Γ.σ ^ a) h = (Γ.σ ^ a) ((Γ.σ ^ (b - a)) h) := by rw [hfix]
      _ = (Γ.σ ^ b) h := by rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel]

/-- Natural-number powers of $\sigma$ agree at $h \in H$ if and only if their exponents are
congruent modulo $\mathrm{val}(s(h))$. -/
theorem σ_pow_eq_pow_iff_modeq_valency (Γ : BrauerConfiguration H) (h : H) (a b : ℕ) :
    (Γ.σ ^ a) h = (Γ.σ ^ b) h ↔ a ≡ b [MOD Γ.valency (Γ.s h)] := by
  rw [← Int.natCast_modEq_iff, ← Γ.σ_zpow_eq_zpow_iff_modeq_valency, zpow_natCast, zpow_natCast]

/-- On a finite half-edge type $H$, every vertex has positive valency $\mathrm{val}(w) \ge 1$. -/
theorem valency_pos [Finite H] (Γ : BrauerConfiguration H) (w : Γ.Vertex) : 0 < Γ.valency w := by
  obtain ⟨h, rfl⟩ := Γ.s_surjective w
  rw [valency_s, anglePeriod]
  exact Function.minimalPeriod_pos_of_mem_periodicPts (Γ.σ.injective.mem_periodicPts h)

/-- On a finite half-edge type $H$, any two angles $h_1, h_2 \in H$ incident to the same vertex
($s(h_1) = s(h_2)$) are linked by a unique step $0 \le k < \mathrm{val}(s(h_1))$ with
$\sigma^k(h_1) = h_2$. -/
theorem existsUnique_pow_lt_valency_of_s_eq [Finite H] {Γ : BrauerConfiguration H} {h₁ h₂ : H}
    (hs : Γ.s h₁ = Γ.s h₂) :
    ∃! k : ℕ, k < Γ.valency (Γ.s h₁) ∧ (Γ.σ ^ k) h₁ = h₂ := by
  rcases (Γ.s_eq_iff).mp hs with ⟨z, rfl⟩
  let n := Γ.valency (Γ.s h₁)
  have hn : 0 < n := Γ.valency_pos (Γ.s h₁)
  let r : ℤ := z % (n : ℤ)
  have hr₀ : 0 ≤ r := Int.emod_nonneg z (by omega)
  have hr₁ : r < (n : ℤ) := Int.emod_lt_of_pos z (by omega)
  refine ⟨r.toNat, ⟨by omega, ?_⟩, fun k ⟨hk_lt, hk_eq⟩ ↦ ?_⟩
  · rw [← zpow_natCast, Int.toNat_of_nonneg hr₀, Γ.σ_zpow_eq_zpow_iff_modeq_valency]
    exact Int.mod_modEq z (n : ℤ)
  · have hmod : k ≡ r.toNat [MOD n] := by
      rw [← Γ.σ_pow_eq_pow_iff_modeq_valency h₁, hk_eq, ← zpow_natCast, Int.toNat_of_nonneg hr₀,
        Γ.σ_zpow_eq_zpow_iff_modeq_valency]
      exact (Int.mod_modEq z (n : ℤ)).symm
    exact hmod.eq_of_lt_of_lt hk_lt (by omega)

/-- On a finite half-edge type $H$, any two angles $h, f \in H$ incident to the same vertex
($s(h) = s(f)$) satisfy $(\sigma^k)(h) = f$ for some step $0 \le k < \mathrm{val}(s(f))$. -/
lemma exists_pow_lt_valency_of_s_eq [Finite H] {Γ : BrauerConfiguration H} {h f : H}
    (hs : Γ.s h = Γ.s f) : ∃ k < Γ.valency (Γ.s f), (Γ.σ ^ k) h = f := by
  obtain ⟨k, ⟨hk, heq⟩, _⟩ := Γ.existsUnique_pow_lt_valency_of_s_eq hs
  exact ⟨k, hs ▸ hk, heq⟩

/-- On a finite half-edge type $H$, any two angles $h_1, h_2 \in H$ incident to the same vertex
($s(h_1) = s(h_2)$) are linked by a unique positive step $1 \le m \le \mathrm{val}(s(h_1))$ with
$\sigma^m(h_1) = h_2$. -/
theorem existsUnique_pow_Icc_valency_of_s_eq [Finite H] {Γ : BrauerConfiguration H} {h₁ h₂ : H}
    (hs : Γ.s h₁ = Γ.s h₂) :
    ∃! m : ℕ, 1 ≤ m ∧ m ≤ Γ.valency (Γ.s h₁) ∧ (Γ.σ ^ m) h₁ = h₂ := by
  obtain ⟨k, ⟨hk_lt, hk_eq⟩, hk_uniq⟩ := Γ.existsUnique_pow_lt_valency_of_s_eq hs
  let n := Γ.valency (Γ.s h₁)
  by_cases hk0 : k = 0
  · subst hk0
    simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hk_eq
    subst hk_eq
    refine ⟨n, ⟨hk_lt, le_rfl, Γ.σ_pow_valency_apply h₁⟩, fun m ⟨hm1, hmn, hm_eq⟩ ↦ ?_⟩
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · exact absurd (hk_uniq m ⟨hlt, hm_eq⟩) (Nat.ne_of_gt hm1)
  · refine ⟨k, ⟨Nat.pos_of_ne_zero hk0, hk_lt.le, hk_eq⟩, fun m ⟨hm1, hmn, hm_eq⟩ ↦ ?_⟩
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rw [Γ.σ_pow_valency_apply h₁] at hm_eq
      have h0 : 0 = k := hk_uniq 0 ⟨Nat.pos_of_ne_zero (by omega), by simpa using hm_eq⟩
      exact absurd h0.symm hk0
    · exact hk_uniq m ⟨hlt, hm_eq⟩

/-- Multiplicity $\mathfrak{m}(s(h))$ of the vertex incident to an angle $h \in H$. -/
def angleMult (Γ : BrauerConfiguration H) (h : H) : ℕ := Γ.m (Γ.s h)

/-- Definitional unfolding of `BrauerConfiguration.angleMult`. -/
lemma angleMult_def (Γ : BrauerConfiguration H) : Γ.angleMult = fun h ↦ Γ.m (Γ.s h) := rfl

/-- Evaluation of `BrauerConfiguration.angleMult` at an angle $h \in H$. -/
@[simp, grind =]
lemma angleMult_apply (Γ : BrauerConfiguration H) (h : H) : Γ.angleMult h = Γ.m (Γ.s h) := rfl

/-- Every angle $h \in H$ has positive incident vertex multiplicity $\mathfrak{m}(s(h)) \ge 1$. -/
theorem angleMult_pos (Γ : BrauerConfiguration H) (h : H) : 0 < Γ.angleMult h := Γ.m_pos (Γ.s h)

/-- Natural-number powers of $\sigma$ preserve `BrauerConfiguration.angleMult`. -/
lemma angleMult_σ_pow (Γ : BrauerConfiguration H) (k : ℕ) (h : H) :
    Γ.angleMult ((Γ.σ ^ k) h) = Γ.angleMult h := by simp [angleMult_apply]

/-- The *special cycle length* $\ell(h) = \mathfrak{m}(s(h)) \cdot \mathrm{val}(s(h))$ of an angle
$h \in H$. -/
noncomputable def specialCycleLength (Γ : BrauerConfiguration H) (h : H) : ℕ :=
  Γ.m (Γ.s h) * Γ.valency (Γ.s h)

/-- Definitional unfolding of `BrauerConfiguration.specialCycleLength`. -/
lemma specialCycleLength_def (Γ : BrauerConfiguration H) :
    Γ.specialCycleLength = fun h ↦ Γ.m (Γ.s h) * Γ.valency (Γ.s h) := rfl

/-- Evaluation of `BrauerConfiguration.specialCycleLength` at an angle $h \in H$. -/
@[simp, grind =]
lemma specialCycleLength_apply (Γ : BrauerConfiguration H) (h : H) :
    Γ.specialCycleLength h = Γ.m (Γ.s h) * Γ.valency (Γ.s h) := rfl

/-- Applying $\sigma$ preserves `BrauerConfiguration.specialCycleLength`:
$\ell(\sigma(h)) = \ell(h)$. -/
@[grind =]
lemma specialCycleLength_σ (Γ : BrauerConfiguration H) (h : H) :
    Γ.specialCycleLength (Γ.σ h) = Γ.specialCycleLength h := by simp [specialCycleLength_apply]

/-- Natural-number powers of $\sigma$ preserve `BrauerConfiguration.specialCycleLength`:
$\ell(\sigma^k(h)) = \ell(h)$ for all $k \in \mathbb{N}$. -/
@[grind =]
lemma specialCycleLength_σ_pow (Γ : BrauerConfiguration H) (k : ℕ) (h : H) :
    Γ.specialCycleLength ((Γ.σ ^ k) h) = Γ.specialCycleLength h := by
  simp [specialCycleLength_apply]

/-- Integer powers of $\sigma$ preserve `BrauerConfiguration.specialCycleLength`:
$\ell(\sigma^z(h)) = \ell(h)$ for all $z \in \mathbb{Z}$. -/
@[grind =]
theorem specialCycleLength_σ_zpow (Γ : BrauerConfiguration H) (z : ℤ) (h : H) :
    Γ.specialCycleLength ((Γ.σ ^ z) h) = Γ.specialCycleLength h := by
  simp [specialCycleLength_apply]

/-- On a finite half-edge type $H$, every angle has positive special cycle length
$\ell(h) \ge 1$. -/
theorem specialCycleLength_pos [Finite H] (Γ : BrauerConfiguration H) (h : H) :
    0 < Γ.specialCycleLength h :=
  Nat.mul_pos (Γ.m_pos (Γ.s h)) (Γ.valency_pos (Γ.s h))

/-- Iterating $\sigma$ by $\mathfrak{m}(s(h)) \cdot \mathrm{val}(s(h))$ fixes $h$. -/
theorem σ_pow_mult_mul_valency_apply (Γ : BrauerConfiguration H) (h : H) :
    (Γ.σ ^ (Γ.m (Γ.s h) * Γ.valency (Γ.s h))) h = h :=
  (Γ.σ_pow_apply_eq_self_iff h _).mpr (dvd_mul_left _ _)

/-- Iterating $\sigma$ by the special cycle length $\ell(h)$ fixes $h$. -/
theorem σ_pow_specialCycleLength_apply (Γ : BrauerConfiguration H) (h : H) :
    (Γ.σ ^ Γ.specialCycleLength h) h = h :=
  Γ.σ_pow_mult_mul_valency_apply h

/-- A vertex $w \in \Gamma_0$ is *truncated* if $\mathfrak{m}(w) \cdot \mathrm{val}(w) = 1$, and
*non-truncated* otherwise. -/
def IsTruncated (Γ : BrauerConfiguration H) (w : Γ.Vertex) : Prop := Γ.m w * Γ.valency w = 1

/-- Definitional characterization of `BrauerConfiguration.IsTruncated`. -/
@[simp, grind =]
lemma isTruncated_iff (Γ : BrauerConfiguration H) (w : Γ.Vertex) :
    Γ.IsTruncated w ↔ Γ.m w * Γ.valency w = 1 := Iff.rfl

/-- A vertex $w$ is truncated if and only if $\mathfrak{m}(w) = 1$ and $\mathrm{val}(w) = 1$. -/
theorem isTruncated_iff_eq_one_and_eq_one (Γ : BrauerConfiguration H) (w : Γ.Vertex) :
    Γ.IsTruncated w ↔ Γ.m w = 1 ∧ Γ.valency w = 1 := by rw [isTruncated_iff, mul_eq_one]

/-- On a finite half-edge type $H$, a vertex $w \in \Gamma_0$ of a Brauer configuration $\Gamma$ is
non-truncated if and only if $2 \le \mathfrak{m}(w) \cdot \mathrm{val}(w)$. -/
theorem not_isTruncated_iff_two_le [Finite H] (Γ : BrauerConfiguration H) (w : Γ.Vertex) :
    ¬ Γ.IsTruncated w ↔ 2 ≤ Γ.m w * Γ.valency w := by
  have hprod : 0 < Γ.m w * Γ.valency w := Nat.mul_pos (Γ.m_pos w) (Γ.valency_pos w)
  rw [isTruncated_iff]; omega

/-- On a finite half-edge type $H$, $2 \le \ell(h)$ holds if and only if the incident vertex $s(h)$
is non-truncated. -/
theorem two_le_specialCycleLength_iff_not_isTruncated [Finite H] (Γ : BrauerConfiguration H)
    (h : H) : 2 ≤ Γ.specialCycleLength h ↔ ¬ Γ.IsTruncated (Γ.s h) :=
  (Γ.not_isTruncated_iff_two_le (Γ.s h)).symm

/-- If $s(h)$ is truncated, then $\sigma(h) = h$. -/
theorem σ_apply_eq_self_of_isTruncated (Γ : BrauerConfiguration H) {h : H}
    (ht : Γ.IsTruncated (Γ.s h)) : Γ.σ h = h := by
  have hv : Γ.valency (Γ.s h) = 1 := (Γ.isTruncated_iff_eq_one_and_eq_one (Γ.s h)).mp ht |>.2
  simpa [hv] using Γ.σ_pow_valency_apply h

/-- If $\sigma(h) \neq h$, then the incident vertex $s(h)$ is non-truncated. -/
theorem not_isTruncated_of_apply_ne {Γ : BrauerConfiguration H} {h : H} (hne : Γ.σ h ≠ h) :
    ¬ Γ.IsTruncated (Γ.s h) :=
  fun ht ↦ hne (Γ.σ_apply_eq_self_of_isTruncated ht)

/-- If $s(h_1)$ is truncated, then $s(h_1) = s(h_2)$ holds if and only if $h_1 = h_2$. -/
theorem s_eq_iff_eq_of_isTruncated {Γ : BrauerConfiguration H} {h₁ h₂ : H}
    (ht : Γ.IsTruncated (Γ.s h₁)) : Γ.s h₁ = Γ.s h₂ ↔ h₁ = h₂ := by
  rw [s_eq_iff]
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ h ▸ Equiv.Perm.SameCycle.rfl⟩
  rw [← hz]
  exact
    (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (Γ.σ_apply_eq_self_of_isTruncated ht) z).symm

/-- A vertex $w \in \Gamma_0$ of a Brauer configuration $\Gamma$ is *external* if its valency
equals $1$ ($\mathrm{val}(w) = 1$). -/
def IsExternal (Γ : BrauerConfiguration H) (w : Γ.Vertex) : Prop := Γ.valency w = 1

/-- Definitional characterization of `BrauerConfiguration.IsExternal`. -/
@[simp, grind =]
lemma isExternal_iff (Γ : BrauerConfiguration H) (w : Γ.Vertex) :
    Γ.IsExternal w ↔ Γ.valency w = 1 := Iff.rfl

/-- Every truncated vertex is external ($\mathrm{val}(w) = 1$). -/
theorem IsTruncated.isExternal {Γ : BrauerConfiguration H} {w : Γ.Vertex}
    (ht : Γ.IsTruncated w) : Γ.IsExternal w :=
  ((Γ.isTruncated_iff_eq_one_and_eq_one w).mp ht).2

/-- A vertex $w$ is truncated if and only if $w$ is external and $\mathfrak{m}(w) = 1$. -/
theorem isTruncated_iff_isExternal_and_m_eq_one (Γ : BrauerConfiguration H) (w : Γ.Vertex) :
    Γ.IsTruncated w ↔ Γ.IsExternal w ∧ Γ.m w = 1 := by
  rw [Γ.isTruncated_iff_eq_one_and_eq_one, isExternal_iff, and_comm]

/-- A Brauer configuration $\Gamma$ is *multiplicity-free* if $\mathfrak{m}(w) = 1$ for every
vertex $w \in \Gamma_0$. -/
class IsMultiplicityFree (Γ : BrauerConfiguration H) : Prop where
  /-- Every vertex orbit has multiplicity $1$. -/
  m_eq_one : ∀ w : Γ.Vertex, Γ.m w = 1

/-- Unpacking characterization of `BrauerConfiguration.IsMultiplicityFree`. -/
theorem isMultiplicityFree_iff (Γ : BrauerConfiguration H) :
    Γ.IsMultiplicityFree ↔ ∀ w : Γ.Vertex, Γ.m w = 1 :=
  ⟨fun h ↦ h.m_eq_one, fun h ↦ ⟨h⟩⟩

/-- Explicit-parameter projection extracting $\mathfrak{m}(w) = 1$ from
`[Γ.IsMultiplicityFree]`. -/
theorem m_eq_one_of_isMultiplicityFree (Γ : BrauerConfiguration H) [h : Γ.IsMultiplicityFree]
    (w : Γ.Vertex) : Γ.m w = 1 := h.m_eq_one w

/-- In a multiplicity-free Brauer configuration, a vertex is truncated if and only if it is
external. -/
theorem IsMultiplicityFree.isTruncated_iff_isExternal {Γ : BrauerConfiguration H}
    (hmf : Γ.IsMultiplicityFree) (w : Γ.Vertex) : Γ.IsTruncated w ↔ Γ.IsExternal w := by
  simp [hmf.m_eq_one w]

/-- Typeclass-dispatched equivalence between `BrauerConfiguration.IsTruncated` and
`BrauerConfiguration.IsExternal` when `[Γ.IsMultiplicityFree]`. -/
theorem isTruncated_iff_isExternal_of_isMultiplicityFree (Γ : BrauerConfiguration H)
    [hmf : Γ.IsMultiplicityFree] (w : Γ.Vertex) : Γ.IsTruncated w ↔ Γ.IsExternal w :=
  hmf.isTruncated_iff_isExternal w

end BrauerConfiguration

end ValencyTruncationAndMultiplicity

section ConnectednessAndNondegeneracy

namespace BrauerConfiguration

variable {H : Type*}

/-- One-step incidence relation on angles $h_1, h_2 \in H$: either $h_1$ and $h_2$ belong to the
same vertex orbit ($s(h_1) = s(h_2)$) or to the same polygon ($[h_1] = [h_2]$). -/
def AngleStep (Γ : BrauerConfiguration H) (h₁ h₂ : H) : Prop :=
  Γ.s h₁ = Γ.s h₂ ∨ Γ.polygonOf h₁ = Γ.polygonOf h₂

/-- Definitional characterization of `BrauerConfiguration.AngleStep`. -/
@[simp, grind =]
lemma angleStep_iff (Γ : BrauerConfiguration H) {h₁ h₂ : H} :
    Γ.AngleStep h₁ h₂ ↔ Γ.s h₁ = Γ.s h₂ ∨ Γ.polygonOf h₁ = Γ.polygonOf h₂ := Iff.rfl

/-- `BrauerConfiguration.AngleStep` is reflexive. -/
theorem angleStep_refl (Γ : BrauerConfiguration H) (h : H) : Γ.AngleStep h h := Or.inl rfl

/-- `BrauerConfiguration.AngleStep` is symmetric. -/
theorem AngleStep.symm {Γ : BrauerConfiguration H} {h₁ h₂ : H} (hst : Γ.AngleStep h₁ h₂) :
    Γ.AngleStep h₂ h₁ := hst.imp Eq.symm Eq.symm

/-- Angle-step reachability (`Relation.ReflTransGen Γ.AngleStep`) is an equivalence relation on
$H$. -/
theorem angleStep_reflTransGen_equivalence (Γ : BrauerConfiguration H) :
    Equivalence (Relation.ReflTransGen Γ.AngleStep) where
  refl _ := Relation.ReflTransGen.refl
  symm h :=
    have : Std.Symm Γ.AngleStep := ⟨fun _ _ hst ↦ hst.symm⟩
    Relation.ReflTransGen.stdSymm.symm _ _ h
  trans h₁ h₂ := Relation.ReflTransGen.trans h₁ h₂

/-- The `Setoid` of connected components on the angle set $H$, generated by one-step angle
incidences `BrauerConfiguration.AngleStep`. -/
def componentSetoid (Γ : BrauerConfiguration H) : Setoid H where
  r := Relation.ReflTransGen Γ.AngleStep
  iseqv := Γ.angleStep_reflTransGen_equivalence

/-- Unpacking characterization of the relation underlying `BrauerConfiguration.componentSetoid`.
Not tagged `@[grind =]` because `Setoid.r Γ.componentSetoid h₁ h₂` leaves `Γ` uninstantiable in
`grind` E-matching. -/
@[simp]
theorem componentSetoid_rel (Γ : BrauerConfiguration H) (h₁ h₂ : H) :
    Γ.componentSetoid.r h₁ h₂ ↔ Relation.ReflTransGen Γ.AngleStep h₁ h₂ := Iff.rfl

/-- A Brauer configuration $\Gamma$ is *connected* if any two angles in $H$ are joined by a finite
sequence of `BrauerConfiguration.AngleStep` steps (`Relation.ReflTransGen`). -/
class IsConnected (Γ : BrauerConfiguration H) : Prop where
  /-- Any two angles of $\Gamma$ are connected by a chain of one-step incidences. -/
  angleStep_reflTransGen : ∀ h₁ h₂ : H, Relation.ReflTransGen Γ.AngleStep h₁ h₂

/-- Unpacking characterization of `BrauerConfiguration.IsConnected`. -/
theorem isConnected_iff (Γ : BrauerConfiguration H) :
    Γ.IsConnected ↔ ∀ h₁ h₂ : H, Relation.ReflTransGen Γ.AngleStep h₁ h₂ :=
  ⟨fun h ↦ h.angleStep_reflTransGen, fun h ↦ ⟨h⟩⟩

/-- Explicit-parameter projection extracting angle reachability from `[Γ.IsConnected]`. -/
theorem angleStep_reflTransGen_of_isConnected (Γ : BrauerConfiguration H) [h : Γ.IsConnected]
    (h₁ h₂ : H) : Relation.ReflTransGen Γ.AngleStep h₁ h₂ := h.angleStep_reflTransGen h₁ h₂

/-- A Brauer configuration $\Gamma$ is connected if and only if its quotient by angle-step
reachability (`Quotient Γ.componentSetoid`) is a subsingleton. -/
theorem isConnected_iff_subsingleton_quotient (Γ : BrauerConfiguration H) :
    Γ.IsConnected ↔ Subsingleton (Quotient Γ.componentSetoid) := by
  rw [Γ.isConnected_iff]
  refine ⟨fun h ↦ ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun h₁ h₂ ↦ Quotient.sound (h h₁ h₂)⟩,
    fun h h₁ h₂ ↦ Quotient.exact (Subsingleton.elim (Quotient.mk Γ.componentSetoid h₁)
      (Quotient.mk Γ.componentSetoid h₂))⟩

/-- Color-separation criterion for disconnectedness: if a map $c : H \to \mathrm{Bool}$ is constant
on both $\sigma$-orbits and $\psi$-polygons and attains two distinct values on $H$, then $\Gamma$
is not connected. -/
theorem not_isConnected_of_color (Γ : BrauerConfiguration H) (c : H → Bool)
    (hσ : ∀ h₁ h₂ : H, Γ.s h₁ = Γ.s h₂ → c h₁ = c h₂)
    (hψ : ∀ h₁ h₂ : H, Γ.polygonOf h₁ = Γ.polygonOf h₂ → c h₁ = c h₂)
    {a b : H} (hab : c a ≠ c b) : ¬ Γ.IsConnected := by
  rintro ⟨hconn⟩
  have hchain : ∀ {x y : H}, Relation.ReflTransGen Γ.AngleStep x y → c x = c y := by
    intro x y hxy
    induction hxy with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (hstep.elim (hσ _ _) (hψ _ _))
  exact hab (hchain (hconn a b))

/-- A Brauer configuration $\Gamma$ is *nondegenerate* if every polygon $U \in \Gamma_1$ contains
at least one angle whose incident vertex is non-truncated ($\mathfrak{m}(s(h)) \cdot
\mathrm{val}(s(h)) \neq 1$). This excludes isolated polygons all of whose vertices are truncated
and ensures that the pruned Brauer quiver presentation $\Lambda_\Gamma = k Q_\Gamma / I_\Gamma$
has an admissible relation ideal isomorphic to the unpruned presentation. -/
class IsNondegenerate (Γ : BrauerConfiguration H) : Prop where
  /-- Every polygon contains at least one angle at a non-truncated vertex. -/
  exists_not_isTruncated : ∀ U : Γ.Polygon, ∃ h : H, Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h)

/-- Unpacking characterization of `BrauerConfiguration.IsNondegenerate`. -/
theorem isNondegenerate_iff (Γ : BrauerConfiguration H) :
    Γ.IsNondegenerate ↔
      ∀ U : Γ.Polygon, ∃ h : H, Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h) :=
  ⟨fun h ↦ h.exists_not_isTruncated, fun h ↦ ⟨h⟩⟩

/-- Explicit-parameter projection extracting a non-truncated member angle of $U$ from
`[Γ.IsNondegenerate]`. -/
theorem exists_not_isTruncated_of_isNondegenerate (Γ : BrauerConfiguration H)
    [hΓ : Γ.IsNondegenerate] (U : Γ.Polygon) :
    ∃ h : H, Γ.polygonOf h = U ∧ ¬ Γ.IsTruncated (Γ.s h) := hΓ.exists_not_isTruncated U

/-- Any Brauer configuration with no truncated vertices is nondegenerate. -/
theorem isNondegenerate_of_forall_not_isTruncated (Γ : BrauerConfiguration H)
    (hnt : ∀ w : Γ.Vertex, ¬ Γ.IsTruncated w) : Γ.IsNondegenerate :=
  ⟨fun U ↦ let ⟨h, hh⟩ := Γ.exists_polygonOf_eq U; ⟨h, hh, hnt (Γ.s h)⟩⟩

/- Safe instance: H and Γ are determined by the target `Γ.IsNondegenerate`, and synthesis queries
only `Γ.IsConnected` and `Nontrivial Γ.Polygon` with no reverse instance path. -/
/-- Every connected Brauer configuration with at least two distinct polygons (`Nontrivial
Γ.Polygon`) is automatically nondegenerate: an all-truncated polygon would form an isolated
connected component of $\Gamma$. -/
instance instIsNondegenerateOfIsConnected (Γ : BrauerConfiguration H) [hconn : Γ.IsConnected]
    [Nontrivial Γ.Polygon] : Γ.IsNondegenerate := by
  classical
  refine ⟨fun U ↦ ?_⟩
  by_contra h_none; push Not at h_none
  obtain ⟨h₀, hh₀⟩ := Γ.exists_polygonOf_eq U
  obtain ⟨U', hU'⟩ := exists_ne U
  obtain ⟨h₁, hh₁⟩ := Γ.exists_polygonOf_eq U'
  refine Γ.not_isConnected_of_color (fun h ↦ decide (Γ.polygonOf h = U))
    (fun x y hs ↦ ?_) (fun x y hp ↦ by simp only [hp]) (a := h₀) (b := h₁) ?_ hconn
  · by_cases hx : Γ.polygonOf x = U
    · obtain rfl : x = y := (Γ.s_eq_iff_eq_of_isTruncated (h_none x hx)).mp hs; rfl
    · by_cases hy : Γ.polygonOf y = U
      · obtain rfl : y = x := (Γ.s_eq_iff_eq_of_isTruncated (h_none y hy)).mp hs.symm
        exact absurd hy hx
      · simp [hx, hy]
  · simp [hh₀, hh₁, hU']

end BrauerConfiguration

end ConnectednessAndNondegeneracy

section FinitePolygonsPartnerAndOccurrence

namespace BrauerConfiguration

variable {H : Type*} [Fintype H]

/-- Finset of angles incident to a vertex $w \in \Gamma_0$. -/
noncomputable def vertexFinset (Γ : BrauerConfiguration H) (w : Γ.Vertex) : Finset H := by
  classical exact Finset.univ.filter fun h ↦ Γ.s h = w

/-- Definitional unfolding of `BrauerConfiguration.vertexFinset` using a decidable equality
instance on $H$. -/
lemma vertexFinset_def [DecidableEq H] (Γ : BrauerConfiguration H) (w : Γ.Vertex) :
    Γ.vertexFinset w = Finset.univ.filter fun h ↦ Γ.s h = w := by
  dsimp only [vertexFinset]; congr 1

/-- Membership characterization for `BrauerConfiguration.vertexFinset`. -/
@[simp, grind =]
lemma mem_vertexFinset_iff (Γ : BrauerConfiguration H) {w : Γ.Vertex} {h : H} :
    h ∈ Γ.vertexFinset w ↔ Γ.s h = w := by classical simp [vertexFinset]

/-- Coercion of `BrauerConfiguration.vertexFinset` to `Set H` equals
`BrauerConfiguration.vertexAngles`. -/
@[simp]
lemma coe_vertexFinset (Γ : BrauerConfiguration H) (w : Γ.Vertex) :
    (Γ.vertexFinset w : Set H) = Γ.vertexAngles w := by ext h; simp

/-- Every vertex $w \in \Gamma_0$ has a non-empty `BrauerConfiguration.vertexFinset`. -/
theorem vertexFinset_nonempty (Γ : BrauerConfiguration H) (w : Γ.Vertex) :
    (Γ.vertexFinset w).Nonempty :=
  let ⟨h, hh⟩ := Γ.s_surjective w; ⟨h, (Γ.mem_vertexFinset_iff).mpr hh⟩

/-- Finset of angles belonging to a polygon $U \in \Gamma_1$. -/
noncomputable def polygonFinset (Γ : BrauerConfiguration H) (U : Γ.Polygon) : Finset H := by
  classical exact Finset.univ.filter fun h ↦ Γ.polygonOf h = U

/-- Definitional unfolding of `BrauerConfiguration.polygonFinset` using a decidable relation
instance for $\Gamma.\psi$. -/
lemma polygonFinset_def (Γ : BrauerConfiguration H) [DecidableRel Γ.ψ.r] (U : Γ.Polygon) :
    Γ.polygonFinset U = Finset.univ.filter fun h ↦ Γ.polygonOf h = U := by
  dsimp only [polygonFinset]; congr 1

/-- Membership characterization for `BrauerConfiguration.polygonFinset`. -/
@[simp, grind =]
lemma mem_polygonFinset_iff (Γ : BrauerConfiguration H) {U : Γ.Polygon} {h : H} :
    h ∈ Γ.polygonFinset U ↔ Γ.polygonOf h = U := by classical simp [polygonFinset]

/-- Coercion of `BrauerConfiguration.polygonFinset` to `Set H` equals
`BrauerConfiguration.polygonAngles`. -/
@[simp]
lemma coe_polygonFinset (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    (Γ.polygonFinset U : Set H) = Γ.polygonAngles U := by ext h; simp

/-- Every polygon $U \in \Gamma_1$ has a non-empty `BrauerConfiguration.polygonFinset`. -/
theorem polygonFinset_nonempty (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    (Γ.polygonFinset U).Nonempty :=
  let ⟨h, hh⟩ := Γ.exists_polygonOf_eq U; ⟨h, (Γ.mem_polygonFinset_iff).mpr hh⟩

/-- The *size* (number of angles) $\# U$ of a polygon $U \in \Gamma_1$. -/
noncomputable def polygonSize (Γ : BrauerConfiguration H) (U : Γ.Polygon) : ℕ :=
  (Γ.polygonFinset U).card

/-- Definitional unfolding of `BrauerConfiguration.polygonSize`. -/
lemma polygonSize_def (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    Γ.polygonSize U = (Γ.polygonFinset U).card := rfl

/-- Every polygon in $\Gamma_1$ has size at least $2$ ($\# U \ge 2$). -/
theorem two_le_polygonSize (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    2 ≤ Γ.polygonSize U := by
  obtain ⟨h, rfl⟩ := Γ.exists_polygonOf_eq U
  obtain ⟨h', hne, hp⟩ := Γ.exists_ne_polygonOf_eq h
  exact Finset.one_lt_card.mpr
    ⟨h', (Γ.mem_polygonFinset_iff).mpr hp, h, (Γ.mem_polygonFinset_iff).mpr rfl, hne⟩

/-- Every polygon in $\Gamma_1$ has positive size $\# U \ge 1$. -/
theorem polygonSize_pos (Γ : BrauerConfiguration H) (U : Γ.Polygon) : 0 < Γ.polygonSize U :=
  Nat.lt_of_lt_of_le (by decide) (Γ.two_le_polygonSize U)

/-- A polygon $U \in \Gamma_1$ is an *$n$-gon* if $\# U = n$. -/
def IsNGon (Γ : BrauerConfiguration H) (n : ℕ) (U : Γ.Polygon) : Prop := Γ.polygonSize U = n

/-- Definitional characterization of `BrauerConfiguration.IsNGon`. -/
@[simp, grind =]
lemma isNGon_iff (Γ : BrauerConfiguration H) (n : ℕ) (U : Γ.Polygon) :
    Γ.IsNGon n U ↔ Γ.polygonSize U = n := Iff.rfl

/-- A polygon $U \in \Gamma_1$ is an *edge* if it is a $2$-gon ($\# U = 2$). -/
def IsEdge (Γ : BrauerConfiguration H) (U : Γ.Polygon) : Prop := Γ.polygonSize U = 2

/-- Definitional characterization of `BrauerConfiguration.IsEdge`. -/
@[simp, grind =]
lemma isEdge_iff (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    Γ.IsEdge U ↔ Γ.polygonSize U = 2 := Iff.rfl

/-- A polygon is an edge if and only if it is a $2$-gon. -/
lemma isEdge_iff_isNGon_two (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    Γ.IsEdge U ↔ Γ.IsNGon 2 U := Iff.rfl

/-- If the polygon $[h]$ of an angle $h \in H$ is an edge ($\# [h] = 2$), there exists a unique
partner angle $h' \in [h]$ with $h' \neq h$. -/
theorem IsEdge.existsUnique_partner {Γ : BrauerConfiguration H} {h : H}
    (hedge : Γ.IsEdge (Γ.polygonOf h)) :
    ∃! h' : H, Γ.polygonOf h' = Γ.polygonOf h ∧ h' ≠ h := by
  classical
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp (show (Γ.polygonFinset _).card = 2 from hedge)
  rcases Finset.mem_insert.mp (hset ▸ (Γ.mem_polygonFinset_iff).mpr rfl : h ∈ {a, b}) with rfl | hb
  · refine ⟨b, ⟨(Γ.mem_polygonFinset_iff).mp
      (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)), hab.symm⟩,
      fun y ⟨hy1, hy2⟩ ↦ ?_⟩
    rcases Finset.mem_insert.mp (hset ▸ (Γ.mem_polygonFinset_iff).mpr hy1) with rfl | hyb
    · exact absurd rfl hy2
    · exact Finset.mem_singleton.mp hyb
  · obtain rfl := Finset.mem_singleton.mp hb
    refine ⟨a, ⟨(Γ.mem_polygonFinset_iff).mp (hset ▸ Finset.mem_insert_self a {h}), hab⟩,
      fun y ⟨hy1, hy2⟩ ↦ ?_⟩
    rcases Finset.mem_insert.mp (hset ▸ (Γ.mem_polygonFinset_iff).mpr hy1) with rfl | hyh
    · rfl
    · exact absurd (Finset.mem_singleton.mp hyh) hy2

/-- The partner angle $\overline{h}$ of $h \in H$ when $[h]$ is an edge ($\# [h] = 2$), and $h$ as
fallback when $[h]$ is not an edge. -/
noncomputable def partner (Γ : BrauerConfiguration H) (h : H) : H := by
  classical exact if hedge : Γ.IsEdge (Γ.polygonOf h) then hedge.existsUnique_partner.choose else h

/-- Definitional unfolding of `BrauerConfiguration.partner`. -/
lemma partner_def (Γ : BrauerConfiguration H) (h : H) :
    Γ.partner h =
      have : Decidable (Γ.IsEdge (Γ.polygonOf h)) := Classical.propDecidable _
      if hedge : Γ.IsEdge (Γ.polygonOf h) then hedge.existsUnique_partner.choose else h := rfl

/-- When the polygon $[h]$ is not an edge, the fallback value of `BrauerConfiguration.partner h`
equals $h$. -/
lemma partner_of_not_isEdge (Γ : BrauerConfiguration H) {h : H}
    (hnot : ¬ Γ.IsEdge (Γ.polygonOf h)) : Γ.partner h = h := by
  classical exact dite_eq_right hnot

/-- `BrauerConfiguration.partner` always preserves the polygon: $[\overline{h}] = [h]$. -/
@[simp, grind =]
theorem polygonOf_partner (Γ : BrauerConfiguration H) (h : H) :
    Γ.polygonOf (Γ.partner h) = Γ.polygonOf h := by
  classical
  by_cases hedge : Γ.IsEdge (Γ.polygonOf h)
  · rw [partner, dite_eq_left hedge]; exact hedge.existsUnique_partner.choose_spec.1.1
  · rw [Γ.partner_of_not_isEdge hedge]

/-- When $[h]$ is an edge, $\overline{h} \neq h$. -/
theorem IsEdge.partner_ne {Γ : BrauerConfiguration H} {h : H}
    (hedge : Γ.IsEdge (Γ.polygonOf h)) : Γ.partner h ≠ h := by
  classical rw [partner, dite_eq_left hedge]; exact hedge.existsUnique_partner.choose_spec.1.2

/-- When $[h]$ is an edge, any angle $h' \in [h]$ with $h' \neq h$ equals $\overline{h}$. -/
theorem IsEdge.eq_partner_of_ne {Γ : BrauerConfiguration H} {h h' : H}
    (hedge : Γ.IsEdge (Γ.polygonOf h)) (hpol : Γ.polygonOf h' = Γ.polygonOf h) (hne : h' ≠ h) :
    h' = Γ.partner h := by
  classical
  rw [partner, dite_eq_left hedge]
  exact hedge.existsUnique_partner.choose_spec.2 h' ⟨hpol, hne⟩

/-- When $[h]$ is an edge, $[h] = \{h, \overline{h}\}$ as a `Finset`. -/
theorem IsEdge.polygonFinset_eq_pair {Γ : BrauerConfiguration H} {h : H} [DecidableEq H]
    (hedge : Γ.IsEdge (Γ.polygonOf h)) :
    Γ.polygonFinset (Γ.polygonOf h) = {h, Γ.partner h} := by
  ext y
  simp only [mem_polygonFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · by_cases hyh : y = h
    · exact Or.inl hyh
    · exact Or.inr (hedge.eq_partner_of_ne hy hyh)
  · rintro (rfl | rfl)
    · rfl
    · exact Γ.polygonOf_partner h

/-- `BrauerConfiguration.partner` is an involution on $H$: $\overline{\overline{h}} = h$. -/
@[simp, grind =]
theorem partner_partner (Γ : BrauerConfiguration H) (h : H) : Γ.partner (Γ.partner h) = h := by
  classical
  by_cases hedge : Γ.IsEdge (Γ.polygonOf h)
  · have hedge' : Γ.IsEdge (Γ.polygonOf (Γ.partner h)) := by rwa [Γ.polygonOf_partner]
    exact (hedge'.eq_partner_of_ne (Γ.polygonOf_partner h).symm hedge.partner_ne.symm).symm
  · rw [Γ.partner_of_not_isEdge hedge, Γ.partner_of_not_isEdge hedge]

/-- `BrauerConfiguration.partner` is injective on $H$. -/
theorem partner_injective (Γ : BrauerConfiguration H) : Function.Injective Γ.partner :=
  Function.LeftInverse.injective Γ.partner_partner

/-- A Brauer configuration $\Gamma$ on a finite angle type $H$ is a *Brauer graph* if it is
nondegenerate (`BrauerConfiguration.IsNondegenerate`) and every polygon $U \in \Gamma_1$ is an edge
($2$-gon, $\# U = 2$). -/
class IsBrauerGraph (Γ : BrauerConfiguration H) : Prop extends Γ.IsNondegenerate where
  /-- Every polygon of $\Gamma$ is an edge ($\# U = 2$). -/
  isEdge : ∀ U : Γ.Polygon, Γ.IsEdge U

/-- Unpacking characterization of `BrauerConfiguration.IsBrauerGraph`. -/
theorem isBrauerGraph_iff (Γ : BrauerConfiguration H) :
    Γ.IsBrauerGraph ↔ Γ.IsNondegenerate ∧ ∀ U : Γ.Polygon, Γ.IsEdge U :=
  ⟨fun h ↦ ⟨h.toIsNondegenerate, h.isEdge⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsNondegenerate := h₁, isEdge := h₂ }⟩

/-- Explicit-parameter projection extracting `Γ.IsEdge U` from `[Γ.IsBrauerGraph]`. -/
theorem isEdge_of_isBrauerGraph (Γ : BrauerConfiguration H) [hG : Γ.IsBrauerGraph]
    (U : Γ.Polygon) : Γ.IsEdge U := hG.isEdge U

/-- In a Brauer graph, `BrauerConfiguration.partner` is fixed-point-free on $H$. -/
theorem partner_ne_of_isBrauerGraph (Γ : BrauerConfiguration H) [hG : Γ.IsBrauerGraph] (h : H) :
    Γ.partner h ≠ h := (hG.isEdge (Γ.polygonOf h)).partner_ne

/-- The *occurrence number* $\mathrm{occ}(w, U) = \#(s^{-1}(w) \cap U)$ of a polygon $U$ at a
vertex $w$. -/
noncomputable def occ (Γ : BrauerConfiguration H) (w : Γ.Vertex) (U : Γ.Polygon) : ℕ := by
  classical exact (Finset.univ.filter fun h ↦ Γ.s h = w ∧ Γ.polygonOf h = U).card

/-- Definitional unfolding of `BrauerConfiguration.occ`. -/
lemma occ_def (Γ : BrauerConfiguration H) :
    Γ.occ = fun w U ↦ by
      classical exact (Finset.univ.filter fun h ↦ Γ.s h = w ∧ Γ.polygonOf h = U).card := rfl

/-- Expression for `BrauerConfiguration.occ w U` as the cardinality of a filtered `Finset` using
decidable equality on $H$ and decidability of $\Gamma.\psi$. -/
lemma occ_eq_card_filter [DecidableEq H] (Γ : BrauerConfiguration H) [DecidableRel Γ.ψ.r]
    (w : Γ.Vertex) (U : Γ.Polygon) :
    Γ.occ w U = (Finset.univ.filter fun h ↦ Γ.s h = w ∧ Γ.polygonOf h = U).card := by
  dsimp only [occ]; congr 1; ext h; simp

/-- A polygon $U \in \Gamma_1$ is *self-folded* if $\mathrm{occ}(w, U) \ge 2$ for some vertex
$w \in \Gamma_0$ (equivalently, two distinct angles of $U$ share the same incident vertex). -/
def IsSelfFolded (Γ : BrauerConfiguration H) (U : Γ.Polygon) : Prop :=
  ∃ w : Γ.Vertex, 2 ≤ Γ.occ w U

/-- Definitional characterization of `BrauerConfiguration.IsSelfFolded`. -/
@[simp, grind =]
lemma isSelfFolded_iff (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    Γ.IsSelfFolded U ↔ ∃ w : Γ.Vertex, 2 ≤ Γ.occ w U := Iff.rfl

/-- Characterization of `BrauerConfiguration.IsSelfFolded` via distinct angles in $U$ at the same
vertex. -/
theorem isSelfFolded_iff_exists_ne (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    Γ.IsSelfFolded U ↔
      ∃ h₁ h₂ : H, h₁ ≠ h₂ ∧ Γ.polygonOf h₁ = U ∧ Γ.polygonOf h₂ = U ∧ Γ.s h₁ = Γ.s h₂ := by
  classical
  rw [isSelfFolded_iff]
  constructor
  · rintro ⟨w, hw⟩
    rw [occ_eq_card_filter] at hw
    have hlt : 1 < (Finset.univ.filter fun h ↦ Γ.s h = w ∧ Γ.polygonOf h = U).card := by omega
    obtain ⟨h₁, hh₁, h₂, hh₂, hne⟩ := Finset.one_lt_card.mp hlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh₁ hh₂
    exact ⟨h₁, h₂, hne, hh₁.2, hh₂.2, hh₁.1.trans hh₂.1.symm⟩
  · rintro ⟨h₁, h₂, hne, hp₁, hp₂, hs⟩
    refine ⟨Γ.s h₁, ?_⟩
    rw [occ_eq_card_filter]
    exact Finset.one_lt_card.mpr ⟨h₁, Finset.mem_filter.mpr ⟨Finset.mem_univ h₁, rfl, hp₁⟩,
      h₂, Finset.mem_filter.mpr ⟨Finset.mem_univ h₂, hs.symm, hp₂⟩, hne⟩

end BrauerConfiguration

end FinitePolygonsPartnerAndOccurrence
