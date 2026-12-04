module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ParabolicDemazure

/-!
# Opposite Bruhat Cells, Parabolic Richardson Strata, and Longest-Element Duality

This module develops opposite Borel subgroups, opposite Bruhat and parabolic Schubert cells,
parabolic Richardson strata, and longest-element Bruhat order-reversal duality for arbitrary Tits
systems $(G, B, N, S)$ whose Weyl Coxeter system admits a longest element $w_0 \in W$:

- **Opposite Borel subgroups and Schubert cells**: the conjugate Borel subgroup
  $B^-(n_0) \coloneqq n_0 B n_0^{-1}$ attached to a normalizer lift $n_0 \in N$ of $w_0$, lift
  independence across coset representatives of $w_0$, opposite Bruhat cells
  $C_w^-(n_0) \coloneqq n_0 \cdot B(w_0 w)B = B^-(n_0) n B$ in $G$, opposite parabolic Schubert
  cells $C_w^{P_J, -}(n_0) \subseteq G / P_J$, opposite parabolic Schubert varieties
  $X_u^{P_J, -}(n_0) \subseteq G / P_J$, and open and closed parabolic Richardson strata
  $\mathring{R}_{u, v}^{P_J}(n_0)$ and $R_{u, v}^{P_J}(n_0)$.
- **Order-reversing duality and opposite cellular paving**: the involution
  $\tau_J(u) \coloneqq \mathrm{proj}_J(w_0 u)$ on minimal coset representatives $W^J$ reversing
  Bruhat order, the disjoint cellular paving $G / P_J = \bigsqcup_{u \in W^J} C_u^{P_J, -}(n_0)$,
  and the Deodhar--Richardson non-emptiness criterion
  $\mathring{R}_{u, v}^{P_J}(n_0) \ne \emptyset \iff u \le v$ for $u, v \in W^J$.
- **Closed Richardson interval decomposition**: disjoint decomposition of $R_{u, v}^{P_J}(n_0)$
  into open Richardson strata over $u \le x \le y \le v$ in $W^J$, diagonal cell collapse
  $R_{u, u}^{P_J}(n_0) = \mathring{R}_{u, u}^{P_J}(n_0)$, interval containment characterization,
  and concrete nontrivial witnesses on $\mathrm{GL}_2(\mathbb{Q})$.

## Main declarations

- `TauCeti.TitsSystem.oppositeBorel`, `TauCeti.TitsSystem.oppositeBorel_eq_of_mk_eq`
- `TauCeti.TitsSystem.oppositeBruhatCell`, `TauCeti.TitsSystem.oppositeBruhatCell_mk`
- `TauCeti.TitsSystem.oppositeParabolicCell`, `TauCeti.TitsSystem.oppositeParabolicVariety`
- `TauCeti.TitsSystem.openRichardsonCell`, `TauCeti.TitsSystem.closedRichardsonVariety`
- `TauCeti.TitsSystem.oppositeMinimalCosetRep`,
  `TauCeti.TitsSystem.oppositeMinimalCosetRepEquiv`,
  `TauCeti.TitsSystem.coe_oppositeMinimalCosetRepEquiv_apply`,
  `TauCeti.TitsSystem.oppositeMinimalCosetRepEquiv_symm`,
  `TauCeti.TitsSystem.bruhatLE_oppositeMinimalCosetRep_iff`
- `TauCeti.TitsSystem.oppositeParabolicCell_tfae`,
  `TauCeti.TitsSystem.pairwise_disjoint_oppositeParabolicCell`,
  `TauCeti.TitsSystem.iUnion_oppositeParabolicCell_eq_univ`,
  `TauCeti.TitsSystem.oppositeParabolicVariety_eq_biUnion`
- `TauCeti.TitsSystem.bruhatCell_mul_of_length_eq`,
  `TauCeti.TitsSystem.bruhatCell_longest_mul_subset_mul`,
  `TauCeti.TitsSystem.bruhatCell_inter_oppositeBruhatCell_nonempty_iff`,
  `TauCeti.TitsSystem.openRichardsonCell_nonempty_iff_bruhatLE`
- `TauCeti.TitsSystem.closedRichardsonVariety_eq_biUnion_openRichardsonCell`,
  `TauCeti.TitsSystem.closedRichardsonVariety_nonempty_iff_bruhatLE`,
  `TauCeti.TitsSystem.closedRichardsonVariety_self`,
  `TauCeti.TitsSystem.closedRichardsonVariety_subset_iff`
-/

@[expose] public section

open scoped Pointwise

namespace TauCeti.TitsSystem

universe u

section GeneralTitsSystem

variable {G : Type u} [Group G] (T : TitsSystem G)

/-! ### Opposite Borel subgroups, opposite Schubert cells, and parabolic Richardson strata -/

/-- The **opposite Borel subgroup** $B^-(n_0) \coloneqq n_0 B n_0^{-1} \le G$ attached to a
normalizer element $n_0 \in N$ of a Tits system. -/
def oppositeBorel (n₀ : T.subgroupN) : Subgroup G :=
  T.subgroupB.map (MulAut.conj (n₀ : G))

/-- Definitional unfolding of `oppositeBorel` as the conjugate subgroup $n_0 B n_0^{-1}$. -/
theorem oppositeBorel_def (n₀ : T.subgroupN) :
    T.oppositeBorel n₀ = T.subgroupB.map (MulAut.conj (n₀ : G)) := rfl

/-- Membership criterion for the opposite Borel subgroup: $g \in B^-(n_0)$ if and only if
$n_0^{-1} g n_0 \in B$. -/
@[simp, grind =]
theorem mem_oppositeBorel_iff {n₀ : T.subgroupN} {g : G} :
    g ∈ T.oppositeBorel n₀ ↔ (n₀ : G)⁻¹ * g * (n₀ : G) ∈ T.subgroupB := by
  rw [oppositeBorel_def, Subgroup.mem_map]
  exact ⟨fun ⟨b, hb, h⟩ ↦ h ▸ by simpa [MulAut.conj_apply, mul_assoc] using hb,
    fun hg ↦ ⟨(n₀ : G)⁻¹ * g * (n₀ : G), hg, by simp [MulAut.conj_apply, mul_assoc]⟩⟩

/-- Lift independence of the opposite Borel subgroup: normalizer lifts $n_0, n_0' \in N$
representing the same Weyl group element define equal opposite Borel subgroups
$B^-(n_0) = B^-(n_0')$. -/
theorem oppositeBorel_eq_of_mk_eq {n₀ n₀' : T.subgroupN}
    (h : (QuotientGroup.mk n₀ : T.WeylGroup) = QuotientGroup.mk n₀') :
    T.oppositeBorel n₀ = T.oppositeBorel n₀' := by
  have hmem : (n₀ : G)⁻¹ * (n₀' : G) ∈ T.subgroupB := by
    simpa [T.mem_intersection] using QuotientGroup.eq.mp h
  ext g
  simp only [T.mem_oppositeBorel_iff]
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have hprod : ((n₀ : G)⁻¹ * (n₀' : G))⁻¹ * ((n₀ : G)⁻¹ * g * (n₀ : G)) *
        ((n₀ : G)⁻¹ * (n₀' : G)) ∈ T.subgroupB :=
      mul_mem (mul_mem (inv_mem hmem) hg) hmem
    convert hprod using 1
    group
  · have hprod : ((n₀ : G)⁻¹ * (n₀' : G)) * ((n₀' : G)⁻¹ * g * (n₀' : G)) *
        ((n₀ : G)⁻¹ * (n₀' : G))⁻¹ ∈ T.subgroupB :=
      mul_mem (mul_mem hmem hg) (inv_mem hmem)
    convert hprod using 1
    group

/-- The **opposite Bruhat cell** $C_w^-(n_0) \coloneqq n_0 \cdot B(w_0 w)B \subseteq G$ attached
to a normalizer element $n_0 \in N$ with Weyl image $w_0$ and a Weyl element $w \in W$. -/
noncomputable def oppositeBruhatCell (n₀ : T.subgroupN) (w : T.WeylGroup) : Set G :=
  (n₀ : G) • T.bruhatCell ((QuotientGroup.mk n₀ : T.WeylGroup) * w)

/-- Definitional unfolding of `oppositeBruhatCell` as the left translate $n_0 \cdot B(w_0 w)B$. -/
theorem oppositeBruhatCell_def (n₀ : T.subgroupN) (w : T.WeylGroup) :
    T.oppositeBruhatCell n₀ w =
      (n₀ : G) • T.bruhatCell ((QuotientGroup.mk n₀ : T.WeylGroup) * w) := rfl

/-- Membership criterion for an opposite Bruhat cell: $g \in C_w^-(n_0)$ if and only if
$n_0^{-1} g \in B(w_0 w)B$. -/
@[simp, grind =]
theorem mem_oppositeBruhatCell_iff {n₀ : T.subgroupN} {w : T.WeylGroup} {g : G} :
    g ∈ T.oppositeBruhatCell n₀ w ↔
      (n₀ : G)⁻¹ * g ∈ T.bruhatCell ((QuotientGroup.mk n₀ : T.WeylGroup) * w) := by
  rw [oppositeBruhatCell_def, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]

/-- Double-coset realization of opposite Bruhat cells: when $n_0 \in N$ represents a longest
element $w_0 \in W$, for every normalizer lift $n \in N$ one has
$C_{\overline{n}}^-(n_0) = B^-(n_0) n B$. -/
theorem oppositeBruhatCell_mk {n₀ : T.subgroupN}
    (hw₀ : T.coxeterSystem.IsLongest (QuotientGroup.mk n₀)) (n : T.subgroupN) :
    T.oppositeBruhatCell n₀ (QuotientGroup.mk n) =
      DoubleCoset.doubleCoset (n : G) (T.oppositeBorel n₀) T.subgroupB := by
  have hmk : (QuotientGroup.mk n₀ : T.WeylGroup) * QuotientGroup.mk n =
      QuotientGroup.mk (n₀⁻¹ * n) := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hw₀.inv_eq]
  ext g
  rw [T.mem_oppositeBruhatCell_iff, hmk, T.bruhatCell_mk, DoubleCoset.mem_doubleCoset,
    DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨b₁, hb₁, b₂, hb₂, h⟩
    refine ⟨(n₀ : G) * b₁ * (n₀ : G)⁻¹, ?_, b₂, hb₂, ?_⟩
    · rw [SetLike.mem_coe, T.mem_oppositeBorel_iff]
      have hconj : (n₀ : G)⁻¹ * ((n₀ : G) * b₁ * (n₀ : G)⁻¹) * (n₀ : G) = b₁ := by group
      rwa [hconj]
    · have hg : g = (n₀ : G) * ((n₀ : G)⁻¹ * g) := by group
      rw [hg, h, Subgroup.coe_mul, Subgroup.coe_inv]
      group
  · rintro ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    refine ⟨(n₀ : G)⁻¹ * b₁ * (n₀ : G), T.mem_oppositeBorel_iff.mp hb₁, b₂, hb₂, ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_inv]
    group

/-- Every opposite Bruhat cell $C_w^-(n_0)$ absorbs left multiplication by $B^-(n_0)$. -/
@[simp]
theorem oppositeBorel_mul_oppositeBruhatCell (n₀ : T.subgroupN) (w : T.WeylGroup) :
    (T.oppositeBorel n₀ : Set G) * T.oppositeBruhatCell n₀ w = T.oppositeBruhatCell n₀ w := by
  ext g
  constructor
  · rintro ⟨b, hb, x, hx, rfl⟩
    rw [T.mem_oppositeBruhatCell_iff] at hx ⊢
    have hrew : (n₀ : G)⁻¹ * (b * x) =
        ((n₀ : G)⁻¹ * b * (n₀ : G)) * ((n₀ : G)⁻¹ * x) := by group
    rw [hrew, ← T.subgroupB_mul_bruhatCell]
    exact Set.mul_mem_mul (T.mem_oppositeBorel_iff.mp hb) hx
  · intro hg
    exact ⟨1, (T.oppositeBorel n₀).one_mem, g, hg, one_mul g⟩

/-- Every opposite Bruhat cell $C_w^-(n_0)$ absorbs right multiplication by $B$. -/
@[simp]
theorem oppositeBruhatCell_mul_subgroupB (n₀ : T.subgroupN) (w : T.WeylGroup) :
    T.oppositeBruhatCell n₀ w * (T.subgroupB : Set G) = T.oppositeBruhatCell n₀ w := by
  ext g
  constructor
  · rintro ⟨x, hx, b, hb, rfl⟩
    rw [T.mem_oppositeBruhatCell_iff] at hx ⊢
    rw [← mul_assoc, ← T.bruhatCell_mul_subgroupB]
    exact Set.mul_mem_mul hx hb
  · intro hg
    exact ⟨g, hg, 1, T.subgroupB.one_mem, mul_one g⟩

/-- The **opposite parabolic Schubert cell**
$C_w^{P_J, -}(n_0) \coloneqq \pi_J(C_w^-(n_0)) \subseteq G / P_J$. -/
noncomputable def oppositeParabolicCell (n₀ : T.subgroupN) (J : Set T.simple)
    (w : T.WeylGroup) : Set (G ⧸ T.standardParabolic J) :=
  QuotientGroup.mk '' T.oppositeBruhatCell n₀ w

/-- Definitional unfolding of `oppositeParabolicCell` as the quotient image of
`oppositeBruhatCell`. -/
theorem oppositeParabolicCell_def (n₀ : T.subgroupN) (J : Set T.simple) (w : T.WeylGroup) :
    T.oppositeParabolicCell n₀ J w = QuotientGroup.mk '' T.oppositeBruhatCell n₀ w := rfl

/-- Membership criterion for an opposite parabolic Schubert cell in $G / P_J$. -/
@[grind =]
theorem mem_oppositeParabolicCell_iff {n₀ : T.subgroupN} {J : Set T.simple} {w : T.WeylGroup}
    {x : G ⧸ T.standardParabolic J} :
    x ∈ T.oppositeParabolicCell n₀ J w ↔
      ∃ g ∈ T.oppositeBruhatCell n₀ w, QuotientGroup.mk g = x := Iff.rfl

/-- Translation identity $C_w^{P_J, -}(n_0) = n_0 \cdot C_{w_0 w}^{P_J}$ in $G / P_J$. -/
theorem oppositeParabolicCell_eq_smul (n₀ : T.subgroupN) (J : Set T.simple) (w : T.WeylGroup) :
    T.oppositeParabolicCell n₀ J w =
      (n₀ : G) • T.parabolicSchubertCell J ((QuotientGroup.mk n₀ : T.WeylGroup) * w) := by
  ext x
  simp only [T.mem_oppositeParabolicCell_iff, oppositeBruhatCell_def, Set.mem_smul_set,
    T.mem_parabolicSchubertCell_iff]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨QuotientGroup.mk g, ⟨g, hg, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨(n₀ : G) * g, ⟨g, hg, rfl⟩, rfl⟩

/-- Left translation by any element of $B^-(n_0)$ stabilizes $C_w^{P_J, -}(n_0)$ in $G / P_J$. -/
theorem smul_mem_oppositeParabolicCell {n₀ : T.subgroupN} {J : Set T.simple} {w : T.WeylGroup}
    {b : G} (hb : b ∈ T.oppositeBorel n₀) {x : G ⧸ T.standardParabolic J}
    (hx : x ∈ T.oppositeParabolicCell n₀ J w) :
    b • x ∈ T.oppositeParabolicCell n₀ J w := by
  rcases hx with ⟨g, hg, rfl⟩
  exact ⟨b * g, T.oppositeBorel_mul_oppositeBruhatCell n₀ w ▸ Set.mul_mem_mul hb hg, rfl⟩

/-- The **opposite parabolic Schubert variety**
$X_u^{P_J, -}(n_0) \coloneqq n_0 \cdot X_{w_0 \mathrm{proj}_J(u)}^{P_J} \subseteq G / P_J$. -/
noncomputable def oppositeParabolicVariety (n₀ : T.subgroupN) (J : Set T.simple)
    (u : T.WeylGroup) : Set (G ⧸ T.standardParabolic J) :=
  (n₀ : G) • T.parabolicSchubertVariety J
    ((QuotientGroup.mk n₀ : T.WeylGroup) * T.coxeterSystem.minimalCosetRep J u)

/-- Definitional unfolding of `oppositeParabolicVariety` as the translate
$n_0 \cdot X_{w_0 \mathrm{proj}_J(u)}^{P_J}$. -/
theorem oppositeParabolicVariety_def (n₀ : T.subgroupN) (J : Set T.simple) (u : T.WeylGroup) :
    T.oppositeParabolicVariety n₀ J u =
      (n₀ : G) • T.parabolicSchubertVariety J
        ((QuotientGroup.mk n₀ : T.WeylGroup) * T.coxeterSystem.minimalCosetRep J u) := rfl

/-- Membership criterion for an opposite parabolic Schubert variety in $G / P_J$. -/
@[simp, grind =]
theorem mem_oppositeParabolicVariety_iff {n₀ : T.subgroupN} {J : Set T.simple} {u : T.WeylGroup}
    {x : G ⧸ T.standardParabolic J} :
    x ∈ T.oppositeParabolicVariety n₀ J u ↔
      (n₀ : G)⁻¹ • x ∈ T.parabolicSchubertVariety J
        ((QuotientGroup.mk n₀ : T.WeylGroup) * T.coxeterSystem.minimalCosetRep J u) := by
  rw [oppositeParabolicVariety_def, Set.mem_smul_set_iff_inv_smul_mem]

/-- Invariance of the opposite parabolic Schubert variety under replacing $u$ by its minimal
coset representative $\mathrm{proj}_J(u)$. -/
@[simp]
theorem oppositeParabolicVariety_minimalCosetRep (n₀ : T.subgroupN) (J : Set T.simple)
    (u : T.WeylGroup) :
    T.oppositeParabolicVariety n₀ J (T.coxeterSystem.minimalCosetRep J u) =
      T.oppositeParabolicVariety n₀ J u := by
  simp only [oppositeParabolicVariety_def, T.coxeterSystem.minimalCosetRep_minimalCosetRep]

/-- The **open parabolic Richardson stratum**
$\mathring{R}_{u, v}^{P_J}(n_0) \coloneqq C_v^{P_J} \cap C_u^{P_J, -}(n_0) \subseteq G / P_J$. -/
noncomputable def openRichardsonCell (n₀ : T.subgroupN) (J : Set T.simple)
    (u v : T.WeylGroup) : Set (G ⧸ T.standardParabolic J) :=
  T.parabolicSchubertCell J v ∩ T.oppositeParabolicCell n₀ J u

/-- Definitional unfolding of `openRichardsonCell` as $C_v^{P_J} \cap C_u^{P_J, -}(n_0)$. -/
theorem openRichardsonCell_def (n₀ : T.subgroupN) (J : Set T.simple) (u v : T.WeylGroup) :
    T.openRichardsonCell n₀ J u v =
      T.parabolicSchubertCell J v ∩ T.oppositeParabolicCell n₀ J u := rfl

/-- Membership criterion for an open parabolic Richardson stratum in $G / P_J$. -/
@[simp, grind =]
theorem mem_openRichardsonCell_iff {n₀ : T.subgroupN} {J : Set T.simple} {u v : T.WeylGroup}
    {x : G ⧸ T.standardParabolic J} :
    x ∈ T.openRichardsonCell n₀ J u v ↔
      x ∈ T.parabolicSchubertCell J v ∧ x ∈ T.oppositeParabolicCell n₀ J u := Iff.rfl

/-- The **closed parabolic Richardson variety**
$R_{u, v}^{P_J}(n_0) \coloneqq X_v^{P_J} \cap X_u^{P_J, -}(n_0) \subseteq G / P_J$. -/
noncomputable def closedRichardsonVariety (n₀ : T.subgroupN) (J : Set T.simple)
    (u v : T.WeylGroup) : Set (G ⧸ T.standardParabolic J) :=
  T.parabolicSchubertVariety J v ∩ T.oppositeParabolicVariety n₀ J u

/-- Definitional unfolding of `closedRichardsonVariety` as $X_v^{P_J} \cap X_u^{P_J, -}(n_0)$. -/
theorem closedRichardsonVariety_def (n₀ : T.subgroupN) (J : Set T.simple) (u v : T.WeylGroup) :
    T.closedRichardsonVariety n₀ J u v =
      T.parabolicSchubertVariety J v ∩ T.oppositeParabolicVariety n₀ J u := rfl

/-- Membership criterion for a closed parabolic Richardson variety in $G / P_J$. -/
@[simp, grind =]
theorem mem_closedRichardsonVariety_iff {n₀ : T.subgroupN} {J : Set T.simple}
    {u v : T.WeylGroup} {x : G ⧸ T.standardParabolic J} :
    x ∈ T.closedRichardsonVariety n₀ J u v ↔
      x ∈ T.parabolicSchubertVariety J v ∧ x ∈ T.oppositeParabolicVariety n₀ J u := Iff.rfl

/-! ### Order-reversing involution on $W^J$ and opposite parabolic cellular paving -/

/-- The **opposite minimal coset representative** $\tau_J(u) \coloneqq \mathrm{proj}_J(w_0 u)
\in W^J$ attached to an element $w_0 \in W$. -/
noncomputable def oppositeMinimalCosetRep (w₀ : T.WeylGroup) (J : Set T.simple)
    (u : T.WeylGroup) : T.WeylGroup :=
  T.coxeterSystem.minimalCosetRep J (w₀ * u)

/-- Definitional unfolding of `oppositeMinimalCosetRep` as $\mathrm{proj}_J(w_0 u)$. -/
theorem oppositeMinimalCosetRep_def (w₀ : T.WeylGroup) (J : Set T.simple)
    (u : T.WeylGroup) :
    T.oppositeMinimalCosetRep w₀ J u = T.coxeterSystem.minimalCosetRep J (w₀ * u) := rfl

/-- For every $w_0, u \in W$, `oppositeMinimalCosetRep w₀ J u` is a minimal $W_J$-coset
representative. -/
theorem isMinimalCosetRep_oppositeMinimalCosetRep (w₀ : T.WeylGroup) (J : Set T.simple)
    (u : T.WeylGroup) :
    T.coxeterSystem.IsMinimalCosetRep J (T.oppositeMinimalCosetRep w₀ J u) :=
  T.coxeterSystem.isMinimalCosetRep_minimalCosetRep J (w₀ * u)

/-- Involutivity $\tau_J(\tau_J(u)) = u$ on minimal coset representatives $u \in W^J$ when $w_0$
is a longest element of $W$. -/
theorem oppositeMinimalCosetRep_oppositeMinimalCosetRep {w₀ : T.WeylGroup}
    (hw₀ : T.coxeterSystem.IsLongest w₀) {J : Set T.simple} {u : T.WeylGroup}
    (hu : T.coxeterSystem.IsMinimalCosetRep J u) :
    T.oppositeMinimalCosetRep w₀ J (T.oppositeMinimalCosetRep w₀ J u) = u := by
  refine (T.coxeterSystem.eq_minimalCosetRep_iff.mpr ⟨hu, ?_⟩).symm
  have hp : (w₀ * u)⁻¹ * T.oppositeMinimalCosetRep w₀ J u ∈ T.coxeterSystem.parabolic J :=
    T.coxeterSystem.inv_mul_minimalCosetRep_mem J (w₀ * u)
  have hrew : (w₀ * T.oppositeMinimalCosetRep w₀ J u)⁻¹ * u =
      ((w₀ * u)⁻¹ * T.oppositeMinimalCosetRep w₀ J u)⁻¹ := by
    rw [mul_inv_rev, mul_inv_rev, inv_inv, hw₀.inv_eq]
    group
  exact hrew ▸ inv_mem hp

/-- Bundled involution $\tau_J : W^J \xrightarrow{\sim} W^J$ sending $u \in W^J$ to
$\mathrm{proj}_J(w_0 u)$ for a longest element $w_0 \in W$. -/
noncomputable def oppositeMinimalCosetRepEquiv {w₀ : T.WeylGroup}
    (hw₀ : T.coxeterSystem.IsLongest w₀) (J : Set T.simple) :
    {u : T.WeylGroup // T.coxeterSystem.IsMinimalCosetRep J u} ≃
      {u : T.WeylGroup // T.coxeterSystem.IsMinimalCosetRep J u} where
  toFun u := ⟨T.oppositeMinimalCosetRep w₀ J u.1,
    T.isMinimalCosetRep_oppositeMinimalCosetRep w₀ J u.1⟩
  invFun u := ⟨T.oppositeMinimalCosetRep w₀ J u.1,
    T.isMinimalCosetRep_oppositeMinimalCosetRep w₀ J u.1⟩
  left_inv u := Subtype.ext (T.oppositeMinimalCosetRep_oppositeMinimalCosetRep hw₀ u.2)
  right_inv u := Subtype.ext (T.oppositeMinimalCosetRep_oppositeMinimalCosetRep hw₀ u.2)

/-- Coercion of `oppositeMinimalCosetRepEquiv` to $W$ agrees with `oppositeMinimalCosetRep`. -/
@[simp, grind =]
theorem coe_oppositeMinimalCosetRepEquiv_apply {w₀ : T.WeylGroup}
    (hw₀ : T.coxeterSystem.IsLongest w₀) (J : Set T.simple)
    (u : {u : T.WeylGroup // T.coxeterSystem.IsMinimalCosetRep J u}) :
    (T.oppositeMinimalCosetRepEquiv hw₀ J u : T.WeylGroup) =
      T.oppositeMinimalCosetRep w₀ J u.1 := rfl

/-- The bundled equivalence `oppositeMinimalCosetRepEquiv` is its own inverse. -/
@[simp]
theorem oppositeMinimalCosetRepEquiv_symm {w₀ : T.WeylGroup}
    (hw₀ : T.coxeterSystem.IsLongest w₀) (J : Set T.simple) :
    (T.oppositeMinimalCosetRepEquiv hw₀ J).symm = T.oppositeMinimalCosetRepEquiv hw₀ J := rfl

/-- **Order-reversal on $W^J$**: for a longest element $w_0 \in W$ and $u, v \in W^J$,
$u \le v$ in Bruhat order if and only if $\tau_J(v) \le \tau_J(u)$. -/
theorem bruhatLE_oppositeMinimalCosetRep_iff {w₀ : T.WeylGroup}
    (hw₀ : T.coxeterSystem.IsLongest w₀) {J : Set T.simple} {u v : T.WeylGroup}
    (hu : T.coxeterSystem.IsMinimalCosetRep J u)
    (hv : T.coxeterSystem.IsMinimalCosetRep J v) :
    T.coxeterSystem.BruhatLE u v ↔
      T.coxeterSystem.BruhatLE (T.oppositeMinimalCosetRep w₀ J v)
        (T.oppositeMinimalCosetRep w₀ J u) := by
  have hstep : ∀ {a b : T.WeylGroup}, T.coxeterSystem.BruhatLE a b →
      T.coxeterSystem.BruhatLE (T.oppositeMinimalCosetRep w₀ J b)
        (T.oppositeMinimalCosetRep w₀ J a) :=
    fun hab ↦ (hw₀.bruhatLE_mul_left_iff.mpr hab).minimalCosetRep J
  refine ⟨hstep, fun h ↦ ?_⟩
  have h' := hstep h
  rwa [T.oppositeMinimalCosetRep_oppositeMinimalCosetRep hw₀ hu,
    T.oppositeMinimalCosetRep_oppositeMinimalCosetRep hw₀ hv] at h'

/-- Every opposite parabolic Schubert cell $C_w^{P_J, -}(n_0) \subseteq G / P_J$ is nonempty. -/
theorem oppositeParabolicCell_nonempty (n₀ : T.subgroupN) (J : Set T.simple) (w : T.WeylGroup) :
    (T.oppositeParabolicCell n₀ J w).Nonempty := by
  rw [T.oppositeParabolicCell_eq_smul]
  exact (T.parabolicSchubertCell_nonempty J _).smul_set

/-- Two Weyl elements $w_1, w_2 \in W$ define the same opposite parabolic Schubert cell
$C_{w_1}^{P_J, -}(n_0) = C_{w_2}^{P_J, -}(n_0)$ if and only if $w_1^{-1} w_2 \in W_J$. -/
theorem oppositeParabolicCell_eq_iff (n₀ : T.subgroupN) (J : Set T.simple)
    (w₁ w₂ : T.WeylGroup) :
    T.oppositeParabolicCell n₀ J w₁ = T.oppositeParabolicCell n₀ J w₂ ↔
      w₁⁻¹ * w₂ ∈ T.coxeterSystem.parabolic J := by
  set w₀ : T.WeylGroup := QuotientGroup.mk n₀
  have hsmul : (n₀ : G) • T.parabolicSchubertCell J (w₀ * w₁) =
      (n₀ : G) • T.parabolicSchubertCell J (w₀ * w₂) ↔
      T.parabolicSchubertCell J (w₀ * w₁) = T.parabolicSchubertCell J (w₀ * w₂) :=
    ⟨fun h ↦ by simpa [inv_smul_smul] using congrArg ((n₀ : G)⁻¹ • ·) h, congrArg ((n₀ : G) • ·)⟩
  rw [T.oppositeParabolicCell_eq_smul, T.oppositeParabolicCell_eq_smul, hsmul,
    T.parabolicSchubertCell_eq_iff]
  have hrew : (w₀ * w₁)⁻¹ * (w₀ * w₂) = w₁⁻¹ * w₂ := by group
  rw [hrew]

/-- Two opposite parabolic Schubert cells $C_{w_1}^{P_J, -}(n_0)$ and $C_{w_2}^{P_J, -}(n_0)$
intersect nontrivially if and only if $w_1^{-1} w_2 \in W_J$. -/
theorem oppositeParabolicCell_inter_nonempty_iff (n₀ : T.subgroupN) (J : Set T.simple)
    (w₁ w₂ : T.WeylGroup) :
    (T.oppositeParabolicCell n₀ J w₁ ∩ T.oppositeParabolicCell n₀ J w₂).Nonempty ↔
      w₁⁻¹ * w₂ ∈ T.coxeterSystem.parabolic J := by
  set w₀ : T.WeylGroup := QuotientGroup.mk n₀
  rw [T.oppositeParabolicCell_eq_smul, T.oppositeParabolicCell_eq_smul,
    ← Set.smul_set_inter, Set.smul_set_nonempty, T.parabolicSchubertCell_inter_nonempty_iff]
  have hrew : (w₀ * w₁)⁻¹ * (w₀ * w₂) = w₁⁻¹ * w₂ := by group
  rw [hrew]

/-- Equivalence of equality, non-empty intersection, and left-$W_J$-coset coincidence for opposite
parabolic Schubert cells. -/
theorem oppositeParabolicCell_tfae (n₀ : T.subgroupN) (J : Set T.simple)
    (w₁ w₂ : T.WeylGroup) :
    List.TFAE [
      T.oppositeParabolicCell n₀ J w₁ = T.oppositeParabolicCell n₀ J w₂,
      (T.oppositeParabolicCell n₀ J w₁ ∩ T.oppositeParabolicCell n₀ J w₂).Nonempty,
      w₁⁻¹ * w₂ ∈ T.coxeterSystem.parabolic J] := by
  tfae_have 1 ↔ 3 := T.oppositeParabolicCell_eq_iff n₀ J w₁ w₂
  tfae_have 2 ↔ 3 := T.oppositeParabolicCell_inter_nonempty_iff n₀ J w₁ w₂
  tfae_finish

/-- Invariance of the opposite parabolic Schubert cell under replacing $w$ by its minimal coset
representative $\mathrm{proj}_J(w)$. -/
@[simp]
theorem oppositeParabolicCell_minimalCosetRep (n₀ : T.subgroupN) (J : Set T.simple)
    (w : T.WeylGroup) :
    T.oppositeParabolicCell n₀ J (T.coxeterSystem.minimalCosetRep J w) =
      T.oppositeParabolicCell n₀ J w := by
  rw [T.oppositeParabolicCell_eq_iff]
  simpa using inv_mem (T.coxeterSystem.inv_mul_minimalCosetRep_mem J w)

/-- The opposite parabolic Schubert cells $\{C_u^{P_J, -}(n_0)\}_{u \in W^J}$ indexed by minimal
coset representatives are pairwise disjoint. -/
theorem pairwise_disjoint_oppositeParabolicCell (n₀ : T.subgroupN) (J : Set T.simple) :
    Pairwise (Function.onFun Disjoint
      (fun u : {u : T.WeylGroup // T.coxeterSystem.IsMinimalCosetRep J u} ↦
        T.oppositeParabolicCell n₀ J u.1)) := by
  intro u₁ u₂ hne
  rw [Function.onFun, Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
  intro x hx
  exact hne (Subtype.ext (u₁.2.eq_of_inv_mul_mem T.coxeterSystem u₂.2
    ((T.oppositeParabolicCell_inter_nonempty_iff n₀ J u₁.1 u₂.1).mp ⟨x, hx⟩)))

/-- **Opposite parabolic Bruhat paving**: when $n_0 \in N$ represents a longest element
$w_0 \in W$, the cells $\{C_u^{P_J, -}(n_0)\}_{u \in W^J}$ cover $G / P_J$. -/
theorem iUnion_oppositeParabolicCell_eq_univ {n₀ : T.subgroupN}
    (hw₀ : T.coxeterSystem.IsLongest (QuotientGroup.mk n₀)) (J : Set T.simple) :
    (⋃ u : {u : T.WeylGroup // T.coxeterSystem.IsMinimalCosetRep J u},
      T.oppositeParabolicCell n₀ J u.1) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨⟨y, hy⟩, hxy⟩ := Set.mem_iUnion.mp
    (T.iUnion_parabolicSchubertCell_eq_univ J ▸ Set.mem_univ ((n₀ : G)⁻¹ • x))
  set w₀ : T.WeylGroup := QuotientGroup.mk n₀
  let u := T.oppositeMinimalCosetRep w₀ J y
  have hu : T.coxeterSystem.IsMinimalCosetRep J u :=
    T.isMinimalCosetRep_oppositeMinimalCosetRep w₀ J y
  refine Set.mem_iUnion.mpr ⟨⟨u, hu⟩, ?_⟩
  have hcell : T.parabolicSchubertCell J (w₀ * u) = T.parabolicSchubertCell J y := by
    rw [← T.parabolicSchubertCell_minimalCosetRep J (w₀ * u)]
    change T.parabolicSchubertCell J (T.oppositeMinimalCosetRep w₀ J u) = _
    rw [T.oppositeMinimalCosetRep_oppositeMinimalCosetRep hw₀ hy]
  rw [T.oppositeParabolicCell_eq_smul, hcell, Set.mem_smul_set_iff_inv_smul_mem]
  exact hxy

/-- **Opposite parabolic Schubert variety cell union**: when $n_0 \in N$ represents a longest
element $w_0 \in W$, $X_u^{P_J, -}(n_0)$ is the union of $C_z^{P_J, -}(n_0)$ over $z \in W^J$
satisfying $\mathrm{proj}_J(u) \le z$. -/
theorem oppositeParabolicVariety_eq_biUnion {n₀ : T.subgroupN}
    (hw₀ : T.coxeterSystem.IsLongest (QuotientGroup.mk n₀)) (J : Set T.simple)
    (u : T.WeylGroup) :
    T.oppositeParabolicVariety n₀ J u =
      ⋃ (z : T.WeylGroup) (_ : T.coxeterSystem.IsMinimalCosetRep J z)
        (_ : T.coxeterSystem.BruhatLE (T.coxeterSystem.minimalCosetRep J u) z),
        T.oppositeParabolicCell n₀ J z := by
  set w₀ : T.WeylGroup := QuotientGroup.mk n₀
  set u₀ := T.coxeterSystem.minimalCosetRep J u
  have hu₀ : T.coxeterSystem.IsMinimalCosetRep J u₀ :=
    T.coxeterSystem.isMinimalCosetRep_minimalCosetRep J u
  ext x
  simp only [T.mem_oppositeParabolicVariety_iff, T.mem_parabolicSchubertVariety_iff,
    Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨y, hy, hle, hxy⟩
    let z := T.oppositeMinimalCosetRep w₀ J y
    have hz : T.coxeterSystem.IsMinimalCosetRep J z :=
      T.isMinimalCosetRep_oppositeMinimalCosetRep w₀ J y
    have hu₀z : T.coxeterSystem.BruhatLE u₀ z := by
      rw [T.bruhatLE_oppositeMinimalCosetRep_iff hw₀ hu₀ hz,
        T.oppositeMinimalCosetRep_oppositeMinimalCosetRep hw₀ hy]
      exact hle
    refine ⟨z, hz, hu₀z, ?_⟩
    have hcell : T.parabolicSchubertCell J (w₀ * z) = T.parabolicSchubertCell J y := by
      rw [← T.parabolicSchubertCell_minimalCosetRep J (w₀ * z)]
      change T.parabolicSchubertCell J (T.oppositeMinimalCosetRep w₀ J z) = _
      rw [T.oppositeMinimalCosetRep_oppositeMinimalCosetRep hw₀ hy]
    rw [T.oppositeParabolicCell_eq_smul, hcell, Set.mem_smul_set_iff_inv_smul_mem]
    exact hxy
  · rintro ⟨z, hz, hu₀z, hxz⟩
    let y := T.oppositeMinimalCosetRep w₀ J z
    have hy : T.coxeterSystem.IsMinimalCosetRep J y :=
      T.isMinimalCosetRep_oppositeMinimalCosetRep w₀ J z
    refine ⟨y, hy, (T.bruhatLE_oppositeMinimalCosetRep_iff hw₀ hu₀ hz).mp hu₀z, ?_⟩
    rw [T.oppositeParabolicCell_eq_smul, Set.mem_smul_set_iff_inv_smul_mem] at hxz
    rwa [show T.parabolicSchubertCell J y = T.parabolicSchubertCell J (w₀ * z) from
      T.parabolicSchubertCell_minimalCosetRep J (w₀ * z)]

/-! ### Cell multiplication and the Deodhar--Richardson non-emptiness criterion -/

/-- **Length-additive Bruhat cell multiplication**: whenever $\ell(x y) = \ell(x) + \ell(y)$ in
$W$, $(B x B)(B y B) = B (x y) B$. -/
theorem bruhatCell_mul_of_length_eq {x y : T.WeylGroup}
    (hlen : T.coxeterSystem.length (x * y) =
      T.coxeterSystem.length x + T.coxeterSystem.length y) :
    T.bruhatCell x * T.bruhatCell y = T.bruhatCell (x * y) := by
  obtain ⟨ω, hωred, rfl⟩ := T.coxeterSystem.exists_isReduced y
  induction ω using List.reverseRecOn with
  | nil =>
    rw [CoxeterSystem.wordProd_nil, mul_one, T.bruhatCell_one, T.bruhatCell_mul_subgroupB]
  | append_singleton ω s ih =>
    have hωred' : T.coxeterSystem.IsReduced ω := by simpa using hωred.take ω.length
    have hωlen : T.coxeterSystem.length (T.coxeterSystem.wordProd ω) = ω.length := hωred'.eq
    have hslen : T.coxeterSystem.length (T.coxeterSystem.wordProd ω * (s : T.WeylGroup)) =
        ω.length + 1 := by
      have heq := hωred.eq
      rwa [T.coxeterSystem.wordProd_append, T.coxeterSystem.wordProd_singleton,
        T.coxeterSystem_simple, List.length_append, List.length_singleton] at heq
    rw [T.coxeterSystem.wordProd_append, T.coxeterSystem.wordProd_singleton,
      T.coxeterSystem_simple] at hlen ⊢
    have hxω_le : T.coxeterSystem.length (x * T.coxeterSystem.wordProd ω) ≤
        T.coxeterSystem.length x + ω.length := by
      have hsub := T.coxeterSystem.length_mul_le x (T.coxeterSystem.wordProd ω)
      omega
    have hxs_le : T.coxeterSystem.length (x * (T.coxeterSystem.wordProd ω * (s : T.WeylGroup))) ≤
        T.coxeterSystem.length (x * T.coxeterSystem.wordProd ω) + 1 := by
      rw [← mul_assoc]
      have h1 := T.wordLength_mul_simple_le (x * T.coxeterSystem.wordProd ω) s.property
      simpa only [← T.coxeterSystem_length] using h1
    have hxω_eq : T.coxeterSystem.length (x * T.coxeterSystem.wordProd ω) =
        T.coxeterSystem.length x + T.coxeterSystem.length (T.coxeterSystem.wordProd ω) := by
      omega
    have hih := ih hωred' hxω_eq
    have hys : T.bruhatCell (T.coxeterSystem.wordProd ω) * T.bruhatCell (s : T.WeylGroup) =
        T.bruhatCell (T.coxeterSystem.wordProd ω * (s : T.WeylGroup)) := by
      apply T.bruhatCell_mul_eq_of_wordLength_le_right _ s.property
      simp only [← T.coxeterSystem_length]
      omega
    have hxys : T.bruhatCell (x * T.coxeterSystem.wordProd ω) * T.bruhatCell (s : T.WeylGroup) =
        T.bruhatCell (x * T.coxeterSystem.wordProd ω * (s : T.WeylGroup)) := by
      apply T.bruhatCell_mul_eq_of_wordLength_le_right _ s.property
      simp only [← T.coxeterSystem_length]
      rw [mul_assoc]
      omega
    rw [← hys, ← mul_assoc, hih, hxys, mul_assoc]

/-- **Longest-element Bruhat cell inclusion**: for a longest element $w_0 \in W$ and any $x, y \in
W$ satisfying $x \le y$ in Bruhat order, $B (w_0 x) B \subseteq (B w_0 B)(B y B)$. -/
theorem bruhatCell_longest_mul_subset_mul {w₀ x y : T.WeylGroup}
    (hw₀ : T.coxeterSystem.IsLongest w₀) (hxy : T.coxeterSystem.BruhatLE x y) :
    T.bruhatCell (w₀ * x) ⊆ T.bruhatCell w₀ * T.bruhatCell y := by
  suffices H : ∀ n : ℕ, ∀ x y : T.WeylGroup, T.coxeterSystem.length y = n →
      T.coxeterSystem.BruhatLE x y →
        T.bruhatCell (w₀ * x) ⊆ T.bruhatCell w₀ * T.bruhatCell y from H _ x y rfl hxy
  intro n
  induction n with
  | zero =>
    intro x y hy0 hxy
    have hy1 : y = 1 := T.coxeterSystem.length_eq_zero_iff.mp hy0
    subst hy1
    have hx1 : x = 1 := T.coxeterSystem.bruhatLE_one_iff.mp hxy
    subst hx1
    rw [mul_one, T.bruhatCell_one, T.bruhatCell_mul_subgroupB]
  | succ n ih =>
    intro x y hyn hxy
    have hy_ne : y ≠ 1 := fun h1 ↦ by simp [h1] at hyn
    obtain ⟨s, hs⟩ := T.coxeterSystem.exists_rightDescent_of_ne_one hy_ne
    let y' := y * (s : T.WeylGroup)
    have hy's : y' * (s : T.WeylGroup) = y := by
      simp [y', T.simple_mul_simple_cancel_right _ s.property]
    have hy'_len : T.coxeterSystem.length y' = n := by
      have hdesc := T.coxeterSystem.isRightDescent_iff.mp hs
      rw [T.coxeterSystem_simple] at hdesc
      dsimp only [y']
      omega
    have hy_cell : T.bruhatCell y' * T.bruhatCell (s : T.WeylGroup) = T.bruhatCell y := by
      rw [← hy's]
      apply T.bruhatCell_mul_eq_of_wordLength_le_right _ s.property
      simp only [← T.coxeterSystem_length, hy's]
      omega
    by_cases hxs : T.coxeterSystem.IsRightDescent x s
    · let x' := x * (s : T.WeylGroup)
      have hx'y' : T.coxeterSystem.BruhatLE x' y' := by
        simpa [x', y', T.coxeterSystem_simple] using
          (hxy.inv.simple_mul_simple_mul_of_isLeftDescent
            (T.coxeterSystem.isLeftDescent_inv_iff.mpr hxs)).inv
      have hih := ih x' y' hy'_len hx'y'
      have hx's : (w₀ * x') * (s : T.WeylGroup) = w₀ * x := by
        simp [x', mul_assoc, T.simple_mul_simple_cancel_right _ s.property]
      have hsub : T.bruhatCell (w₀ * x) ⊆
          T.bruhatCell (w₀ * x') * T.bruhatCell (s : T.WeylGroup) := by
        rw [← hx's]
        exact T.subset_bruhatCell_mul_right _ _
      exact hsub.trans ((Set.mul_subset_mul_right hih).trans (by rw [mul_assoc, hy_cell]))
    · have hxy' : T.coxeterSystem.BruhatLE x y' := by
        simpa [y', T.coxeterSystem_simple] using hxy.bruhatLE_mul_simple hxs
      have hih := ih x y' hy'_len hxy'
      have hlt : T.simpleGenerators.wordLength (w₀ * x * (s : T.WeylGroup)) <
          T.simpleGenerators.wordLength (w₀ * x) := by
        simp only [← T.coxeterSystem_length]
        have h1 := hw₀.length_mul_left_add_length (x * (s : T.WeylGroup))
        have h2 := hw₀.length_mul_left_add_length x
        have h3 := T.coxeterSystem.not_isRightDescent_iff.mp hxs
        rw [T.coxeterSystem_simple] at h3
        rw [mul_assoc]
        omega
      have hsub : T.bruhatCell (w₀ * x) ⊆
          T.bruhatCell (w₀ * x) * T.bruhatCell (s : T.WeylGroup) := by
        rw [T.bruhatCell_mul_eq_union_of_wordLength_lt_right _ s.property hlt]
        exact Set.subset_union_right
      exact hsub.trans ((Set.mul_subset_mul_right hih).trans (by rw [mul_assoc, hy_cell]))

private theorem bruhatCell_wordProd_subset_prod (ω : List T.simple) :
    T.bruhatCell (T.coxeterSystem.wordProd ω) ⊆
      ((ω.map Subtype.val).map T.bruhatCell).prod * (T.subgroupB : Set G) := by
  induction ω with
  | nil => simp
  | cons s ω ih =>
    rw [T.coxeterSystem.wordProd_cons, T.coxeterSystem_simple, List.map_cons, List.map_cons,
      List.prod_cons, mul_assoc]
    exact (T.subset_bruhatCell_mul_of_mem_simple s.property _).trans (Set.mul_subset_mul_left ih)

private theorem exists_sublist_bruhatCell_mul_wordProd (w : T.WeylGroup) (τ : List T.simple)
    {x y : G} (hx : x ∈ T.bruhatCell w) (hy : y ∈ T.bruhatCell (T.coxeterSystem.wordProd τ)) :
    ∃ ρ : List T.simple, ρ.Sublist τ ∧
      x * y ∈ T.bruhatCell (w * T.coxeterSystem.wordProd ρ) := by
  induction τ using List.reverseRecOn generalizing y with
  | nil =>
    rw [CoxeterSystem.wordProd_nil, T.bruhatCell_one] at hy
    refine ⟨[], List.Sublist.refl [], ?_⟩
    rw [CoxeterSystem.wordProd_nil, mul_one, ← T.bruhatCell_mul_subgroupB]
    exact Set.mul_mem_mul hx hy
  | append_singleton τ s ih =>
    rw [T.coxeterSystem.wordProd_append, T.coxeterSystem.wordProd_singleton,
      T.coxeterSystem_simple] at hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ :=
      T.subset_bruhatCell_mul_right _ _ hy
    obtain ⟨ρ, hρsub, hxy₁⟩ := ih hy₁
    have hxy : x * (y₁ * y₂) ∈
        T.bruhatCell (w * T.coxeterSystem.wordProd ρ) * T.bruhatCell (s : T.WeylGroup) := by
      rw [← mul_assoc]
      exact Set.mul_mem_mul hxy₁ hy₂
    rcases T.bruhatCell_mul_subset_union_of_mem_simple_right _ s.property hxy with h1 | h2
    · refine ⟨ρ ++ [s], hρsub.append (List.Sublist.refl [s]), ?_⟩
      rwa [T.coxeterSystem.wordProd_append, T.coxeterSystem.wordProd_singleton,
        T.coxeterSystem_simple, ← mul_assoc]
    · exact ⟨ρ, hρsub.trans (List.sublist_append_left τ [s]), h2⟩

/-- **Borel Richardson non-emptiness in $G$**: when $n_0 \in N$ represents a longest element
$w_0 \in W$, $B v B \cap C_u^-(n_0) \ne \emptyset$ if and only if $u \le v$ in Bruhat order. -/
theorem bruhatCell_inter_oppositeBruhatCell_nonempty_iff {n₀ : T.subgroupN}
    (hw₀ : T.coxeterSystem.IsLongest (QuotientGroup.mk n₀)) (u v : T.WeylGroup) :
    (T.bruhatCell v ∩ T.oppositeBruhatCell n₀ u).Nonempty ↔
      T.coxeterSystem.BruhatLE u v := by
  set w₀ : T.WeylGroup := QuotientGroup.mk n₀
  constructor
  · rintro ⟨g, hgv, hgu⟩
    rw [T.mem_oppositeBruhatCell_iff] at hgu
    have hg_prod : g ∈ T.bruhatCell w₀ * T.bruhatCell (w₀ * u) := by
      refine ⟨(n₀ : G), ?_, (n₀ : G)⁻¹ * g, hgu, by group⟩
      rw [T.bruhatCell_mk]
      exact DoubleCoset.mem_doubleCoset_self _ _ _
    obtain ⟨ω, hωred, hωprod⟩ := T.coxeterSystem.exists_isReduced (w₀ * u)
    obtain ⟨c, hcw₀, d, hdu, rfl⟩ := hg_prod
    obtain ⟨d₁, hd₁, b, hb, rfl⟩ := T.bruhatCell_wordProd_subset_prod ω (hωprod ▸ hdu)
    obtain ⟨q, hqsub, hdq⟩ := T.exists_sublist_of_mem_prod_bruhatCell
      (fun x hx ↦ by obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact s.property) hd₁
    obtain ⟨σ, hσsub, rfl⟩ := List.sublist_map_iff.mp hqsub
    rw [← T.coxeterSystem_wordProd] at hdq
    have hd₁b : d₁ * b ∈ T.bruhatCell (T.coxeterSystem.wordProd σ) := by
      rw [← T.bruhatCell_mul_subgroupB]
      exact Set.mul_mem_mul hdq hb
    obtain ⟨ρ, hρσ, hcd_ρ⟩ := T.exists_sublist_bruhatCell_mul_wordProd w₀ σ hcw₀ hd₁b
    have hv_eq : v = w₀ * T.coxeterSystem.wordProd ρ :=
      T.eq_of_mem_bruhatCell_of_mem hgv hcd_ρ
    have hρ_le : T.coxeterSystem.BruhatLE (T.coxeterSystem.wordProd ρ) (w₀ * u) :=
      hωprod ▸ T.coxeterSystem.bruhatLE_wordProd_of_sublist hωred (hρσ.trans hσsub)
    have hrev := hw₀.bruhatLE_mul_left_iff.mpr hρ_le
    rwa [hw₀.mul_mul_cancel_left, ← hv_eq] at hrev
  · intro huv
    have hw₀_le : T.coxeterSystem.BruhatLE (w₀ * v) (w₀ * u) := hw₀.bruhatLE_mul_left_iff.mpr huv
    have hsub : T.bruhatCell v ⊆ T.bruhatCell w₀ * T.bruhatCell (w₀ * u) := by
      have h := T.bruhatCell_longest_mul_subset_mul hw₀ hw₀_le
      rwa [hw₀.mul_mul_cancel_left] at h
    obtain ⟨n, -, hn⟩ := T.exists_mem_bruhatCell v
    obtain ⟨a, ha, h, hh, hnh⟩ := hsub hn
    rw [T.bruhatCell_mk, DoubleCoset.mem_doubleCoset] at ha
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := ha
    have hc_opp : (n₀ : G) * (b₂ * h) ∈ T.oppositeBruhatCell n₀ u := by
      rw [T.mem_oppositeBruhatCell_iff]
      have hrew : (n₀ : G)⁻¹ * ((n₀ : G) * (b₂ * h)) = b₂ * h := by group
      rw [hrew, ← T.subgroupB_mul_bruhatCell]
      exact Set.mul_mem_mul hb₂ hh
    have hc_v : (n₀ : G) * (b₂ * h) ∈ T.bruhatCell v := by
      have hrew : (n₀ : G) * (b₂ * h) = b₁⁻¹ * (n : G) := by
        rw [← hnh]
        group
      rw [hrew, ← T.subgroupB_mul_bruhatCell]
      exact Set.mul_mem_mul (inv_mem hb₁) hn
    exact ⟨(n₀ : G) * (b₂ * h), hc_v, hc_opp⟩

/-- **Deodhar--Richardson non-emptiness criterion**: when $n_0 \in N$ represents a longest element
$w_0 \in W$, for any minimal coset representatives $u, v \in W^J$, the open parabolic Richardson
stratum $\mathring{R}_{u, v}^{P_J}(n_0) = C_v^{P_J} \cap C_u^{P_J, -}(n_0)$ is nonempty if and only
if $u \le v$ in Bruhat order. -/
theorem openRichardsonCell_nonempty_iff_bruhatLE {n₀ : T.subgroupN}
    (hw₀ : T.coxeterSystem.IsLongest (QuotientGroup.mk n₀)) {J : Set T.simple}
    {u v : T.WeylGroup} (hu : T.coxeterSystem.IsMinimalCosetRep J u)
    (hv : T.coxeterSystem.IsMinimalCosetRep J v) :
    (T.openRichardsonCell n₀ J u v).Nonempty ↔ T.coxeterSystem.BruhatLE u v := by
  constructor
  · rintro ⟨x, hxv, hxu⟩
    obtain ⟨g, hgv, rfl⟩ := T.mem_parabolicSchubertCell_iff.mp hxv
    obtain ⟨c, hcu, hmk⟩ := T.mem_oppositeParabolicCell_iff.mp hxu
    have hmemP : g⁻¹ * c ∈ T.standardParabolic J := QuotientGroup.eq.mp hmk.symm
    obtain ⟨p, hp, hgp⟩ := T.mem_standardParabolic_iff.mp hmemP
    have hpJ : p ∈ T.coxeterSystem.parabolic J := by
      rwa [PaperLib.TitsSystem.coxeterSystem_parabolic T]
    have hc_prod : c ∈ T.bruhatCell v * T.bruhatCell p := ⟨g, hgv, g⁻¹ * c, hgp, by group⟩
    rw [T.bruhatCell_mul_of_length_eq (T.coxeterSystem.length_mul_of_isMinimalCosetRep hv hpJ)]
      at hc_prod
    have hle_vp : T.coxeterSystem.BruhatLE u (v * p) :=
      (T.bruhatCell_inter_oppositeBruhatCell_nonempty_iff hw₀ u (v * p)).mp ⟨c, hc_prod, hcu⟩
    exact hu.bruhatLE_of_bruhatLE_mul T.coxeterSystem hpJ hle_vp
  · intro huv
    obtain ⟨c, hcv, hcu⟩ :=
      (T.bruhatCell_inter_oppositeBruhatCell_nonempty_iff hw₀ u v).mpr huv
    exact ⟨QuotientGroup.mk c, ⟨c, hcv, rfl⟩, ⟨c, hcu, rfl⟩⟩

/-- Borel complete-flag specialization ($J = \emptyset$) of the Richardson non-emptiness criterion:
for arbitrary $u, v \in W$, $\mathring{R}_{u, v}^{P_\emptyset}(n_0) \ne \emptyset \iff u \le v$. -/
theorem openRichardsonCell_empty_nonempty_iff_bruhatLE {n₀ : T.subgroupN}
    (hw₀ : T.coxeterSystem.IsLongest (QuotientGroup.mk n₀)) (u v : T.WeylGroup) :
    (T.openRichardsonCell n₀ ∅ u v).Nonempty ↔ T.coxeterSystem.BruhatLE u v := by
  have hmin : ∀ w : T.WeylGroup, T.coxeterSystem.IsMinimalCosetRep ∅ w :=
    fun w ↦ T.coxeterSystem.isMinimalCosetRep_iff.mpr fun _ hs ↦ absurd hs (Set.notMem_empty _)
  exact T.openRichardsonCell_nonempty_iff_bruhatLE hw₀ (hmin u) (hmin v)

/-! ### Closed parabolic Richardson interval decomposition and containment characterization -/

/-- Every open parabolic Richardson stratum $\mathring{R}_{u, v}^{P_J}(n_0)$ with $u \in W^J$ and
$v \in W$ is contained in the closed parabolic Richardson variety $R_{u, v}^{P_J}(n_0)$. -/
theorem openRichardsonCell_subset_closedRichardsonVariety {n₀ : T.subgroupN}
    (hw₀ : T.coxeterSystem.IsLongest (QuotientGroup.mk n₀)) {J : Set T.simple}
    {u : T.WeylGroup} (hu : T.coxeterSystem.IsMinimalCosetRep J u) (v : T.WeylGroup) :
    T.openRichardsonCell n₀ J u v ⊆ T.closedRichardsonVariety n₀ J u v := by
  rintro x ⟨hxv, hxu⟩
  refine ⟨T.parabolicSchubertCell_subset_parabolicSchubertVariety J v hxv, ?_⟩
  rw [T.oppositeParabolicVariety_eq_biUnion hw₀ J u]
  refine Set.mem_iUnion₂.mpr ⟨u, hu, Set.mem_iUnion.mpr ⟨?_, hxu⟩⟩
  rw [hu.minimalCosetRep_eq T.coxeterSystem]

/-- Distinct pairs $(x_1, y_1) \ne (x_2, y_2)$ in $W^J \times W^J$ index disjoint open parabolic
Richardson strata $\mathring{R}_{x, y}^{P_J}(n_0)$. -/
theorem pairwise_disjoint_openRichardsonCell (n₀ : T.subgroupN) (J : Set T.simple) :
    Pairwise (Function.onFun Disjoint
      (fun p : {u : T.WeylGroup // T.coxeterSystem.IsMinimalCosetRep J u} ×
          {v : T.WeylGroup // T.coxeterSystem.IsMinimalCosetRep J v} ↦
        T.openRichardsonCell n₀ J p.1.1 p.2.1)) := by
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro q ⟨hqv₁, hqu₁⟩ ⟨hqv₂, hqu₂⟩
  apply hne
  have hu : u₁ = u₂ := by
    by_contra hu_ne
    exact Set.disjoint_left.mp (T.pairwise_disjoint_oppositeParabolicCell n₀ J hu_ne) hqu₁ hqu₂
  have hv : v₁ = v₂ := by
    by_contra hv_ne
    exact Set.disjoint_left.mp (T.pairwise_disjoint_parabolicSchubertCell J hv_ne) hqv₁ hqv₂
  exact Prod.ext hu hv

/-- **Closed Richardson interval decomposition**: for $u, v \in W^J$, $R_{u, v}^{P_J}(n_0)$
decomposes as the union of the open Richardson strata $\mathring{R}_{x, y}^{P_J}(n_0)$ over
$x, y \in W^J$ satisfying $u \le x \le y \le v$. -/
theorem closedRichardsonVariety_eq_biUnion_openRichardsonCell {n₀ : T.subgroupN}
    (hw₀ : T.coxeterSystem.IsLongest (QuotientGroup.mk n₀)) {J : Set T.simple}
    {u v : T.WeylGroup} (hu : T.coxeterSystem.IsMinimalCosetRep J u)
    (hv : T.coxeterSystem.IsMinimalCosetRep J v) :
    T.closedRichardsonVariety n₀ J u v =
      ⋃ (x : T.WeylGroup) (_ : T.coxeterSystem.IsMinimalCosetRep J x)
        (y : T.WeylGroup) (_ : T.coxeterSystem.IsMinimalCosetRep J y)
        (_ : T.coxeterSystem.BruhatLE u x)
        (_ : T.coxeterSystem.BruhatLE x y)
        (_ : T.coxeterSystem.BruhatLE y v),
        T.openRichardsonCell n₀ J x y := by
  ext q
  simp only [T.mem_closedRichardsonVariety_iff, T.mem_parabolicSchubertVariety_iff,
    T.oppositeParabolicVariety_eq_biUnion hw₀ J u, Set.mem_iUnion, exists_prop,
    hu.minimalCosetRep_eq T.coxeterSystem, hv.minimalCosetRep_eq T.coxeterSystem]
  constructor
  · rintro ⟨⟨y, hy, hyv, hqy⟩, ⟨x, hx, hux, hqx⟩⟩
    have hxy : T.coxeterSystem.BruhatLE x y :=
      (T.openRichardsonCell_nonempty_iff_bruhatLE hw₀ hx hy).mp ⟨q, hqy, hqx⟩
    exact ⟨x, hx, y, hy, hux, hxy, hyv, hqy, hqx⟩
  · rintro ⟨x, hx, y, hy, hux, -, hyv, hqy, hqx⟩
    exact ⟨⟨y, hy, hyv, hqy⟩, ⟨x, hx, hux, hqx⟩⟩

/-- **Non-emptiness of closed parabolic Richardson varieties**: for $u, v \in W^J$,
$R_{u, v}^{P_J}(n_0) \ne \emptyset$ if and only if $u \le v$ in Bruhat order. -/
theorem closedRichardsonVariety_nonempty_iff_bruhatLE {n₀ : T.subgroupN}
    (hw₀ : T.coxeterSystem.IsLongest (QuotientGroup.mk n₀)) {J : Set T.simple}
    {u v : T.WeylGroup} (hu : T.coxeterSystem.IsMinimalCosetRep J u)
    (hv : T.coxeterSystem.IsMinimalCosetRep J v) :
    (T.closedRichardsonVariety n₀ J u v).Nonempty ↔ T.coxeterSystem.BruhatLE u v := by
  constructor
  · rintro ⟨q, hq⟩
    rw [T.closedRichardsonVariety_eq_biUnion_openRichardsonCell hw₀ hu hv] at hq
    simp only [Set.mem_iUnion, exists_prop] at hq
    obtain ⟨x, -, y, -, hux, hxy, hyv, -⟩ := hq
    exact (hux.trans hxy).trans hyv
  · intro huv
    exact ((T.openRichardsonCell_nonempty_iff_bruhatLE hw₀ hu hv).mpr huv).mono
      (T.openRichardsonCell_subset_closedRichardsonVariety hw₀ hu v)

/-- Diagonal Richardson collapse: for $u \in W^J$, $R_{u, u}^{P_J}(n_0) =
\mathring{R}_{u, u}^{P_J}(n_0)$. -/
theorem closedRichardsonVariety_self {n₀ : T.subgroupN}
    (hw₀ : T.coxeterSystem.IsLongest (QuotientGroup.mk n₀)) {J : Set T.simple}
    {u : T.WeylGroup} (hu : T.coxeterSystem.IsMinimalCosetRep J u) :
    T.closedRichardsonVariety n₀ J u u = T.openRichardsonCell n₀ J u u := by
  refine Set.Subset.antisymm (fun q hq ↦ ?_)
    (T.openRichardsonCell_subset_closedRichardsonVariety hw₀ hu u)
  rw [T.closedRichardsonVariety_eq_biUnion_openRichardsonCell hw₀ hu hu] at hq
  simp only [Set.mem_iUnion, exists_prop] at hq
  obtain ⟨x, -, y, -, hux, hxy, hyu, hqxy⟩ := hq
  have hx : x = u := (hxy.trans hyu).antisymm hux
  have hy : y = u := hyu.antisymm (hux.trans hxy)
  rwa [hx, hy] at hqxy

/-- **Interval containment characterization**: for $(u_1, v_1), (u_2, v_2) \in W^J \times W^J$
satisfying $u_1 \le v_1$ (without needing $u_2 \le v_2$), one has
$R_{u_1, v_1}^{P_J}(n_0) \subseteq R_{u_2, v_2}^{P_J}(n_0)$ if and only if $u_2 \le u_1$ and
$v_1 \le v_2$. -/
theorem closedRichardsonVariety_subset_iff {n₀ : T.subgroupN}
    (hw₀ : T.coxeterSystem.IsLongest (QuotientGroup.mk n₀)) {J : Set T.simple}
    {u₁ v₁ u₂ v₂ : T.WeylGroup}
    (hu₁ : T.coxeterSystem.IsMinimalCosetRep J u₁)
    (hv₁ : T.coxeterSystem.IsMinimalCosetRep J v₁)
    (hu₂ : T.coxeterSystem.IsMinimalCosetRep J u₂)
    (hv₂ : T.coxeterSystem.IsMinimalCosetRep J v₂)
    (hle₁ : T.coxeterSystem.BruhatLE u₁ v₁) :
    T.closedRichardsonVariety n₀ J u₁ v₁ ⊆ T.closedRichardsonVariety n₀ J u₂ v₂ ↔
      T.coxeterSystem.BruhatLE u₂ u₁ ∧ T.coxeterSystem.BruhatLE v₁ v₂ := by
  constructor
  · intro hsub
    obtain ⟨p, hp⟩ := (T.openRichardsonCell_nonempty_iff_bruhatLE hw₀ hu₁ hu₁).mpr
      (T.coxeterSystem.bruhatLE_refl u₁)
    have hp_in₁ : p ∈ T.closedRichardsonVariety n₀ J u₁ v₁ := by
      rw [T.closedRichardsonVariety_eq_biUnion_openRichardsonCell hw₀ hu₁ hv₁]
      exact Set.mem_iUnion₂.mpr ⟨u₁, hu₁, Set.mem_iUnion₂.mpr ⟨u₁, hu₁,
        Set.mem_iUnion.mpr ⟨T.coxeterSystem.bruhatLE_refl u₁,
          Set.mem_iUnion.mpr ⟨T.coxeterSystem.bruhatLE_refl u₁,
            Set.mem_iUnion.mpr ⟨hle₁, hp⟩⟩⟩⟩⟩
    have hp_opp₂ : p ∈ T.oppositeParabolicVariety n₀ J u₂ := (hsub hp_in₁).2
    rw [T.oppositeParabolicVariety_eq_biUnion hw₀ J u₂,
      hu₂.minimalCosetRep_eq T.coxeterSystem] at hp_opp₂
    simp only [Set.mem_iUnion, exists_prop] at hp_opp₂
    obtain ⟨z, hz, hu₂z, hpz⟩ := hp_opp₂
    have hzu₁ : z = u₁ := hz.eq_of_inv_mul_mem T.coxeterSystem hu₁
      ((T.oppositeParabolicCell_inter_nonempty_iff n₀ J z u₁).mp ⟨p, hpz, hp.2⟩)
    obtain ⟨q, hq⟩ := (T.openRichardsonCell_nonempty_iff_bruhatLE hw₀ hv₁ hv₁).mpr
      (T.coxeterSystem.bruhatLE_refl v₁)
    have hq_in₁ : q ∈ T.closedRichardsonVariety n₀ J u₁ v₁ := by
      rw [T.closedRichardsonVariety_eq_biUnion_openRichardsonCell hw₀ hu₁ hv₁]
      exact Set.mem_iUnion₂.mpr ⟨v₁, hv₁, Set.mem_iUnion₂.mpr ⟨v₁, hv₁,
        Set.mem_iUnion.mpr ⟨hle₁, Set.mem_iUnion.mpr ⟨T.coxeterSystem.bruhatLE_refl v₁,
          Set.mem_iUnion.mpr ⟨T.coxeterSystem.bruhatLE_refl v₁, hq⟩⟩⟩⟩⟩
    have hq_std₂ : q ∈ T.parabolicSchubertVariety J v₂ := (hsub hq_in₁).1
    obtain ⟨w, hw, hwv₂, hqw⟩ := T.mem_parabolicSchubertVariety_iff.mp hq_std₂
    rw [hv₂.minimalCosetRep_eq T.coxeterSystem] at hwv₂
    have hwv₁ : w = v₁ := hw.eq_of_inv_mul_mem T.coxeterSystem hv₁
      ((T.parabolicSchubertCell_inter_nonempty_iff J w v₁).mp ⟨q, hqw, hq.1⟩)
    exact ⟨hzu₁ ▸ hu₂z, hwv₁ ▸ hwv₂⟩
  · rintro ⟨hu₂₁, hv₁₂⟩ q hq
    rw [T.closedRichardsonVariety_eq_biUnion_openRichardsonCell hw₀ hu₁ hv₁] at hq
    rw [T.closedRichardsonVariety_eq_biUnion_openRichardsonCell hw₀ hu₂ hv₂]
    simp only [Set.mem_iUnion, exists_prop] at hq ⊢
    obtain ⟨x, hx, y, hy, hux, hxy, hyv, hqxy⟩ := hq
    exact ⟨x, hx, y, hy, hu₂₁.trans hux, hxy, hyv.trans hv₁₂, hqxy⟩

end GeneralTitsSystem

/-! ### Concrete `[Nontrivial]` witnesses on $\mathrm{GL}_2(\mathbb{Q})$ -/

section Witnesses

/-- Concrete positive and negative `[Nontrivial]` witnesses on the complete flag quotient
$\mathrm{GL}_2(\mathbb{Q}) / P_\emptyset$ of `TauCeti.glTitsSystem ℚ 1`, exhibiting both a
nonempty open Richardson stratum ($1 \le w_0$) and an empty open Richardson stratum
($\neg(w_0 \le 1)$). -/
theorem gl2RatOpenRichardson_nonempty_and_empty :
    let T := @TauCeti.glTitsSystem ℚ _ TauCeti.nontrivial_rat_units 1
    let n₀ : T.subgroupN := @TauCeti.glTitsSystemSimpleRep ℚ _ TauCeti.nontrivial_rat_units 1 0
    let w₀ : T.WeylGroup := QuotientGroup.mk n₀
    Nontrivial (Matrix.GeneralLinearGroup (Fin 2) ℚ ⧸ T.standardParabolic ∅) ∧
      (T.openRichardsonCell n₀ ∅ 1 w₀).Nonempty ∧
      T.openRichardsonCell n₀ ∅ w₀ 1 = ∅ := by
  have : Nontrivial ℚˣ := TauCeti.nontrivial_rat_units
  let T := TauCeti.glTitsSystem ℚ 1
  let n₀ : T.subgroupN := TauCeti.glTitsSystemSimpleRep ℚ 1 0
  let w₀ : T.WeylGroup := QuotientGroup.mk n₀
  have hw₀ : T.coxeterSystem.IsLongest w₀ := TauCeti.isLongest_gl2RatSimple
  refine ⟨TauCeti.nontrivial_and_schubertColor_gl2Rat.1, ?_, ?_⟩
  · exact (T.openRichardsonCell_empty_nonempty_iff_bruhatLE hw₀ 1 w₀).mpr
      (T.coxeterSystem.one_bruhatLE w₀)
  · rw [Set.eq_empty_iff_forall_notMem]
    intro q hq
    have hle : T.coxeterSystem.BruhatLE w₀ 1 :=
      (T.openRichardsonCell_empty_nonempty_iff_bruhatLE hw₀ w₀ 1).mp ⟨q, hq⟩
    have hw₀_eq : w₀ = 1 := T.coxeterSystem.bruhatLE_one_iff.mp hle
    exact T.simple_ne_one TauCeti.gl2RatSimple.property hw₀_eq

end Witnesses

end TauCeti.TitsSystem
