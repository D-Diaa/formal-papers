module

public import PaperLib.GroupTheory.Coxeter.TitsSystem.TwistedLusztig

/-!
# Chamber Deligne–Lusztig Reduction for Tits Systems

Let $T = (G, B, N, S)$ be a Tits system (`TauCeti.TitsSystem`) with Weyl group $W = N / (B \cap N)$
and chamber space $G / B$, and let $\delta : G \simeq_* G$ stabilize $B$ and $N$ and act on $S$ by
a diagram automorphism $\sigma$. For any $\gamma \in G$, $s \in S$, and $w \in W$, this module
establishes the chamber-level Deligne–Lusztig reduction on twisted Lusztig sets
$X_w^\delta(\gamma)$ (`PaperLib.TitsSystem.lusztigSet`):

1. Left- and right-handed canonical parabolic gates `PaperLib.TitsSystem.dlGateLeft` and
   `PaperLib.TitsSystem.dlGateRight`, with twisted-centralizer equivariance and uniqueness
   characterizations (`PaperLib.TitsSystem.eq_dlGateLeft_iff`,
   `PaperLib.TitsSystem.eq_dlGateRight_iff`).
2. Equal-length reduction (`PaperLib.TitsSystem.dlEqualLengthEquiv`): when
   $\ell(s w \sigma(s)) = \ell(w)$, a $Z_G^\delta(\gamma)$-equivariant bijection
   $X_w^\delta(\gamma) \simeq X_{s w \sigma(s)}^\delta(\gamma)$.
3. Strict-drop reduction (`PaperLib.TitsSystem.dlPieceOne`, `PaperLib.TitsSystem.dlPieceTwo`,
   `PaperLib.TitsSystem.lusztigSet_eq_union_dlPieces`, `PaperLib.TitsSystem.disjoint_dlPieces`,
   `PaperLib.TitsSystem.dlDropPieceOneEquiv`, `PaperLib.TitsSystem.dlDropPieceTwoEquiv`): when
   $\ell(s w \sigma(s)) < \ell(w)$, a $Z_G^\delta(\gamma)$-stable disjoint partition
   $X_w^\delta(\gamma) = X_1 \sqcup X_2$ identifying $X_1$ as a punctured $s$-panel bundle over
   $X_{s w}^\delta(\gamma)$ and $X_2$ as a full $s$-panel bundle over
   $X_{s w \sigma(s)}^\delta(\gamma)$.
4. Concrete `[Nontrivial]` witnesses on $\mathrm{GL}_3(\mathbb{Q})$
   (`PaperLib.dlEqualLengthEquiv_witness_gl3_rat`, `PaperLib.dlDrop_witness_gl3_rat`).

## Main definitions

- `PaperLib.TitsSystem.dlGateLeft`, `PaperLib.TitsSystem.dlGateRight`: left- and right-handed
  parabolic gates for chamber Deligne–Lusztig reduction.
- `PaperLib.TitsSystem.dlEqualLengthEquiv`: equal-length bijection
  $X_w^\delta(\gamma) \simeq X_{s w \sigma(s)}^\delta(\gamma)$.
- `PaperLib.TitsSystem.dlPieceOne`, `PaperLib.TitsSystem.dlPieceTwo`: the open and closed pieces
  $X_1, X_2 \subseteq X_w^\delta(\gamma)$ in the length-drop partition.
- `PaperLib.TitsSystem.dlDropPieceOneEquiv`, `PaperLib.TitsSystem.dlDropPieceTwoEquiv`: fiberwise
  punctured and full $s$-panel bundle identifications on $X_1$ and $X_2$.

## Main results

- `PaperLib.TitsSystem.dlGateLeft_smul`, `PaperLib.TitsSystem.dlGateRight_smul`,
  `PaperLib.TitsSystem.eq_dlGateLeft_iff`,
  `PaperLib.TitsSystem.isPanelAdj_dlGateLeft_and_weylDist_eq_mul`,
  `PaperLib.TitsSystem.existsUnique_panelAdj_weylDist_eq_mul_of_length_lt`,
  `PaperLib.TitsSystem.eq_dlGateRight_iff`, `PaperLib.TitsSystem.isPanelAdj_dlGateRight`,
  `PaperLib.TitsSystem.weylDist_dlGateRight`: uniqueness and equivariance characterizations of
  left and right parabolic gates.
- `PaperLib.TitsSystem.coe_dlEqualLengthEquiv_smul`: twisted centralizer equivariance of the
  equal-length Deligne–Lusztig reduction bijection.
- `PaperLib.TitsSystem.lusztigSet_eq_union_dlPieces`, `PaperLib.TitsSystem.disjoint_dlPieces`,
  `PaperLib.TitsSystem.smul_mem_dlPieceOne`, `PaperLib.TitsSystem.smul_mem_dlPieceTwo`,
  `PaperLib.TitsSystem.coe_dlDropPieceOneEquiv_smul`,
  `PaperLib.TitsSystem.coe_dlDropPieceTwoEquiv_smul`: disjoint $Z_G^\delta(\gamma)$-stable
  partition and equivariant $s$-panel bundle identifications in the strict length-drop case.
- `PaperLib.dlEqualLengthEquiv_witness_gl3_rat`, `PaperLib.dlDrop_witness_gl3_rat`: nontrivial
  equal-length and strict-drop witnesses on $\mathrm{GL}_3(\mathbb{Q})$.

## References

- P. Deligne and G. Lusztig, "Representations of reductive groups over finite fields",
  *Ann. of Math.* (2) **103** (1976), 103–161 (DOI 10.2307/1971021).
- F. Digne and J. Michel, *Representations of Finite Groups of Lie Type*, London Mathematical
  Society Student Texts 21, Cambridge University Press, Cambridge, 1991
  (DOI 10.1017/CBO9781139172417).
- P. Abramenko and K. S. Brown, *Buildings: Theory and Applications*, Graduate Texts in
  Mathematics 248, Springer, New York, 2008 (DOI 10.1007/978-0-387-78835-7).
-/

public section

namespace PaperLib.TitsSystem

open TauCeti

section ChamberDeligneLusztig
variable {G : Type*} [Group G] (T : TitsSystem G)
  (δ : G ≃* G) (hB : T.subgroupB.map δ.toMonoidHom = T.subgroupB)

private lemma isPanelAdj_smul (s : T.simple) (g : G) (c d : G ⧸ T.subgroupB) :
    IsPanelAdj T s (g • c) (g • d) ↔ IsPanelAdj T s c d := by
  rw [isPanelAdj_iff T, isPanelAdj_iff T, weylDist_smul T]

private lemma isMinimalCosetRep_singleton_iff {s : T.simple} {u : T.WeylGroup} :
    T.coxeterSystem.IsMinimalCosetRep ({s} : Set T.simple) u ↔
      T.coxeterSystem.length u < T.coxeterSystem.length (u * T.coxeterSystem.simple s) := by
  rw [T.coxeterSystem.isMinimalCosetRep_iff]
  simp only [Set.mem_singleton_iff, forall_eq, CoxeterSystem.isRightDescent_iff]
  rcases T.coxeterSystem.length_mul_simple u s with h | h <;> constructor <;> intro h' <;> omega

private lemma length_inv_mul_simple {s : T.simple} {w : T.WeylGroup} :
    T.coxeterSystem.length (w⁻¹ * T.coxeterSystem.simple s) =
      T.coxeterSystem.length (T.coxeterSystem.simple s * w) := by
  rw [← T.coxeterSystem.length_inv (T.coxeterSystem.simple s * w), mul_inv_rev,
    T.coxeterSystem.inv_simple]

private lemma length_facts_of_drop {s t : T.simple} {w : T.WeylGroup}
    (hdrop : T.coxeterSystem.length
      (T.coxeterSystem.simple s * w * T.coxeterSystem.simple t) < T.coxeterSystem.length w) :
    T.coxeterSystem.length (T.coxeterSystem.simple s * w) < T.coxeterSystem.length w ∧
    T.coxeterSystem.length (w * T.coxeterSystem.simple t) < T.coxeterSystem.length w ∧
    T.coxeterSystem.length (T.coxeterSystem.simple s * w * T.coxeterSystem.simple t) <
      T.coxeterSystem.length (T.coxeterSystem.simple s * w) := by
  have h1 := T.coxeterSystem.length_simple_mul w s
  have h2 := T.coxeterSystem.length_mul_simple (T.coxeterSystem.simple s * w) t
  have h3 := T.coxeterSystem.length_mul_simple w t
  have h4 := T.coxeterSystem.length_simple_mul (w * T.coxeterSystem.simple t) s
  rw [← mul_assoc] at h4; exact ⟨by omega, by omega, by omega⟩

/-- Left-handed parabolic gate for chamber Deligne–Lusztig reduction. -/
noncomputable def dlGateLeft (γ : G) (s : T.simple) (c : G ⧸ T.subgroupB) : G ⧸ T.subgroupB :=
  chamberGate T {s} (residueProj T {s} c) (γ • chamberAut T δ hB c)

/-- Definitional unfolding of `PaperLib.TitsSystem.dlGateLeft`. -/
theorem dlGateLeft_def (γ : G) (s : T.simple) (c : G ⧸ T.subgroupB) :
    dlGateLeft T δ hB γ s c =
      chamberGate T {s} (residueProj T {s} c) (γ • chamberAut T δ hB c) := (rfl)

/-- `dlGateLeft T δ hB γ s c` lies in the $\{s\}$-residue of $c$. -/
@[simp, grind =]
theorem residueProj_dlGateLeft (γ : G) (s : T.simple) (c : G ⧸ T.subgroupB) :
    residueProj T {s} (dlGateLeft T δ hB γ s c) = residueProj T {s} c :=
  residueProj_chamberGate T {s} (residueProj T {s} c) (γ • chamberAut T δ hB c)

/-- Equivariance of `dlGateLeft T` under `twistedCentralizer δ γ`. -/
@[simp, grind =]
theorem dlGateLeft_smul {γ h : G} (hh : h ∈ twistedCentralizer δ γ) (s : T.simple)
    (c : G ⧸ T.subgroupB) :
    dlGateLeft T δ hB γ s (h • c) = h • dlGateLeft T δ hB γ s c := by
  rw [dlGateLeft_def, dlGateLeft_def, residueProj_smul T, chamberAut_smul T, smul_smul,
    (mem_twistedCentralizer_iff_mul_eq δ γ h).mp hh, ← smul_smul, chamberGate_smul T]

/-- Uniqueness characterization of `dlGateLeft T` when $\ell(s w) < \ell(w)$. -/
theorem eq_dlGateLeft_iff {γ : G} {s : T.simple} {w : T.WeylGroup}
    (hlt : T.coxeterSystem.length (T.coxeterSystem.simple s * w) < T.coxeterSystem.length w)
    {c d : G ⧸ T.subgroupB} (hc : c ∈ lusztigSet T δ hB γ w) :
    d = dlGateLeft T δ hB γ s c ↔ IsPanelAdj T s c d ∧
      weylDist T d (γ • chamberAut T δ hB c) = T.coxeterSystem.simple s * w := by
  rw [dlGateLeft_def, eq_chamberGate_iff T, mem_chamberResidue_iff T,
    isMinimalCosetRep_singleton_iff T]
  have hcw : weylDist T c (γ • chamberAut T δ hB c) = w :=
    (mem_lusztigSet_iff T δ hB γ w c).mp hc
  constructor
  · rintro ⟨hproj, hmin⟩
    have hne : d ≠ c := fun h ↦ by
      rw [h, weylDist_symm T, hcw, length_inv_mul_simple T, T.coxeterSystem.length_inv] at hmin
      exact hlt.not_gt hmin
    have hcd := (isPanelAdj_iff_ne_and_residueProj_eq T).mpr ⟨hne.symm, hproj.symm⟩
    refine ⟨hcd, ?_⟩
    have hmul := weylDist_eq_mul_chamberGate T (J := {s}) (R := residueProj T {s} c)
      (γ • chamberAut T δ hB c) (d := c) ((mem_chamberResidue_iff T).mpr rfl)
    rw [← ((eq_chamberGate_iff T).mpr ⟨(mem_chamberResidue_iff T).mpr hproj,
      (isMinimalCosetRep_singleton_iff T).mpr hmin⟩), weylDist_symm T, hcw,
      (isPanelAdj_iff T).mp hcd.symm, ← T.coxeterSystem_simple] at hmul
    have hstep : (weylDist T (γ • chamberAut T δ hB c) d)⁻¹ =
        (w⁻¹ * T.coxeterSystem.simple s)⁻¹ := congrArg (·⁻¹) <| by
      calc weylDist T (γ • chamberAut T δ hB c) d
          = (weylDist T (γ • chamberAut T δ hB c) d * T.coxeterSystem.simple s) *
              T.coxeterSystem.simple s := by
            rw [mul_assoc, T.coxeterSystem.simple_mul_simple_self, mul_one]
        _ = w⁻¹ * T.coxeterSystem.simple s := by rw [← hmul]
    rw [weylDist_symm T, hstep, mul_inv_rev, T.coxeterSystem.inv_simple, inv_inv]
  · rintro ⟨hcd, hdw⟩
    refine ⟨((residueProj_singleton_eq_iff T s c d).mpr
      (Or.inr ((isPanelAdj_iff T).mp hcd))).symm, ?_⟩
    rw [weylDist_symm T, hdw, mul_inv_rev, T.coxeterSystem.inv_simple,
      T.coxeterSystem.simple_mul_simple_cancel_right, T.coxeterSystem.length_inv,
      length_inv_mul_simple T]
    exact hlt

/-- When $c \in X_w^\delta(\gamma)$ and $\ell(s w) < \ell(w)$, `dlGateLeft T` is $s$-adjacent to
$c$ at Weyl distance $s w$ from $\gamma \cdot \bar{\delta}(c)$. -/
theorem isPanelAdj_dlGateLeft_and_weylDist_eq_mul {γ : G} {s : T.simple} {w : T.WeylGroup}
    (hlt : T.coxeterSystem.length (T.coxeterSystem.simple s * w) < T.coxeterSystem.length w)
    {c : G ⧸ T.subgroupB} (hc : c ∈ lusztigSet T δ hB γ w) :
    IsPanelAdj T s c (dlGateLeft T δ hB γ s c) ∧
      weylDist T (dlGateLeft T δ hB γ s c) (γ • chamberAut T δ hB c) =
        T.coxeterSystem.simple s * w :=
  (eq_dlGateLeft_iff T δ hB hlt hc).mp rfl

/-- Unique $s$-adjacent chamber at Weyl distance $s w$ from $\gamma \cdot \bar{\delta}(c)$ when
$\ell(s w) < \ell(w)$. -/
theorem existsUnique_panelAdj_weylDist_eq_mul_of_length_lt {γ : G} {s : T.simple} {w : T.WeylGroup}
    (hlt : T.coxeterSystem.length (T.coxeterSystem.simple s * w) < T.coxeterSystem.length w)
    {c : G ⧸ T.subgroupB} (hc : c ∈ lusztigSet T δ hB γ w) :
    ∃! d : G ⧸ T.subgroupB,
      IsPanelAdj T s c d ∧
        weylDist T d (γ • chamberAut T δ hB c) = T.coxeterSystem.simple s * w :=
  ⟨dlGateLeft T δ hB γ s c, isPanelAdj_dlGateLeft_and_weylDist_eq_mul T δ hB hlt hc,
    fun _ hd ↦ (eq_dlGateLeft_iff T δ hB hlt hc).mpr hd⟩

/-- Right-handed parabolic gate for chamber Deligne–Lusztig reduction. -/
noncomputable def dlGateRight (γ : G) (t : T.simple) (d : G ⧸ T.subgroupB) : G ⧸ T.subgroupB :=
  (chamberAut T δ hB).symm
    (γ⁻¹ • chamberGate T {t} (residueProj T {t} (γ • chamberAut T δ hB d)) d)

/-- Definitional unfolding of `PaperLib.TitsSystem.dlGateRight`. -/
theorem dlGateRight_def (γ : G) (t : T.simple) (d : G ⧸ T.subgroupB) :
    dlGateRight T δ hB γ t d = (chamberAut T δ hB).symm
      (γ⁻¹ • chamberGate T {t} (residueProj T {t} (γ • chamberAut T δ hB d)) d) := (rfl)

/-- Equivariance of `dlGateRight T` under `twistedCentralizer δ γ`. -/
@[simp, grind =]
theorem dlGateRight_smul {γ h : G} (hh : h ∈ twistedCentralizer δ γ) (t : T.simple)
    (d : G ⧸ T.subgroupB) :
    dlGateRight T δ hB γ t (h • d) = h • dlGateRight T δ hB γ t d := by
  have hh' := (mem_twistedCentralizer_iff_mul_eq δ γ h).mp hh
  have hmul : γ⁻¹ * h = δ h * γ⁻¹ := by
    calc γ⁻¹ * h = γ⁻¹ * (h * γ) * γ⁻¹ := by group
      _ = γ⁻¹ * (γ * δ h) * γ⁻¹ := by rw [hh']
      _ = δ h * γ⁻¹ := by group
  rw [dlGateRight_def, dlGateRight_def, chamberAut_smul T, smul_smul, hh', ← smul_smul,
    residueProj_smul T, chamberGate_smul T, smul_smul, hmul, ← smul_smul, chamberAut_symm_smul T,
    MulEquiv.symm_apply_apply]

/-- The open piece $X_1 \subseteq X_w^\delta(\gamma)$ where `dlGateLeft T` lands in
$X_{s w}^\delta(\gamma)$. -/
noncomputable def dlPieceOne (γ : G) (s : T.simple) (w : T.WeylGroup) : Set (G ⧸ T.subgroupB) :=
  {c ∈ lusztigSet T δ hB γ w |
    dlGateLeft T δ hB γ s c ∈ lusztigSet T δ hB γ (T.coxeterSystem.simple s * w)}

/-- The closed piece $X_2 \subseteq X_w^\delta(\gamma)$ where `dlGateLeft T` lands in
$X_{s w \sigma(s)}^\delta(\gamma)$. -/
noncomputable def dlPieceTwo (σ : Equiv.Perm T.simple) (γ : G) (s : T.simple) (w : T.WeylGroup) :
    Set (G ⧸ T.subgroupB) :=
  {c ∈ lusztigSet T δ hB γ w |
    dlGateLeft T δ hB γ s c ∈
      lusztigSet T δ hB γ (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s))}

/-- Definitional unfolding of `PaperLib.TitsSystem.dlPieceOne`. -/
theorem dlPieceOne_def (γ : G) (s : T.simple) (w : T.WeylGroup) :
    dlPieceOne T δ hB γ s w = {c ∈ lusztigSet T δ hB γ w |
      dlGateLeft T δ hB γ s c ∈ lusztigSet T δ hB γ (T.coxeterSystem.simple s * w)} := (rfl)

/-- Definitional unfolding of `PaperLib.TitsSystem.dlPieceTwo`. -/
theorem dlPieceTwo_def (σ : Equiv.Perm T.simple) (γ : G) (s : T.simple) (w : T.WeylGroup) :
    dlPieceTwo T δ hB σ γ s w = {c ∈ lusztigSet T δ hB γ w |
      dlGateLeft T δ hB γ s c ∈
        lusztigSet T δ hB γ (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s))} := (rfl)

/-- Membership criterion for `dlPieceOne T`. -/
@[simp, grind =]
theorem mem_dlPieceOne_iff (γ : G) (s : T.simple) (w : T.WeylGroup) (c : G ⧸ T.subgroupB) :
    c ∈ dlPieceOne T δ hB γ s w ↔ c ∈ lusztigSet T δ hB γ w ∧
      dlGateLeft T δ hB γ s c ∈ lusztigSet T δ hB γ (T.coxeterSystem.simple s * w) := Iff.rfl

/-- Membership criterion for `dlPieceTwo T`. -/
@[simp, grind =]
theorem mem_dlPieceTwo_iff (σ : Equiv.Perm T.simple) (γ : G) (s : T.simple) (w : T.WeylGroup)
    (c : G ⧸ T.subgroupB) :
    c ∈ dlPieceTwo T δ hB σ γ s w ↔ c ∈ lusztigSet T δ hB γ w ∧ dlGateLeft T δ hB γ s c ∈
      lusztigSet T δ hB γ (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) :=
  Iff.rfl

/-- Left multiplication by `twistedCentralizer δ γ` preserves `dlPieceOne T`. -/
theorem smul_mem_dlPieceOne {γ h : G} (hh : h ∈ twistedCentralizer δ γ) (s : T.simple)
    (w : T.WeylGroup) {c : G ⧸ T.subgroupB} (hc : c ∈ dlPieceOne T δ hB γ s w) :
    h • c ∈ dlPieceOne T δ hB γ s w :=
  ⟨smul_mem_lusztigSet T δ hB w hh hc.1, by
    rw [dlGateLeft_smul T δ hB hh]
    exact smul_mem_lusztigSet T δ hB (T.coxeterSystem.simple s * w) hh hc.2⟩

/-- Left multiplication by `twistedCentralizer δ γ` preserves `dlPieceTwo T`. -/
theorem smul_mem_dlPieceTwo (σ : Equiv.Perm T.simple) {γ h : G}
    (hh : h ∈ twistedCentralizer δ γ) (s : T.simple) (w : T.WeylGroup) {c : G ⧸ T.subgroupB}
    (hc : c ∈ dlPieceTwo T δ hB σ γ s w) :
    h • c ∈ dlPieceTwo T δ hB σ γ s w :=
  ⟨smul_mem_lusztigSet T δ hB w hh hc.1, by
    rw [dlGateLeft_smul T δ hB hh]
    exact smul_mem_lusztigSet T δ hB
      (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) hh hc.2⟩

/-- Disjointness of $X_1$ and $X_2$ in $X_w^\delta(\gamma)$. -/
theorem disjoint_dlPieces (σ : Equiv.Perm T.simple) (γ : G) (s : T.simple) (w : T.WeylGroup) :
    Disjoint (dlPieceOne T δ hB γ s w) (dlPieceTwo T δ hB σ γ s w) := by
  refine Set.disjoint_left.mpr fun c hc₁ hc₂ ↦ ?_
  have hne : T.coxeterSystem.simple s * w ≠
      T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s) := fun heq ↦
    T.simple_ne_one (T.coxeterSystem_simple (σ s) ▸ (σ s).2)
      (mul_left_cancel (heq.symm.trans (mul_one _).symm))
  exact Set.disjoint_left.mp (disjoint_lusztigSet_of_ne T δ hB γ hne) hc₁.2 hc₂.2

section WithDiagram
variable (hN : T.subgroupN.map δ.toMonoidHom = T.subgroupN) (σ : Equiv.Perm T.simple)
  (hσ : ∀ s : T.simple,
    weylAut T δ hB hN (T.coxeterSystem.simple s) = T.coxeterSystem.simple (σ s))

include hσ in
/-- Uniqueness characterization of `dlGateRight T` when $\ell(w' \sigma(s)) < \ell(w')$. -/
theorem eq_dlGateRight_iff {γ : G} {s : T.simple} {w' : T.WeylGroup}
    (hlt : T.coxeterSystem.length (w' * T.coxeterSystem.simple (σ s)) < T.coxeterSystem.length w')
    {d c : G ⧸ T.subgroupB} (hd : d ∈ lusztigSet T δ hB γ w') :
    c = dlGateRight T δ hB γ (σ s) d ↔ IsPanelAdj T s c d ∧
      weylDist T d (γ • chamberAut T δ hB c) = w' * T.coxeterSystem.simple (σ s) := by
  have hequiv : c = dlGateRight T δ hB γ (σ s) d ↔
      γ • chamberAut T δ hB c =
        chamberGate T {σ s} (residueProj T {σ s} (γ • chamberAut T δ hB d)) d := by
    rw [dlGateRight_def]
    exact ⟨fun h ↦ by subst h; simp only [Equiv.apply_symm_apply, smul_inv_smul],
      fun h ↦ by apply (chamberAut T δ hB).injective; rw [Equiv.apply_symm_apply]
                 exact eq_inv_smul_iff.mpr h⟩
  rw [hequiv, eq_chamberGate_iff T, mem_chamberResidue_iff T, isMinimalCosetRep_singleton_iff T]
  have hdw' : weylDist T d (γ • chamberAut T δ hB d) = w' :=
    (mem_lusztigSet_iff T δ hB γ w' d).mp hd
  constructor
  · rintro ⟨hproj, hmin⟩
    have hne : γ • chamberAut T δ hB c ≠ γ • chamberAut T δ hB d := fun heq ↦ by
      rw [heq, hdw'] at hmin; exact hlt.not_gt hmin
    have hfc := (isPanelAdj_iff_ne_and_residueProj_eq T).mpr ⟨hne, hproj⟩
    have hcd := (isPanelAdj_chamberAut_iff T δ hB hN σ hσ s c d).mpr
      ((isPanelAdj_smul T (σ s) γ _ _).mp hfc)
    refine ⟨hcd, ?_⟩
    have hmul := weylDist_eq_mul_chamberGate T (J := {σ s})
      (R := residueProj T {σ s} (γ • chamberAut T δ hB d)) d
      (d := γ • chamberAut T δ hB d) ((mem_chamberResidue_iff T).mpr rfl)
    rw [← ((eq_chamberGate_iff T).mpr ⟨(mem_chamberResidue_iff T).mpr hproj,
      (isMinimalCosetRep_singleton_iff T).mpr hmin⟩), hdw', (isPanelAdj_iff T).mp hfc,
      ← T.coxeterSystem_simple] at hmul
    calc weylDist T d (γ • chamberAut T δ hB c)
        = (weylDist T d (γ • chamberAut T δ hB c) * T.coxeterSystem.simple (σ s)) *
            T.coxeterSystem.simple (σ s) := by
          rw [mul_assoc, T.coxeterSystem.simple_mul_simple_self, mul_one]
      _ = w' * T.coxeterSystem.simple (σ s) := by rw [← hmul]
  · rintro ⟨hcd, hdc⟩
    have hfc := (isPanelAdj_smul T (σ s) γ _ _).mpr
      ((isPanelAdj_chamberAut_iff T δ hB hN σ hσ s c d).mp hcd)
    refine ⟨(residueProj_singleton_eq_iff T (σ s) _ _).mpr
      (Or.inr ((isPanelAdj_iff T).mp hfc)), ?_⟩
    rw [hdc, T.coxeterSystem.simple_mul_simple_cancel_right]; exact hlt

include hσ in
/-- `dlGateRight T δ hB γ (σ s) d` is $s$-adjacent to $d$ when $\ell(w' \sigma(s)) < \ell(w')$. -/
theorem isPanelAdj_dlGateRight {γ : G} {s : T.simple} {w' : T.WeylGroup}
    (hlt : T.coxeterSystem.length (w' * T.coxeterSystem.simple (σ s)) < T.coxeterSystem.length w')
    {d : G ⧸ T.subgroupB} (hd : d ∈ lusztigSet T δ hB γ w') :
    IsPanelAdj T s (dlGateRight T δ hB γ (σ s) d) d :=
  ((eq_dlGateRight_iff T δ hB hN σ hσ hlt hd).mp rfl).1

include hσ in
/-- Weyl distance characterization of `dlGateRight T` when $\ell(w' \sigma(s)) < \ell(w')$. -/
theorem weylDist_dlGateRight {γ : G} {s : T.simple} {w' : T.WeylGroup}
    (hlt : T.coxeterSystem.length (w' * T.coxeterSystem.simple (σ s)) < T.coxeterSystem.length w')
    {d : G ⧸ T.subgroupB} (hd : d ∈ lusztigSet T δ hB γ w') :
    weylDist T d (γ • chamberAut T δ hB (dlGateRight T δ hB γ (σ s) d)) =
      w' * T.coxeterSystem.simple (σ s) :=
  ((eq_dlGateRight_iff T δ hB hN σ hσ hlt hd).mp rfl).2

include hσ in
private lemma dlLeftDrop_toFun_mem {γ : G} {s : T.simple} {w : T.WeylGroup}
    (hsw : T.coxeterSystem.length (T.coxeterSystem.simple s * w) < T.coxeterSystem.length w)
    (heq : T.coxeterSystem.length (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) =
      T.coxeterSystem.length w)
    {c : G ⧸ T.subgroupB} (hc : c ∈ lusztigSet T δ hB γ w) :
    dlGateLeft T δ hB γ s c ∈
      lusztigSet T δ hB γ (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) := by
  obtain ⟨hcd, hdw⟩ := isPanelAdj_dlGateLeft_and_weylDist_eq_mul T δ hB hsw hc
  have hfd := (isPanelAdj_smul T (σ s) γ _ _).mpr
    ((isPanelAdj_chamberAut_iff T δ hB hN σ hσ s _ _).mp hcd.symm)
  have hfc : weylDist T (γ • chamberAut T δ hB c) (dlGateLeft T δ hB γ s c) =
      (T.coxeterSystem.simple s * w)⁻¹ := by rw [weylDist_symm T, hdw]
  have hlt' : T.coxeterSystem.length ((T.coxeterSystem.simple s * w)⁻¹) <
      T.coxeterSystem.length ((σ s : T.WeylGroup) * (T.coxeterSystem.simple s * w)⁻¹) := by
    rw [← T.coxeterSystem_simple (σ s), T.coxeterSystem.length_inv,
      ← T.coxeterSystem.length_inv (T.coxeterSystem.simple (σ s) * _), mul_inv_rev, inv_inv,
      T.coxeterSystem.inv_simple, heq]; exact hsw
  rw [mem_lusztigSet_iff T, weylDist_symm T, hfd.weylDist_eq_mul_of_length_lt hfc hlt',
    ← T.coxeterSystem_simple (σ s), mul_inv_rev, T.coxeterSystem.inv_simple, inv_inv]

include hσ in
private lemma dlLeftDrop_invFun_mem {γ : G} {s : T.simple} {w : T.WeylGroup}
    (hsw : T.coxeterSystem.length (T.coxeterSystem.simple s * w) < T.coxeterSystem.length w)
    (heq : T.coxeterSystem.length (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) =
      T.coxeterSystem.length w)
    {d : G ⧸ T.subgroupB}
    (hd : d ∈ lusztigSet T δ hB γ (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s))) :
    dlGateRight T δ hB γ (σ s) d ∈ lusztigSet T δ hB γ w ∧
      IsPanelAdj T s (dlGateRight T δ hB γ (σ s) d) d ∧
      weylDist T d (γ • chamberAut T δ hB (dlGateRight T δ hB γ (σ s) d)) =
        T.coxeterSystem.simple s * w := by
  have hlt_r : T.coxeterSystem.length (T.coxeterSystem.simple s * w *
        T.coxeterSystem.simple (σ s) * T.coxeterSystem.simple (σ s)) <
      T.coxeterSystem.length (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) := by
    rw [mul_assoc, T.coxeterSystem.simple_mul_simple_self, mul_one, heq]; exact hsw
  have hcd := isPanelAdj_dlGateRight T δ hB hN σ hσ hlt_r hd
  have hdw := weylDist_dlGateRight T δ hB hN σ hσ hlt_r hd
  rw [mul_assoc, T.coxeterSystem.simple_mul_simple_self, mul_one] at hdw
  have hlt_l : T.coxeterSystem.length (T.coxeterSystem.simple s * w) <
      T.coxeterSystem.length ((s : T.WeylGroup) * (T.coxeterSystem.simple s * w)) := by
    rw [← T.coxeterSystem_simple s, T.coxeterSystem.simple_mul_simple_cancel_left]; exact hsw
  have hdist := hcd.weylDist_eq_mul_of_length_lt hdw hlt_l
  rw [← T.coxeterSystem_simple s, T.coxeterSystem.simple_mul_simple_cancel_left] at hdist
  exact ⟨(mem_lusztigSet_iff T δ hB γ w _).mpr hdist, hcd, hdw⟩

include hσ in
private noncomputable def dlLeftDropEquiv (γ : G) (s : T.simple) (w : T.WeylGroup)
    (hsw : T.coxeterSystem.length (T.coxeterSystem.simple s * w) < T.coxeterSystem.length w)
    (heq : T.coxeterSystem.length (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) =
      T.coxeterSystem.length w) :
    lusztigSet T δ hB γ w ≃
      lusztigSet T δ hB γ (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) where
  toFun c := ⟨dlGateLeft T δ hB γ s c.1, dlLeftDrop_toFun_mem T δ hB hN σ hσ hsw heq c.2⟩
  invFun d := ⟨dlGateRight T δ hB γ (σ s) d.1,
    (dlLeftDrop_invFun_mem T δ hB hN σ hσ hsw heq d.2).1⟩
  left_inv c := Subtype.ext <| by
    have hlt_r : T.coxeterSystem.length (T.coxeterSystem.simple s * w *
          T.coxeterSystem.simple (σ s) * T.coxeterSystem.simple (σ s)) <
        T.coxeterSystem.length (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) := by
      rw [mul_assoc, T.coxeterSystem.simple_mul_simple_self, mul_one, heq]; exact hsw
    obtain ⟨hcd, hdw⟩ := isPanelAdj_dlGateLeft_and_weylDist_eq_mul T δ hB hsw c.2
    have hgate_mem := dlLeftDrop_toFun_mem T δ hB hN σ hσ hsw heq c.2
    exact ((eq_dlGateRight_iff T δ hB hN σ hσ hlt_r hgate_mem).mpr ⟨hcd, by
      rw [mul_assoc, T.coxeterSystem.simple_mul_simple_self, mul_one]; exact hdw⟩).symm
  right_inv d := Subtype.ext <| by
    obtain ⟨hc_mem, hcd, hdw⟩ := dlLeftDrop_invFun_mem T δ hB hN σ hσ hsw heq d.2
    exact ((eq_dlGateLeft_iff T δ hB hsw hc_mem).mpr ⟨hcd, hdw⟩).symm

include hσ in
/-- **Chamber Deligne–Lusztig reduction (Case 1: equal length)**: when
$\ell(s w \sigma(s)) = \ell(w)$, $X_w^\delta(\gamma) \simeq X_{s w \sigma(s)}^\delta(\gamma)$. -/
noncomputable def dlEqualLengthEquiv (γ : G) (s : T.simple) (w : T.WeylGroup)
    (heq : T.coxeterSystem.length (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) =
      T.coxeterSystem.length w) :
    lusztigSet T δ hB γ w ≃
      lusztigSet T δ hB γ (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) :=
  if hsw : T.coxeterSystem.length (T.coxeterSystem.simple s * w) < T.coxeterSystem.length w then
    dlLeftDropEquiv T δ hB hN σ hσ γ s w hsw heq
  else if hwσ : T.coxeterSystem.length (w * T.coxeterSystem.simple (σ s)) <
      T.coxeterSystem.length w then
    have hback : T.coxeterSystem.simple s *
        (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) *
        T.coxeterSystem.simple (σ s) = w := by
      rw [show T.coxeterSystem.simple s *
          (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) *
          T.coxeterSystem.simple (σ s) =
          (T.coxeterSystem.simple s * T.coxeterSystem.simple s) * w *
          (T.coxeterSystem.simple (σ s) * T.coxeterSystem.simple (σ s)) by group,
        T.coxeterSystem.simple_mul_simple_self, T.coxeterSystem.simple_mul_simple_self,
        one_mul, mul_one]
    have hsw' : T.coxeterSystem.length
        (T.coxeterSystem.simple s * (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s))) <
        T.coxeterSystem.length (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) := by
      rw [← mul_assoc, ← mul_assoc, T.coxeterSystem.simple_mul_simple_self, one_mul, heq]
      exact hwσ
    (Equiv.subtypeEquivRight fun _ ↦ by rw [hback]).trans
      (dlLeftDropEquiv T δ hB hN σ hσ γ s _ hsw' (by rw [hback, heq])).symm
  else
    have hlen_l : T.coxeterSystem.length (T.coxeterSystem.simple s * w) =
        T.coxeterSystem.length w + 1 := by
      rcases T.coxeterSystem.length_simple_mul w s with h | h <;> [exact h; omega]
    have hlen_r : T.coxeterSystem.length (w * T.coxeterSystem.simple (σ s)) =
        T.coxeterSystem.length w + 1 := by
      rcases T.coxeterSystem.length_mul_simple w (σ s) with h | h <;> [exact h; omega]
    have hid : T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s) = w := by
      rw [T.coxeterSystem.simple_mul_eq_mul_simple_of_length_eq heq (hlen_l.trans hlen_r.symm),
        mul_assoc, T.coxeterSystem.simple_mul_simple_self, mul_one]
    Equiv.subtypeEquivRight fun _ ↦ by rw [hid]

include hσ in
/-- Equivariance of `dlEqualLengthEquiv T` under `twistedCentralizer δ γ`. -/
theorem coe_dlEqualLengthEquiv_smul (γ : G) (s : T.simple) (w : T.WeylGroup)
    (heq : T.coxeterSystem.length (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) =
      T.coxeterSystem.length w)
    {h : G} (hh : h ∈ twistedCentralizer δ γ) (c : lusztigSet T δ hB γ w) :
    (dlEqualLengthEquiv T δ hB hN σ hσ γ s w heq
        ⟨h • (c : G ⧸ T.subgroupB), smul_mem_lusztigSet T δ hB w hh c.2⟩ : G ⧸ T.subgroupB) =
      h • (dlEqualLengthEquiv T δ hB hN σ hσ γ s w heq c : G ⧸ T.subgroupB) := by
  by_cases hsw : T.coxeterSystem.length (T.coxeterSystem.simple s * w) < T.coxeterSystem.length w
  · simp only [dlEqualLengthEquiv, hsw, ↓reduceDIte]; exact dlGateLeft_smul T δ hB hh s c.1
  · by_cases hwσ : T.coxeterSystem.length (w * T.coxeterSystem.simple (σ s)) <
        T.coxeterSystem.length w
    · simp only [dlEqualLengthEquiv, hsw, hwσ, ↓reduceDIte, Equiv.trans_apply, dlLeftDropEquiv]
      exact dlGateRight_smul T δ hB hh (σ s) c.1
    · simp only [dlEqualLengthEquiv, hsw, hwσ, ↓reduceDIte, Equiv.subtypeEquivRight_apply_coe]

include hσ in
/-- **Partition of $X_w^\delta(\gamma)$ in Case 2**: when $\ell(s w \sigma(s)) < \ell(w)$,
$X_w^\delta(\gamma) = X_1 \cup X_2$. -/
theorem lusztigSet_eq_union_dlPieces (γ : G) (s : T.simple) (w : T.WeylGroup)
    (hdrop : T.coxeterSystem.length
      (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) < T.coxeterSystem.length w) :
    lusztigSet T δ hB γ w = dlPieceOne T δ hB γ s w ∪ dlPieceTwo T δ hB σ γ s w := by
  obtain ⟨hsw, -, hswσ⟩ := length_facts_of_drop T hdrop
  ext c; refine ⟨fun hc ↦ ?_, fun hc ↦ hc.elim And.left And.left⟩
  obtain ⟨hcd, hdw⟩ := isPanelAdj_dlGateLeft_and_weylDist_eq_mul T δ hB hsw hc
  have hfd := (isPanelAdj_smul T (σ s) γ _ _).mpr
    ((isPanelAdj_chamberAut_iff T δ hB hN σ hσ s _ _).mp hcd.symm)
  have hfc : weylDist T (γ • chamberAut T δ hB c) (dlGateLeft T δ hB γ s c) =
      (T.coxeterSystem.simple s * w)⁻¹ := by rw [weylDist_symm T, hdw]
  have hlt' : T.coxeterSystem.length ((σ s : T.WeylGroup) * (T.coxeterSystem.simple s * w)⁻¹) <
      T.coxeterSystem.length ((T.coxeterSystem.simple s * w)⁻¹) := by
    rw [← T.coxeterSystem_simple (σ s), T.coxeterSystem.length_inv,
      ← T.coxeterSystem.length_inv (T.coxeterSystem.simple (σ s) * _), mul_inv_rev, inv_inv,
      T.coxeterSystem.inv_simple]; exact hswσ
  rcases hfd.weylDist_eq_mul_or_eq_of_length_lt hfc hlt' with h | h
  · right; exact ⟨hc, by rw [mem_lusztigSet_iff T, weylDist_symm T, h,
      ← T.coxeterSystem_simple (σ s), mul_inv_rev, T.coxeterSystem.inv_simple, inv_inv]⟩
  · left; exact ⟨hc, by rw [mem_lusztigSet_iff T, weylDist_symm T, h, inv_inv]⟩

private lemma dlDrop_inv_aux {γ : G} {s : T.simple} {w : T.WeylGroup}
    (hsw : T.coxeterSystem.length (T.coxeterSystem.simple s * w) < T.coxeterSystem.length w)
    {d c : G ⧸ T.subgroupB} (hcd : IsPanelAdj T s c d)
    (hdw : weylDist T d (γ • chamberAut T δ hB c) = T.coxeterSystem.simple s * w) :
    c ∈ lusztigSet T δ hB γ w ∧ dlGateLeft T δ hB γ s c = d := by
  have hlt_l : T.coxeterSystem.length (T.coxeterSystem.simple s * w) <
      T.coxeterSystem.length ((s : T.WeylGroup) * (T.coxeterSystem.simple s * w)) := by
    rw [← T.coxeterSystem_simple s, T.coxeterSystem.simple_mul_simple_cancel_left]; exact hsw
  have hcw : c ∈ lusztigSet T δ hB γ w := by
    have hdist := hcd.weylDist_eq_mul_of_length_lt hdw hlt_l
    rw [← T.coxeterSystem_simple s, T.coxeterSystem.simple_mul_simple_cancel_left] at hdist
    exact (mem_lusztigSet_iff T δ hB γ w c).mpr hdist
  exact ⟨hcw, ((eq_dlGateLeft_iff T δ hB hsw hcw).mpr ⟨hcd, hdw⟩).symm⟩

include hσ in
private lemma dlDropPieceOne_inv_aux {γ : G} {s : T.simple} {w : T.WeylGroup}
    (hdrop : T.coxeterSystem.length
      (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) < T.coxeterSystem.length w)
    {d : G ⧸ T.subgroupB} (hd : d ∈ lusztigSet T δ hB γ (T.coxeterSystem.simple s * w))
    {c : G ⧸ T.subgroupB} (hcd : IsPanelAdj T s c d)
    (hcne : c ≠ dlGateRight T δ hB γ (σ s) d) :
    c ∈ lusztigSet T δ hB γ w ∧ dlGateLeft T δ hB γ s c = d := by
  obtain ⟨hsw, -, hswσ⟩ := length_facts_of_drop T hdrop
  have hfc := (isPanelAdj_smul T (σ s) γ _ _).mpr
    ((isPanelAdj_chamberAut_iff T δ hB hN σ hσ s _ _).mp hcd)
  have hfd : weylDist T (γ • chamberAut T δ hB d) d = (T.coxeterSystem.simple s * w)⁻¹ := by
    rw [weylDist_symm T]; exact congrArg (·⁻¹) ((mem_lusztigSet_iff T δ hB γ _ d).mp hd)
  have hlt' : T.coxeterSystem.length ((σ s : T.WeylGroup) * (T.coxeterSystem.simple s * w)⁻¹) <
      T.coxeterSystem.length ((T.coxeterSystem.simple s * w)⁻¹) := by
    rw [← T.coxeterSystem_simple (σ s), T.coxeterSystem.length_inv,
      ← T.coxeterSystem.length_inv (T.coxeterSystem.simple (σ s) * _), mul_inv_rev, inv_inv,
      T.coxeterSystem.inv_simple]; exact hswσ
  have hdw : weylDist T d (γ • chamberAut T δ hB c) = T.coxeterSystem.simple s * w := by
    rcases hfc.weylDist_eq_mul_or_eq_of_length_lt hfd hlt' with h | h
    · exfalso; exact hcne ((eq_dlGateRight_iff T δ hB hN σ hσ hswσ hd).mpr ⟨hcd, by
        rw [weylDist_symm T, h, ← T.coxeterSystem_simple (σ s), mul_inv_rev,
          T.coxeterSystem.inv_simple, inv_inv]⟩)
    · rw [weylDist_symm T, h, inv_inv]
  exact dlDrop_inv_aux T δ hB hsw hcd hdw

private lemma sigma_ext_of_coe_eq {α : Type*} {p : α → Prop} {q : α → α → Prop}
    {u v : Σ d : {d : α // p d}, {c : α // q c d.1}} (h1 : u.1.1 = v.1.1) (h2 : u.2.1 = v.2.1) :
    u = v := by
  rcases u with ⟨⟨d₁, hd₁⟩, ⟨c₁, hc₁⟩⟩; rcases v with ⟨⟨d₂, hd₂⟩, ⟨c₂, hc₂⟩⟩
  dsimp only at h1 h2; subst h1 h2; rfl

include hσ in
/-- **Chamber Deligne–Lusztig reduction (Case 2, open piece $X_1$)**: fiberwise $s$-punctured
panel bundle identification over $X_{s w}^\delta(\gamma)$. -/
noncomputable def dlDropPieceOneEquiv (γ : G) (s : T.simple) (w : T.WeylGroup)
    (hdrop : T.coxeterSystem.length
      (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) < T.coxeterSystem.length w) :
    dlPieceOne T δ hB γ s w ≃
      Σ d : lusztigSet T δ hB γ (T.coxeterSystem.simple s * w),
        {c : G ⧸ T.subgroupB // IsPanelAdj T s c d.1 ∧ c ≠ dlGateRight T δ hB γ (σ s) d.1} where
  toFun c :=
    ⟨⟨dlGateLeft T δ hB γ s c.1, c.2.2⟩, ⟨c.1, by
      obtain ⟨hsw, -, hswσ⟩ := length_facts_of_drop T hdrop
      obtain ⟨hcd, hdw⟩ := isPanelAdj_dlGateLeft_and_weylDist_eq_mul T δ hB hsw c.2.1
      refine ⟨hcd, fun heq ↦ ?_⟩
      have hdw' := weylDist_dlGateRight T δ hB hN σ hσ hswσ c.2.2
      rw [← heq, hdw] at hdw'
      have hlen := congrArg T.coxeterSystem.length hdw'
      omega⟩⟩
  invFun p :=
    have haux := dlDropPieceOne_inv_aux T δ hB hN σ hσ hdrop p.1.2 p.2.2.1 p.2.2.2
    ⟨p.2.1, haux.1, by rw [haux.2]; exact p.1.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := sigma_ext_of_coe_eq
    (p := (· ∈ lusztigSet T δ hB γ (T.coxeterSystem.simple s * w)))
    (q := fun c d ↦ IsPanelAdj T s c d ∧ c ≠ dlGateRight T δ hB γ (σ s) d)
    (dlDropPieceOne_inv_aux T δ hB hN σ hσ hdrop p.1.2 p.2.2.1 p.2.2.2).2 rfl

include hσ in
/-- Base projection of `dlDropPieceOneEquiv T` is `dlGateLeft T δ hB γ s`. -/
@[simp, grind =]
theorem coe_fst_dlDropPieceOneEquiv_apply (γ : G) (s : T.simple) (w : T.WeylGroup)
    (hdrop : T.coxeterSystem.length
      (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) < T.coxeterSystem.length w)
    (c : dlPieceOne T δ hB γ s w) :
    ((dlDropPieceOneEquiv T δ hB hN σ hσ γ s w hdrop c).1 : G ⧸ T.subgroupB) =
      dlGateLeft T δ hB γ s c.1 := (rfl)

include hσ in
/-- Fiber coordinate of `dlDropPieceOneEquiv T` recovers $c$. -/
@[simp, grind =]
theorem coe_snd_dlDropPieceOneEquiv_apply (γ : G) (s : T.simple) (w : T.WeylGroup)
    (hdrop : T.coxeterSystem.length
      (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) < T.coxeterSystem.length w)
    (c : dlPieceOne T δ hB γ s w) :
    ((dlDropPieceOneEquiv T δ hB hN σ hσ γ s w hdrop c).2 : G ⧸ T.subgroupB) = c.1 := (rfl)

include hσ in
/-- Equivariance of `dlDropPieceOneEquiv T` under `twistedCentralizer δ γ`. -/
theorem coe_dlDropPieceOneEquiv_smul (γ : G) (s : T.simple) (w : T.WeylGroup)
    (hdrop : T.coxeterSystem.length
      (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) < T.coxeterSystem.length w)
    {h : G} (hh : h ∈ twistedCentralizer δ γ) (c : dlPieceOne T δ hB γ s w) :
    ((dlDropPieceOneEquiv T δ hB hN σ hσ γ s w hdrop
        ⟨h • c.1, smul_mem_dlPieceOne T δ hB hh s w c.2⟩).1 : G ⧸ T.subgroupB) =
      h • ((dlDropPieceOneEquiv T δ hB hN σ hσ γ s w hdrop c).1 : G ⧸ T.subgroupB) ∧
    ((dlDropPieceOneEquiv T δ hB hN σ hσ γ s w hdrop
        ⟨h • c.1, smul_mem_dlPieceOne T δ hB hh s w c.2⟩).2 : G ⧸ T.subgroupB) =
      h • ((dlDropPieceOneEquiv T δ hB hN σ hσ γ s w hdrop c).2 : G ⧸ T.subgroupB) :=
  ⟨dlGateLeft_smul T δ hB hh s c.1, rfl⟩

include hσ in
private lemma dlDropPieceTwo_inv_aux {γ : G} {s : T.simple} {w : T.WeylGroup}
    (hdrop : T.coxeterSystem.length
      (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) < T.coxeterSystem.length w)
    {d : G ⧸ T.subgroupB}
    (hd : d ∈ lusztigSet T δ hB γ (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)))
    {c : G ⧸ T.subgroupB} (hcd : IsPanelAdj T s c d) :
    c ∈ lusztigSet T δ hB γ w ∧ dlGateLeft T δ hB γ s c = d := by
  obtain ⟨hsw, -, hswσ⟩ := length_facts_of_drop T hdrop
  have hfc := (isPanelAdj_smul T (σ s) γ _ _).mpr
    ((isPanelAdj_chamberAut_iff T δ hB hN σ hσ s _ _).mp hcd)
  have hfd : weylDist T (γ • chamberAut T δ hB d) d =
      (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s))⁻¹ := by
    rw [weylDist_symm T]; exact congrArg (·⁻¹) ((mem_lusztigSet_iff T δ hB γ _ d).mp hd)
  have hcancel : T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s) *
      T.coxeterSystem.simple (σ s) = T.coxeterSystem.simple s * w := by
    rw [mul_assoc, T.coxeterSystem.simple_mul_simple_self, mul_one]
  have hlt' : T.coxeterSystem.length
      ((T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s))⁻¹) <
      T.coxeterSystem.length ((σ s : T.WeylGroup) *
        (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s))⁻¹) := by
    rw [← T.coxeterSystem_simple (σ s), T.coxeterSystem.length_inv,
      ← T.coxeterSystem.length_inv (T.coxeterSystem.simple (σ s) * _), mul_inv_rev, inv_inv,
      T.coxeterSystem.inv_simple, hcancel]; exact hswσ
  have hdw : weylDist T d (γ • chamberAut T δ hB c) = T.coxeterSystem.simple s * w := by
    rw [weylDist_symm T, hfc.weylDist_eq_mul_of_length_lt hfd hlt', ← T.coxeterSystem_simple (σ s),
      mul_inv_rev, inv_inv, T.coxeterSystem.inv_simple, hcancel]
  exact dlDrop_inv_aux T δ hB hsw hcd hdw

include hσ in
/-- **Chamber Deligne–Lusztig reduction (Case 2, closed piece $X_2$)**: full fiberwise $s$-panel
bundle identification over $X_{s w \sigma(s)}^\delta(\gamma)$. -/
noncomputable def dlDropPieceTwoEquiv (γ : G) (s : T.simple) (w : T.WeylGroup)
    (hdrop : T.coxeterSystem.length
      (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) < T.coxeterSystem.length w) :
    dlPieceTwo T δ hB σ γ s w ≃
      Σ d : lusztigSet T δ hB γ (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)),
        {c : G ⧸ T.subgroupB // IsPanelAdj T s c d.1} where
  toFun c :=
    ⟨⟨dlGateLeft T δ hB γ s c.1, c.2.2⟩,
      ⟨c.1, (isPanelAdj_dlGateLeft_and_weylDist_eq_mul T δ hB
        (length_facts_of_drop T hdrop).1 c.2.1).1⟩⟩
  invFun p :=
    have haux := dlDropPieceTwo_inv_aux T δ hB hN σ hσ hdrop p.1.2 p.2.2
    ⟨p.2.1, haux.1, by rw [haux.2]; exact p.1.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := sigma_ext_of_coe_eq
    (p := (· ∈ lusztigSet T δ hB γ (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s))))
    (q := fun c d ↦ IsPanelAdj T s c d)
    (dlDropPieceTwo_inv_aux T δ hB hN σ hσ hdrop p.1.2 p.2.2).2 rfl

include hσ in
/-- Base projection of `dlDropPieceTwoEquiv T` is `dlGateLeft T δ hB γ s`. -/
@[simp, grind =]
theorem coe_fst_dlDropPieceTwoEquiv_apply (γ : G) (s : T.simple) (w : T.WeylGroup)
    (hdrop : T.coxeterSystem.length
      (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) < T.coxeterSystem.length w)
    (c : dlPieceTwo T δ hB σ γ s w) :
    ((dlDropPieceTwoEquiv T δ hB hN σ hσ γ s w hdrop c).1 : G ⧸ T.subgroupB) =
      dlGateLeft T δ hB γ s c.1 := (rfl)

include hσ in
/-- Fiber coordinate of `dlDropPieceTwoEquiv T` recovers $c$. -/
@[simp, grind =]
theorem coe_snd_dlDropPieceTwoEquiv_apply (γ : G) (s : T.simple) (w : T.WeylGroup)
    (hdrop : T.coxeterSystem.length
      (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) < T.coxeterSystem.length w)
    (c : dlPieceTwo T δ hB σ γ s w) :
    ((dlDropPieceTwoEquiv T δ hB hN σ hσ γ s w hdrop c).2 : G ⧸ T.subgroupB) = c.1 := (rfl)

include hσ in
/-- Equivariance of `dlDropPieceTwoEquiv T` under `twistedCentralizer δ γ`. -/
theorem coe_dlDropPieceTwoEquiv_smul (γ : G) (s : T.simple) (w : T.WeylGroup)
    (hdrop : T.coxeterSystem.length
      (T.coxeterSystem.simple s * w * T.coxeterSystem.simple (σ s)) < T.coxeterSystem.length w)
    {h : G} (hh : h ∈ twistedCentralizer δ γ) (c : dlPieceTwo T δ hB σ γ s w) :
    ((dlDropPieceTwoEquiv T δ hB hN σ hσ γ s w hdrop
        ⟨h • c.1, smul_mem_dlPieceTwo T δ hB σ hh s w c.2⟩).1 : G ⧸ T.subgroupB) =
      h • ((dlDropPieceTwoEquiv T δ hB hN σ hσ γ s w hdrop c).1 : G ⧸ T.subgroupB) ∧
    ((dlDropPieceTwoEquiv T δ hB hN σ hσ γ s w hdrop
        ⟨h • c.1, smul_mem_dlPieceTwo T δ hB σ hh s w c.2⟩).2 : G ⧸ T.subgroupB) =
      h • ((dlDropPieceTwoEquiv T δ hB hN σ hσ γ s w hdrop c).2 : G ⧸ T.subgroupB) :=
  ⟨dlGateLeft_smul T δ hB hh s c.1, rfl⟩

end WithDiagram
end ChamberDeligneLusztig
end PaperLib.TitsSystem

namespace PaperLib

open TauCeti

section DeligneLusztigWitnesses

private instance instNontrivialRatUnitsDL : Nontrivial ℚˣ where
  exists_pair_ne := ⟨1, -1, by decide⟩

private abbrev GL3 := Matrix.GeneralLinearGroup (Fin 3) ℚ

private noncomputable abbrev gl3T := glTitsSystem ℚ 2

private noncomputable abbrev gl3S (i : Fin 2) : gl3T.WeylGroup :=
  gl3T.coxeterSystem.simple (glTitsSystemSimple ℚ 2 i)

private lemma map_refl_eq_dl {G : Type*} [Group G] (H : Subgroup G) :
    H.map (MulEquiv.refl G).toMonoidHom = H := Subgroup.map_id H

private lemma gl_weylAut_refl_simple (n : ℕ) (s : (glTitsSystem ℚ n).simple) :
    TitsSystem.weylAut (glTitsSystem ℚ n) (MulEquiv.refl _) (map_refl_eq_dl _)
      (map_refl_eq_dl _) ((glTitsSystem ℚ n).coxeterSystem.simple s) =
      (glTitsSystem ℚ n).coxeterSystem.simple (Equiv.refl _ s) := by
  obtain ⟨m, hm⟩ := QuotientGroup.mk_surjective (s : (glTitsSystem ℚ n).WeylGroup)
  rw [(glTitsSystem ℚ n).coxeterSystem_simple s, (glTitsSystem ℚ n).coxeterSystem_simple,
    Equiv.refl_apply, ← hm, TitsSystem.weylAut_mk]; rfl

private lemma gl3_length_simple (i : Fin 2) : gl3T.coxeterSystem.length (gl3S i) = 1 :=
  gl3T.coxeterSystem.length_simple _

private lemma gl3_length_s0_mul_s1 : gl3T.coxeterSystem.length (gl3S 0 * gl3S 1) = 2 := by
  rcases gl3T.coxeterSystem.length_mul_simple (gl3S 0) (glTitsSystemSimple ℚ 2 1) with h | h
  · rw [gl3_length_simple] at h; exact h
  · exfalso; rw [gl3_length_simple] at h
    have h1 := gl3T.coxeterSystem.length_eq_zero_iff.mp
      (by dsimp only [gl3S] at h ⊢; omega : gl3T.coxeterSystem.length (gl3S 0 * gl3S 1) = 0)
    have heq : gl3S 0 = gl3S 1 := by
      rw [← mul_one (gl3S 0),
        ← gl3T.coxeterSystem.simple_mul_simple_self (glTitsSystemSimple ℚ 2 1),
        ← mul_assoc, h1, one_mul]
    have hperm := congrArg (glTitsSystemWeylGroupMulEquivPerm ℚ 2) heq
    rw [gl3S, gl3S, gl3T.coxeterSystem_simple, gl3T.coxeterSystem_simple, coe_glTitsSystemSimple,
      coe_glTitsSystemSimple, glTitsSystemWeylGroupMulEquivPerm_simpleRep,
      glTitsSystemWeylGroupMulEquivPerm_simpleRep] at hperm
    exact (by decide : Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 1 2) hperm

private lemma gl3_length_s1_mul_s0 : gl3T.coxeterSystem.length (gl3S 1 * gl3S 0) = 2 := by
  rw [← gl3T.coxeterSystem.length_inv, mul_inv_rev, gl3T.coxeterSystem.inv_simple,
    gl3T.coxeterSystem.inv_simple]; exact gl3_length_s0_mul_s1

private lemma gl3_length_w0 : gl3T.coxeterSystem.length (gl3S 0 * gl3S 1 * gl3S 0) = 3 := by
  rcases gl3T.coxeterSystem.length_mul_simple (gl3S 0 * gl3S 1) (glTitsSystemSimple ℚ 2 0)
    with h | h
  · rw [gl3_length_s0_mul_s1] at h; exact h
  · exfalso; rw [gl3_length_s0_mul_s1] at h
    obtain ⟨t, ht⟩ := gl3T.coxeterSystem.length_eq_one_iff.mp
      (by dsimp only [gl3S] at h ⊢; omega :
        gl3T.coxeterSystem.length (gl3S 0 * gl3S 1 * gl3S 0) = 1)
    obtain ⟨i, hi⟩ := Eq.mp (congrArg (t.1 ∈ ·) (glTitsSystem_simple_eq_preimage ℚ 2)) t.2
    have hp := congrArg (glTitsSystemWeylGroupMulEquivPerm ℚ 2) ht
    rw [gl3S, gl3S, gl3T.coxeterSystem_simple, gl3T.coxeterSystem_simple,
      gl3T.coxeterSystem_simple t, map_mul, map_mul, coe_glTitsSystemSimple,
      coe_glTitsSystemSimple, glTitsSystemWeylGroupMulEquivPerm_simpleRep,
      glTitsSystemWeylGroupMulEquivPerm_simpleRep, ← hi] at hp
    fin_cases i <;> revert hp <;> decide

private lemma gl3_s0_mul_w0_mul_s0 :
    gl3S 0 * (gl3S 0 * gl3S 1 * gl3S 0) * gl3S 0 = gl3S 1 := by
  rw [show gl3S 0 * (gl3S 0 * gl3S 1 * gl3S 0) * gl3S 0 =
      (gl3S 0 * gl3S 0) * gl3S 1 * (gl3S 0 * gl3S 0) by group,
    gl3T.coxeterSystem.simple_mul_simple_self, one_mul, mul_one]

/-- Concrete `[Nontrivial]` witness for equal-length Deligne–Lusztig reduction on
$\mathrm{GL}_3(\mathbb{Q})$. -/
theorem dlEqualLengthEquiv_witness_gl3_rat :
    ∃ (T : TitsSystem (Matrix.GeneralLinearGroup (Fin 3) ℚ))
      (δ : Matrix.GeneralLinearGroup (Fin 3) ℚ ≃* Matrix.GeneralLinearGroup (Fin 3) ℚ)
      (hB : T.subgroupB.map δ.toMonoidHom = T.subgroupB)
      (γ : Matrix.GeneralLinearGroup (Fin 3) ℚ) (s₀ : T.simple) (w : T.WeylGroup),
      Nontrivial (Matrix.GeneralLinearGroup (Fin 3) ℚ ⧸ T.subgroupB) ∧
        T.coxeterSystem.length (T.coxeterSystem.simple s₀ * w * T.coxeterSystem.simple s₀) =
          T.coxeterSystem.length w ∧
        T.coxeterSystem.simple s₀ * w * T.coxeterSystem.simple s₀ ≠ w ∧
        (TitsSystem.lusztigSet T δ hB γ w).Nonempty ∧
        (TitsSystem.lusztigSet T δ hB γ
          (T.coxeterSystem.simple s₀ * w * T.coxeterSystem.simple s₀)).Nonempty := by
  let T := glTitsSystem ℚ 2; let δ := MulEquiv.refl GL3
  let hB := map_refl_eq_dl T.subgroupB; let hN := map_refl_eq_dl T.subgroupN
  let s₀ := glTitsSystemSimple ℚ 2 0; let s₁ := glTitsSystemSimple ℚ 2 1
  let w := T.coxeterSystem.simple s₀ * T.coxeterSystem.simple s₁
  let γ : GL3 := (glTitsSystemSimpleRep ℚ 2 0 : GL3) * (glTitsSystemSimpleRep ℚ 2 1 : GL3)
  have hrew : T.coxeterSystem.simple s₀ * w * T.coxeterSystem.simple s₀ =
      T.coxeterSystem.simple s₁ * T.coxeterSystem.simple s₀ := by
    dsimp only [w]; rw [← mul_assoc (T.coxeterSystem.simple s₀) (T.coxeterSystem.simple s₀),
      T.coxeterSystem.simple_mul_simple_self, one_mul]
  have heq : T.coxeterSystem.length
      (T.coxeterSystem.simple s₀ * w * T.coxeterSystem.simple s₀) = T.coxeterSystem.length w := by
    rw [hrew, gl3_length_s1_mul_s0, gl3_length_s0_mul_s1]
  have hne : T.coxeterSystem.simple s₀ * w * T.coxeterSystem.simple s₀ ≠ w := by
    rw [hrew]; intro h; have hp := congrArg (glTitsSystemWeylGroupMulEquivPerm ℚ 2) h
    dsimp only [w] at hp
    rw [T.coxeterSystem_simple, T.coxeterSystem_simple, map_mul, map_mul,
      coe_glTitsSystemSimple, coe_glTitsSystemSimple, glTitsSystemWeylGroupMulEquivPerm_simpleRep,
      glTitsSystemWeylGroupMulEquivPerm_simpleRep] at hp
    exact (by decide : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 ≠
      Equiv.swap 0 1 * Equiv.swap 1 2) hp
  have h1 : ((1 : GL3) : _ ⧸ T.subgroupB) ∈ TitsSystem.lusztigSet T δ hB γ w := by
    have hw_mk : w = QuotientGroup.mk
        (glTitsSystemSimpleRep ℚ 2 0 * glTitsSystemSimpleRep ℚ 2 1) := by
      dsimp only [w]; rw [T.coxeterSystem_simple, T.coxeterSystem_simple, coe_glTitsSystemSimple,
        coe_glTitsSystemSimple, ← QuotientGroup.mk_mul]
    rw [TitsSystem.mk_mem_lusztigSet_iff T, inv_one, one_mul, MulEquiv.refl_apply, mul_one, hw_mk,
      T.bruhatCell_mk]
    exact DoubleCoset.mem_doubleCoset.mpr ⟨1, one_mem _, 1, one_mem _, by
      simp only [one_mul, mul_one, Subgroup.coe_mul]; rfl⟩
  let e := TitsSystem.dlEqualLengthEquiv T δ hB hN (Equiv.refl _) (gl_weylAut_refl_simple 2) γ s₀ w
    heq
  exact ⟨T, δ, hB, γ, s₀, w, nontrivial_quotient_glTitsSystem ℚ 2, heq, hne,
    ⟨_, h1⟩, ⟨(e ⟨_, h1⟩).1, (e ⟨_, h1⟩).2⟩⟩

private def mat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 then (if j = 0 then a00 else if j = 1 then a01 else a02)
    else if i = 1 then (if j = 0 then a10 else if j = 1 then a11 else a12)
    else (if j = 0 then a20 else if j = 1 then a21 else a22)

private lemma mat3_mul (a00 a01 a02 a10 a11 a12 a20 a21 a22
    b00 b01 b02 b10 b11 b12 b20 b21 b22 : ℚ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 * mat3 b00 b01 b02 b10 b11 b12 b20 b21 b22 =
      mat3 (a00 * b00 + a01 * b10 + a02 * b20) (a00 * b01 + a01 * b11 + a02 * b21)
        (a00 * b02 + a01 * b12 + a02 * b22) (a10 * b00 + a11 * b10 + a12 * b20)
        (a10 * b01 + a11 * b11 + a12 * b21) (a10 * b02 + a11 * b12 + a12 * b22)
        (a20 * b00 + a21 * b10 + a22 * b20) (a20 * b01 + a21 * b11 + a22 * b21)
        (a20 * b02 + a21 * b12 + a22 * b22) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat3, Matrix.mul_apply, Fin.sum_univ_three]

private abbrev gl3_s0 : GL3 := glTitsSystemSimpleRep ℚ 2 0

private abbrev gl3_s1 : GL3 := glTitsSystemSimpleRep ℚ 2 1

private abbrev gl3_tv10 : GL3 := transvectionUnit (by decide : (1 : Fin 3) ≠ 0) (1 : ℚ)

private lemma gl3_s0_val : gl3_s0.val = mat3 0 1 0 1 0 0 0 0 1 := by
  ext i j; rw [gl3_s0, coe_glTitsSystemSimpleRep, permutationGL_coe]
  fin_cases i <;> fin_cases j <;> decide

private lemma gl3_s1_val : gl3_s1.val = mat3 1 0 0 0 0 1 0 1 0 := by
  ext i j; rw [gl3_s1, coe_glTitsSystemSimpleRep, permutationGL_coe]
  fin_cases i <;> fin_cases j <;> decide

private lemma gl3_tv10_val : gl3_tv10.val = mat3 1 0 0 1 1 0 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [mat3, gl3_tv10, coe_transvectionUnit, Matrix.transvection]

private def upper3 (d0 d1 d2 : ℚˣ) (c01 c02 c12 : ℚ) : GL3 :=
  diagGL (fun i : Fin 3 ↦ if i = 0 then d0 else if i = 1 then d1 else d2) *
    transvectionUnit (by decide : (0 : Fin 3) ≠ 2) c02 *
    transvectionUnit (by decide : (1 : Fin 3) ≠ 2) c12 *
    transvectionUnit (by decide : (0 : Fin 3) ≠ 1) c01

private lemma upper3_mem (d0 d1 d2 : ℚˣ) (c01 c02 c12 : ℚ) :
    upper3 d0 d1 d2 c01 c02 c12 ∈ (glTitsSystem ℚ 2).subgroupB := by
  rw [glTitsSystem_subgroupB]
  exact mul_mem (mul_mem (mul_mem
    (UpperTriangularGroup.diagonalTorus_le (mem_diagonalTorus_iff_exists_diagGL.mpr ⟨_, rfl⟩))
    (transvectionUnit_mem_upperTriangularGroup (by decide : (0 : Fin 3) < 2) c02))
    (transvectionUnit_mem_upperTriangularGroup (by decide : (1 : Fin 3) < 2) c12))
    (transvectionUnit_mem_upperTriangularGroup (by decide : (0 : Fin 3) < 1) c01)

private lemma upper3_val (d0 d1 d2 : ℚˣ) (c01 c02 c12 : ℚ) :
    (upper3 d0 d1 d2 c01 c02 c12).val =
      mat3 (d0 : ℚ) ((d0 : ℚ) * c01) ((d0 : ℚ) * c02)
        0 (d1 : ℚ) ((d1 : ℚ) * c12) 0 0 (d2 : ℚ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [upper3, mat3, diagGL_coe, coe_transvectionUnit, Matrix.transvection,
      Matrix.mul_apply, Fin.sum_univ_three]

private lemma gl3_inv_val {a : GL3} {m : Matrix (Fin 3) (Fin 3) ℚ}
    (hm : a.val * m = 1) (hm' : m * a.val = 1) : a⁻¹.val = m :=
  congrArg Units.val (inv_eq_of_mul_eq_one_right (Units.ext hm : a * ⟨m, a.val, hm', hm⟩ = 1))

private lemma mat3_one : mat3 1 0 0 0 1 0 0 0 1 = (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat3]

/-- Concrete `[Nontrivial]` witness for strict-drop Deligne–Lusztig reduction on
$\mathrm{GL}_3(\mathbb{Q})$. -/
theorem dlDrop_witness_gl3_rat :
    ∃ (T : TitsSystem (Matrix.GeneralLinearGroup (Fin 3) ℚ))
      (δ : Matrix.GeneralLinearGroup (Fin 3) ℚ ≃* Matrix.GeneralLinearGroup (Fin 3) ℚ)
      (hB : T.subgroupB.map δ.toMonoidHom = T.subgroupB)
      (σ : Equiv.Perm T.simple) (γ : Matrix.GeneralLinearGroup (Fin 3) ℚ)
      (s₀ : T.simple) (w : T.WeylGroup),
      Nontrivial (Matrix.GeneralLinearGroup (Fin 3) ℚ ⧸ T.subgroupB) ∧
        T.coxeterSystem.length
          (T.coxeterSystem.simple s₀ * w * T.coxeterSystem.simple (σ s₀)) <
          T.coxeterSystem.length w ∧
        TitsSystem.lusztigSet T δ hB γ w =
          TitsSystem.dlPieceOne T δ hB γ s₀ w ∪ TitsSystem.dlPieceTwo T δ hB σ γ s₀ w ∧
        Disjoint (TitsSystem.dlPieceOne T δ hB γ s₀ w)
          (TitsSystem.dlPieceTwo T δ hB σ γ s₀ w) ∧
        (TitsSystem.dlPieceOne T δ hB γ s₀ w).Nonempty ∧
        (TitsSystem.dlPieceTwo T δ hB σ γ s₀ w).Nonempty := by
  let T := glTitsSystem ℚ 2; let δ := MulEquiv.refl GL3
  let hB := map_refl_eq_dl T.subgroupB; let hN := map_refl_eq_dl T.subgroupN
  let s₀ := glTitsSystemSimple ℚ 2 0; let s₁ := glTitsSystemSimple ℚ 2 1
  let w := T.coxeterSystem.simple s₀ * T.coxeterSystem.simple s₁ * T.coxeterSystem.simple s₀
  let M := upper3 (-1) 1 1 (-1) (-1) 0 * gl3_s1 * gl3_s0; let γ := gl3_tv10 * M * gl3_tv10⁻¹
  let b₁ := upper3 (-1) (-1) 1 1 (-2) (-2); let b₂ := upper3 1 1 1 0 0 (-2)
  let b₃ := upper3 1 1 (-1) (-2) (-1) 0; let b₄ := upper3 1 1 1 1 (-2) 0
  let bN := upper3 1 1 1 1 1 0
  have hu_inv : gl3_tv10⁻¹.val = mat3 1 0 0 (-1) 1 0 0 0 1 := gl3_inv_val
    (by rw [gl3_tv10_val, mat3_mul]; norm_num; exact mat3_one)
    (by rw [gl3_tv10_val, mat3_mul]; norm_num; exact mat3_one)
  have hM_val : M.val = mat3 1 (-1) 1 0 0 1 1 0 0 := by
    change (upper3 (-1) 1 1 (-1) (-1) 0).val * gl3_s1.val * gl3_s0.val = _
    rw [upper3_val, gl3_s1_val, gl3_s0_val]; norm_num
    rw [mat3_mul, mat3_mul]; congr 1 <;> norm_num
  have hγ_val : γ.val = mat3 2 (-1) 1 2 (-1) 2 1 0 0 := by
    change gl3_tv10.val * M.val * gl3_tv10⁻¹.val = _
    rw [gl3_tv10_val, hM_val, hu_inv, mat3_mul, mat3_mul]; congr 1 <;> norm_num
  have hγ_eq : γ = b₁ * (gl3_s0 * gl3_s1 * gl3_s0) * b₂ := Units.ext <| by
    change γ.val = b₁.val * (gl3_s0.val * gl3_s1.val * gl3_s0.val) * b₂.val
    rw [hγ_val, upper3_val, upper3_val, gl3_s0_val, gl3_s1_val]; norm_num
    rw [mat3_mul, mat3_mul, mat3_mul, mat3_mul]; congr 1 <;> norm_num
  have hw_mk : w = QuotientGroup.mk
      (glTitsSystemSimpleRep ℚ 2 0 * glTitsSystemSimpleRep ℚ 2 1 * glTitsSystemSimpleRep ℚ 2 0) :=
    by dsimp only [w]; rw [T.coxeterSystem_simple, T.coxeterSystem_simple, coe_glTitsSystemSimple,
         coe_glTitsSystemSimple, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  have hsw_mk : T.coxeterSystem.simple s₀ * w =
      QuotientGroup.mk (glTitsSystemSimpleRep ℚ 2 1 * glTitsSystemSimpleRep ℚ 2 0) := by
    dsimp only [w]; rw [← mul_assoc, ← mul_assoc, T.coxeterSystem.simple_mul_simple_self, one_mul,
      T.coxeterSystem_simple, T.coxeterSystem_simple, coe_glTitsSystemSimple,
      coe_glTitsSystemSimple, ← QuotientGroup.mk_mul]
  have h1_mem : ((1 : GL3) : _ ⧸ T.subgroupB) ∈ TitsSystem.lusztigSet T δ hB γ w := by
    rw [TitsSystem.mk_mem_lusztigSet_iff T, inv_one, one_mul, MulEquiv.refl_apply, mul_one, hγ_eq,
      hw_mk, T.bruhatCell_mk]
    exact DoubleCoset.mem_doubleCoset.mpr ⟨b₁, upper3_mem _ _ _ _ _ _, b₂, upper3_mem _ _ _ _ _ _,
      by simp only [Subgroup.coe_mul]⟩
  let d₁ : GL3 ⧸ T.subgroupB := ((b₁ * gl3_s0 : GL3) : _ ⧸ T.subgroupB)
  have hd₁_adj : TitsSystem.IsPanelAdj T s₀ ((1 : GL3) : _ ⧸ T.subgroupB) d₁ := by
    rw [TitsSystem.isPanelAdj_iff T, TitsSystem.weylDist_eq_iff_mem_bruhatCell T, inv_one, one_mul,
      coe_glTitsSystemSimple, T.bruhatCell_mk]
    exact DoubleCoset.mem_doubleCoset.mpr ⟨b₁, upper3_mem _ _ _ _ _ _, 1, one_mem _, by simp⟩
  have hd₁_dist :
      TitsSystem.weylDist T d₁ (γ • TitsSystem.chamberAut T δ hB ((1 : GL3) : _ ⧸ T.subgroupB)) =
        T.coxeterSystem.simple s₀ * w := by
    rw [TitsSystem.chamberAut_mk T, MulEquiv.refl_apply, MulAction.Quotient.smul_coe, smul_eq_mul,
      mul_one, TitsSystem.weylDist_eq_iff_mem_bruhatCell T, hsw_mk, T.bruhatCell_mk, hγ_eq,
      show (b₁ * gl3_s0)⁻¹ * (b₁ * (gl3_s0 * gl3_s1 * gl3_s0) * b₂) = (gl3_s1 * gl3_s0) * b₂
        by group]
    exact DoubleCoset.mem_doubleCoset.mpr ⟨1, one_mem _, b₂, upper3_mem _ _ _ _ _ _,
      by simp only [one_mul, Subgroup.coe_mul]⟩
  have hsw_lt : T.coxeterSystem.length (T.coxeterSystem.simple s₀ * w) <
      T.coxeterSystem.length w := by
    rw [show T.coxeterSystem.simple s₀ * w = T.coxeterSystem.simple s₁ * T.coxeterSystem.simple s₀
      by dsimp only [w]; rw [← mul_assoc, ← mul_assoc, T.coxeterSystem.simple_mul_simple_self,
        one_mul], gl3_length_s1_mul_s0, gl3_length_w0]; decide
  have hgate1 :=
    ((TitsSystem.eq_dlGateLeft_iff T δ hB hsw_lt h1_mem).mpr ⟨hd₁_adj, hd₁_dist⟩).symm
  have hs0_inv : gl3_s0⁻¹.val = mat3 0 1 0 1 0 0 0 0 1 := gl3_inv_val
    (by rw [gl3_s0_val, mat3_mul]; norm_num; exact mat3_one)
    (by rw [gl3_s0_val, mat3_mul]; norm_num; exact mat3_one)
  have hb₁_inv : b₁⁻¹.val = mat3 (-1) 1 0 0 (-1) 2 0 0 1 := gl3_inv_val
    (by dsimp only [b₁]; rw [upper3_val]; norm_num; rw [mat3_mul]; norm_num; exact mat3_one)
    (by dsimp only [b₁]; rw [upper3_val]; norm_num; rw [mat3_mul]; norm_num; exact mat3_one)
  have hd₁_conj : (b₁ * gl3_s0)⁻¹ * γ * (b₁ * gl3_s0) = b₃ * (gl3_s1 * gl3_s0) * b₄ :=
    Units.ext <| by
      rw [show (b₁ * gl3_s0)⁻¹ * γ * (b₁ * gl3_s0) = gl3_s0⁻¹ * b₁⁻¹ * γ * b₁ * gl3_s0 by group]
      change gl3_s0⁻¹.val * b₁⁻¹.val * γ.val * b₁.val * gl3_s0.val =
        b₃.val * (gl3_s1.val * gl3_s0.val) * b₄.val
      dsimp only [b₁, b₃, b₄]
      rw [hs0_inv, hb₁_inv, hγ_val, upper3_val, upper3_val, upper3_val, gl3_s1_val, gl3_s0_val]
      norm_num; repeat rw [mat3_mul]
      congr 1 <;> norm_num
  have hd₁_mem : d₁ ∈ TitsSystem.lusztigSet T δ hB γ (T.coxeterSystem.simple s₀ * w) := by
    dsimp only [d₁]
    rw [TitsSystem.mk_mem_lusztigSet_iff T, MulEquiv.refl_apply, hsw_mk, T.bruhatCell_mk, hd₁_conj]
    exact DoubleCoset.mem_doubleCoset.mpr ⟨b₃, upper3_mem _ _ _ _ _ _, b₄, upper3_mem _ _ _ _ _ _,
      by simp only [Subgroup.coe_mul]⟩
  have hdrop : T.coxeterSystem.length
      (T.coxeterSystem.simple s₀ * w * T.coxeterSystem.simple (Equiv.refl _ s₀)) <
      T.coxeterSystem.length w := by
    change T.coxeterSystem.length
        (T.coxeterSystem.simple s₀ * w * T.coxeterSystem.simple s₀) < T.coxeterSystem.length w
    rw [gl3_s0_mul_w0_mul_s0, gl3_length_simple, gl3_length_w0]; decide
  let p₀ : GL3 := ⟨mat3 1 2 0 1 0 (-2) 1 (-1) 1,
    mat3 (1 / 4) (1 / 4) (1 / 2) (3 / 8) (-1 / 8) (-1 / 4) (1 / 8) (-3 / 8) (1 / 4),
    by rw [mat3_mul]; norm_num; exact mat3_one, by rw [mat3_mul]; norm_num; exact mat3_one⟩
  have hp₀_conj : (gl3_tv10 * p₀)⁻¹ * γ * (gl3_tv10 * p₀) = bN * gl3_s1 := Units.ext <| by
    rw [show (gl3_tv10 * p₀)⁻¹ * γ * (gl3_tv10 * p₀) = p₀⁻¹ * M * p₀ by simp only [γ]; group]
    change p₀⁻¹.val * M.val * p₀.val = bN.val * gl3_s1.val
    rw [show p₀⁻¹.val =
      mat3 (1 / 4) (1 / 4) (1 / 2) (3 / 8) (-1 / 8) (-1 / 4) (1 / 8) (-3 / 8) (1 / 4) from rfl,
      show p₀.val = mat3 1 2 0 1 0 (-2) 1 (-1) 1 from rfl, hM_val, upper3_val, gl3_s1_val]
    norm_num; repeat rw [mat3_mul]
    congr 1 <;> norm_num
  let d₂ : GL3 ⧸ T.subgroupB := ((gl3_tv10 * p₀ : GL3) : _ ⧸ T.subgroupB)
  let c₂ : GL3 ⧸ T.subgroupB := ((gl3_tv10 * p₀ * gl3_s0 : GL3) : _ ⧸ T.subgroupB)
  have hd₂_mem : d₂ ∈ TitsSystem.lusztigSet T δ hB γ
      (T.coxeterSystem.simple s₀ * w * T.coxeterSystem.simple (Equiv.refl _ s₀)) := by
    change d₂ ∈ TitsSystem.lusztigSet T δ hB γ
      (T.coxeterSystem.simple s₀ * w * T.coxeterSystem.simple s₀)
    rw [gl3_s0_mul_w0_mul_s0, gl3S, TitsSystem.mk_mem_lusztigSet_iff T, MulEquiv.refl_apply,
      hp₀_conj, T.coxeterSystem_simple, coe_glTitsSystemSimple, T.bruhatCell_mk]
    exact DoubleCoset.mem_doubleCoset.mpr ⟨bN, upper3_mem _ _ _ _ _ _, 1, one_mem _, by simp⟩
  have hc₂d₂ : TitsSystem.IsPanelAdj T s₀ c₂ d₂ := by
    rw [TitsSystem.isPanelAdj_iff T, TitsSystem.weylDist_eq_iff_mem_bruhatCell T,
      coe_glTitsSystemSimple, T.bruhatCell_mk]
    rw [show (gl3_tv10 * p₀ * gl3_s0)⁻¹ * (gl3_tv10 * p₀) = gl3_s0⁻¹ by group,
      show gl3_s0⁻¹ = gl3_s0 from Units.ext (hs0_inv.trans gl3_s0_val.symm)]
    exact DoubleCoset.mem_doubleCoset_self _ _ _
  let eDrop := TitsSystem.dlDropPieceTwoEquiv T δ hB hN (Equiv.refl _) (gl_weylAut_refl_simple 2)
    γ s₀ w hdrop
  exact ⟨T, δ, hB, Equiv.refl _, γ, s₀, w, nontrivial_quotient_glTitsSystem ℚ 2, hdrop,
    TitsSystem.lusztigSet_eq_union_dlPieces T δ hB hN (Equiv.refl _) (gl_weylAut_refl_simple 2) γ
      s₀ w hdrop,
    TitsSystem.disjoint_dlPieces T δ hB (Equiv.refl _) γ s₀ w,
    ⟨_, h1_mem, hgate1 ▸ hd₁_mem⟩, ⟨_, (eDrop.symm ⟨⟨d₂, hd₂_mem⟩, ⟨c₂, hc₂d₂⟩⟩).2⟩⟩

end DeligneLusztigWitnesses
end PaperLib
