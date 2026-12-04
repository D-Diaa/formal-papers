module

public import PaperLib.Combinatorics.Configuration.AffineDilatation

/-!
# Homotheties in Desarguesian Affine Planes

Proves the existence and uniqueness of homotheties (dilatations fixing a center `O` and sending a
point `p ≠ O` to a prescribed collinear point `q ≠ O`) in any Desarguesian combinatorial affine
plane (`Configuration.IsDesarguesian`), following Artin's geometric construction, under standard
Lean axioms.

## Main declarations

- `Configuration.exists_homothety`: in a Desarguesian affine plane, given distinct points `O ≠ p`
  and `O ≠ q` with `q ∈ lineOf L hOp`, there exists an affine dilatation `δ` with `δ O = O` and
  `δ p = q`.
- `Configuration.existsUnique_homothety`: uniqueness of such a homothety, combining
  `Configuration.exists_homothety` with two-point rigidity
  (`Configuration.AffineDilatation.eq_of_apply_eq_of_ne`).
-/

public section

namespace Configuration

section Homothety

variable {P L : Type*} [Membership P L] [AffinePlane P L]

private lemma eq_of_mem_two_ne_lines {l₁ l₂ : L} {p q : P}
    (hne : l₁ ≠ l₂) (hp₁ : p ∈ l₁) (hq₁ : q ∈ l₁) (hp₂ : p ∈ l₂) (hq₂ : q ∈ l₂) :
    p = q :=
  (PartialLinear.eq_or_eq hp₁ hq₁ hp₂ hq₂).resolve_right hne

private lemma ne_of_mem_ne_lines {O x y : P} {l₁ l₂ : L}
    (hO₁ : O ∈ l₁) (hO₂ : O ∈ l₂) (hl : l₁ ≠ l₂)
    (hx : x ∈ l₁) (hy : y ∈ l₂) (hxO : x ≠ O) : x ≠ y := by
  rintro rfl
  exact hxO (eq_of_mem_two_ne_lines hl hx hO₁ hy hO₂)

private lemma eq_of_parallel_of_mem {l₁ l₂ : L} {p : P}
    (hpar : Parallel P l₁ l₂) (h₁ : p ∈ l₁) (h₂ : p ∈ l₂) : l₁ = l₂ := by
  have hd : directionOf P l₁ = directionOf P l₂ := directionOf_eq_iff.mpr hpar
  have e₁ : l₁ = parallelThrough p (directionOf P l₂) := eq_parallelThrough_iff.mpr ⟨h₁, hd⟩
  have e₂ : l₂ = parallelThrough p (directionOf P l₂) := eq_parallelThrough_iff.mpr ⟨h₂, rfl⟩
  exact e₁.trans e₂.symm

private lemma desargues_concurrent_lineOf [IsDesarguesian P L]
    {O A B C A' B' C' : P} {lA lB lC : L}
    (hO_A : O ∈ lA) (hO_B : O ∈ lB) (hO_C : O ∈ lC)
    (hlAB : lA ≠ lB) (hlAC : lA ≠ lC) (hlBC : lB ≠ lC)
    (hA : A ∈ lA) (hA' : A' ∈ lA) (hAO : A ≠ O) (hA'O : A' ≠ O)
    (hB : B ∈ lB) (hB' : B' ∈ lB) (hBB' : B ≠ B')
    (hC : C ∈ lC) (hC' : C' ∈ lC) (hCO : C ≠ O) (hC'O : C' ≠ O)
    {lAB_line lA'B'_line lBC_line lB'C'_line : L}
    (h1 : A ∈ lAB_line ∧ B ∈ lAB_line) (h2 : A' ∈ lA'B'_line ∧ B' ∈ lA'B'_line)
    (h3 : B ∈ lBC_line ∧ C ∈ lBC_line) (h4 : B' ∈ lB'C'_line ∧ C' ∈ lB'C'_line)
    (hparAB : Parallel P lAB_line lA'B'_line) (hparBC : Parallel P lBC_line lB'C'_line)
    (hAC : A ≠ C) (hA'C' : A' ≠ C') :
    Parallel P (lineOf L hA'C') (lineOf L hAC) := by
  by_cases heq : lineOf L hAC = lineOf L hA'C'
  · rw [heq]
  have hAB_ne : lAB_line ≠ lA'B'_line := by
    intro h
    have hlB : lAB_line = lB :=
      (PartialLinear.eq_or_eq h1.2 (h ▸ h2.2) hB hB').resolve_left hBB'
    exact hAO (eq_of_mem_two_ne_lines hlAB hA hO_A (hlB ▸ h1.1) hO_B)
  have hBC_ne : lBC_line ≠ lB'C'_line := by
    intro h
    have hlB : lBC_line = lB :=
      (PartialLinear.eq_or_eq h3.1 (h ▸ h4.1) hB hB').resolve_left hBB'
    exact hCO (eq_of_mem_two_ne_lines hlBC.symm hC hO_C (hlB ▸ h3.2) hO_B)
  have hne_lA_AC : lA ≠ lineOf L hAC := fun h ↦
    hCO (eq_of_mem_two_ne_lines hlAC (h ▸ mem_lineOf_right hAC) hO_A hC hO_C)
  have hne_lA_A'C' : lA ≠ lineOf L hA'C' := fun h ↦
    hC'O (eq_of_mem_two_ne_lines hlAC (h ▸ mem_lineOf_right hA'C') hO_A hC' hO_C)
  have hne_lB_AC : lB ≠ lineOf L hAC := fun h ↦
    hAO (eq_of_mem_two_ne_lines hlAB hA hO_A (h ▸ mem_lineOf_left hAC) hO_B)
  have hne_lB_A'C' : lB ≠ lineOf L hA'C' := fun h ↦
    hA'O (eq_of_mem_two_ne_lines hlAB hA' hO_A (h ▸ mem_lineOf_left hA'C') hO_B)
  have hne_lC_AC : lC ≠ lineOf L hAC := fun h ↦
    hAO (eq_of_mem_two_ne_lines hlAC hA hO_A (h ▸ mem_lineOf_left hAC) hO_C)
  have hne_lC_A'C' : lC ≠ lineOf L hA'C' := fun h ↦
    hA'O (eq_of_mem_two_ne_lines hlAC hA' hO_A (h ▸ mem_lineOf_left hA'C') hO_C)
  have hpw : [lA, lB, lC, lineOf L hAC, lineOf L hA'C'].Pairwise (· ≠ ·) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    exact ⟨⟨hlAB, hlAC, hne_lA_AC, hne_lA_A'C'⟩, ⟨hlBC, hne_lB_AC, hne_lB_A'C'⟩,
      ⟨hne_lC_AC, hne_lC_A'C'⟩, heq, fun _ h ↦ h.elim⟩
  have hcfg : IsDesarguesConfig A B C A' B' C' lA lB lC
      lAB_line lA'B'_line lBC_line lB'C'_line (lineOf L hAC) (lineOf L hA'C') := by
    rw [isDesarguesConfig_def]
    exact ⟨⟨hA, hA'⟩, ⟨hB, hB'⟩, ⟨hC, hC'⟩, h1, h2, h3, h4,
      ⟨mem_lineOf_left hAC, mem_lineOf_right hAC⟩,
      ⟨mem_lineOf_left hA'C', mem_lineOf_right hA'C'⟩,
      hAC, hA'C', hAB_ne, hBC_ne, hpw, hparAB, hparBC, Or.inr ⟨O, hO_A, hO_B, hO_C⟩⟩
  exact (IsDesarguesian.desargues hcfg).symm

private lemma homOff_not_parallel {O p q x : P} (hOp : O ≠ p) (hx : x ∉ lineOf L hOp) :
    ¬ Parallel P (lineOf L (show O ≠ x from fun e ↦ hx (e ▸ mem_lineOf_left hOp)))
      (parallelThrough q (directionOf P
        (lineOf L (show p ≠ x from fun e ↦ hx (e ▸ mem_lineOf_right hOp))))) := by
  let hOx : O ≠ x := fun e ↦ hx (e ▸ mem_lineOf_left hOp)
  let hpx : p ≠ x := fun e ↦ hx (e ▸ mem_lineOf_right hOp)
  have hp_notMem : p ∉ lineOf L hOx := fun hpOx ↦
    hx ((eq_lineOf (h := hOp) (mem_lineOf_left hOx) hpOx) ▸ mem_lineOf_right hOx)
  have hnp : ¬ Parallel P (lineOf L hpx) (lineOf L hOx) :=
    not_parallel_of_mem_of_notMem (mem_lineOf_right hpx) (mem_lineOf_right hOx)
      (mem_lineOf_left hpx) hp_notMem
  exact fun hpar ↦ not_parallel_parallelThrough_left hnp q hpar.symm

private noncomputable def homOff {O p q : P} (hOp : O ≠ p) (x : P) (hx : x ∉ lineOf L hOp) : P :=
  AffinePlane.interPoint (homOff_not_parallel (q := q) hOp hx)

private lemma homOff_mem_lineOx {O p q : P} (hOp : O ≠ p) {x : P} (hx : x ∉ lineOf L hOp) :
    homOff (q := q) hOp x hx ∈
      lineOf L (show O ≠ x from fun e ↦ hx (e ▸ mem_lineOf_left hOp)) :=
  AffinePlane.interPoint_mem_left _

private lemma homOff_mem_par {O p q : P} (hOp : O ≠ p) {x : P} (hx : x ∉ lineOf L hOp) :
    homOff (q := q) hOp x hx ∈ parallelThrough q (directionOf P
      (lineOf L (show p ≠ x from fun e ↦ hx (e ▸ mem_lineOf_right hOp)))) :=
  AffinePlane.interPoint_mem_right _

private lemma homOff_ne_O {O p q : P} (hOp : O ≠ p) (hOq : O ≠ q) (hq : q ∈ lineOf L hOp)
    {x : P} (hx : x ∉ lineOf L hOp) : homOff (q := q) hOp x hx ≠ O := by
  intro heq
  let hpx : p ≠ x := fun e ↦ hx (e ▸ mem_lineOf_right hOp)
  have hO_par : O ∈ parallelThrough q (directionOf P (lineOf L hpx)) := heq ▸ homOff_mem_par hOp hx
  have hq_par : q ∈ parallelThrough q (directionOf P (lineOf L hpx)) := mem_parallelThrough q _
  have hl1 : parallelThrough q (directionOf P (lineOf L hpx)) = lineOf L hOq :=
    eq_lineOf hO_par hq_par
  have hl2 : lineOf L hOp = lineOf L hOq := eq_lineOf (mem_lineOf_left hOp) hq
  have hdir : directionOf P (lineOf L hpx) = directionOf P (lineOf L hOp) := by
    rw [← directionOf_parallelThrough q (directionOf P (lineOf L hpx)), hl1, hl2]
  exact not_parallel_lineOf_notMem (mem_lineOf_right hOp) hx (directionOf_eq_iff.mp hdir)

private lemma homOff_notMem {O p q : P} (hOp : O ≠ p) (hOq : O ≠ q) (hq : q ∈ lineOf L hOp)
    {x : P} (hx : x ∉ lineOf L hOp) : homOff (q := q) hOp x hx ∉ lineOf L hOp := by
  intro hmem
  let hOx : O ≠ x := fun e ↦ hx (e ▸ mem_lineOf_left hOp)
  rcases PartialLinear.eq_or_eq (homOff_mem_lineOx (q := q) hOp hx) (mem_lineOf_left hOx)
      hmem (mem_lineOf_left hOp) with heq | hl
  · exact homOff_ne_O hOp hOq hq hx heq
  · exact hx (hl ▸ mem_lineOf_right hOx)

private lemma homOff_ne_self {O p q : P} (hOp : O ≠ p) (hq : q ∈ lineOf L hOp) (hpq : p ≠ q)
    {x : P} (hx : x ∉ lineOf L hOp) : homOff (q := q) hOp x hx ≠ x := by
  intro heq
  let hpx : p ≠ x := fun e ↦ hx (e ▸ mem_lineOf_right hOp)
  have hx_par : x ∈ parallelThrough q (directionOf P (lineOf L hpx)) := by
    have h := homOff_mem_par (q := q) hOp hx; rwa [heq] at h
  have hpar_eq : parallelThrough q (directionOf P (lineOf L hpx)) = lineOf L hpx :=
    eq_of_parallel_of_mem (directionOf_eq_iff.mp (directionOf_parallelThrough q _))
      hx_par (mem_lineOf_right hpx)
  have hq_px : q ∈ lineOf L hpx := hpar_eq ▸ mem_parallelThrough q _
  have hl1 : lineOf L hpx = lineOf L hpq := eq_lineOf (mem_lineOf_left hpx) hq_px
  have hl2 : lineOf L hOp = lineOf L hpq := eq_lineOf (mem_lineOf_right hOp) hq
  exact hx ((hl1.trans hl2.symm) ▸ mem_lineOf_right hpx)

private lemma homOff_ne {O p q : P} (hOp : O ≠ p) (hOq : O ≠ q) (hq : q ∈ lineOf L hOp)
    {x y : P} (hx : x ∉ lineOf L hOp) (hy : y ∉ lineOf L hOp) (hxy : x ≠ y) :
    homOff (q := q) hOp x hx ≠ homOff (q := q) hOp y hy := by
  let hOx : O ≠ x := fun e ↦ hx (e ▸ mem_lineOf_left hOp)
  let hOy : O ≠ y := fun e ↦ hy (e ▸ mem_lineOf_left hOp)
  let hpx : p ≠ x := fun e ↦ hx (e ▸ mem_lineOf_right hOp)
  let hpy : p ≠ y := fun e ↦ hy (e ▸ mem_lineOf_right hOp)
  by_cases hyx : y ∈ lineOf L hOx
  · intro heq
    have hz_ne_q : homOff (q := q) hOp x hx ≠ q := fun e ↦
      homOff_notMem hOp hOq hq hx (e.symm ▸ hq)
    have hpar_eq : parallelThrough q (directionOf P (lineOf L hpx)) =
        parallelThrough q (directionOf P (lineOf L hpy)) :=
      (PartialLinear.eq_or_eq (homOff_mem_par hOp hx) (mem_parallelThrough q _)
        (heq ▸ homOff_mem_par hOp hy) (mem_parallelThrough q _)).resolve_left hz_ne_q
    have hdir : directionOf P (lineOf L hpx) = directionOf P (lineOf L hpy) := by
      rw [← directionOf_parallelThrough q (directionOf P (lineOf L hpx)), hpar_eq,
        directionOf_parallelThrough]
    have hl_eq : lineOf L hpx = lineOf L hpy :=
      eq_of_parallel_of_mem (directionOf_eq_iff.mp hdir) (mem_lineOf_left hpx) (mem_lineOf_left hpy)
    have hpx_ne_Ox : lineOf L hpx ≠ lineOf L hOx := fun hl ↦
      hx ((eq_lineOf (h := hOp) (mem_lineOf_left hOx) (hl ▸ mem_lineOf_left hpx)) ▸
        mem_lineOf_right hOx)
    exact hxy (eq_of_mem_two_ne_lines hpx_ne_Ox
      (mem_lineOf_right hpx) (hl_eq ▸ mem_lineOf_right hpy) (mem_lineOf_right hOx) hyx)
  · have hl_ne : lineOf L hOx ≠ lineOf L hOy := fun h ↦ hyx (h ▸ mem_lineOf_right hOy)
    exact ne_of_mem_ne_lines (mem_lineOf_left hOx) (mem_lineOf_left hOy) hl_ne
      (homOff_mem_lineOx hOp hx) (homOff_mem_lineOx hOp hy) (homOff_ne_O hOp hOq hq hx)

private lemma homOff_parallel [IsDesarguesian P L] {O p q : P}
    (hOp : O ≠ p) (hOq : O ≠ q) (hq : q ∈ lineOf L hOp) (hpq : p ≠ q)
    {x y : P} (hx : x ∉ lineOf L hOp) (hy : y ∉ lineOf L hOp) (hxy : x ≠ y) :
    Parallel P (lineOf L (homOff_ne hOp hOq hq hx hy hxy)) (lineOf L hxy) := by
  let hOx : O ≠ x := fun e ↦ hx (e ▸ mem_lineOf_left hOp)
  let hOy : O ≠ y := fun e ↦ hy (e ▸ mem_lineOf_left hOp)
  let hpx : p ≠ x := fun e ↦ hx (e ▸ mem_lineOf_right hOp)
  let hpy : p ≠ y := fun e ↦ hy (e ▸ mem_lineOf_right hOp)
  by_cases hyx : y ∈ lineOf L hOx
  · have hlOy : lineOf L hOy = lineOf L hOx := (eq_lineOf (mem_lineOf_left hOx) hyx).symm
    have hlxy : lineOf L hxy = lineOf L hOx := (eq_lineOf (mem_lineOf_right hOx) hyx).symm
    have hlf : lineOf L (homOff_ne hOp hOq hq hx hy hxy) = lineOf L hOx :=
      (eq_lineOf (homOff_mem_lineOx hOp hx) (hlOy ▸ homOff_mem_lineOx hOp hy)).symm
    rw [hlf, hlxy]
  · have hlAB : lineOf L hOx ≠ lineOf L hOp := fun h ↦ hx (h ▸ mem_lineOf_right hOx)
    have hlAC : lineOf L hOx ≠ lineOf L hOy := fun h ↦ hyx (h ▸ mem_lineOf_right hOy)
    have hlBC : lineOf L hOp ≠ lineOf L hOy := fun h ↦ hy (h ▸ mem_lineOf_right hOy)
    exact desargues_concurrent_lineOf
      (mem_lineOf_left hOx) (mem_lineOf_left hOp) (mem_lineOf_left hOy)
      hlAB hlAC hlBC
      (mem_lineOf_right hOx) (homOff_mem_lineOx hOp hx) hOx.symm (homOff_ne_O hOp hOq hq hx)
      (mem_lineOf_right hOp) hq hpq
      (mem_lineOf_right hOy) (homOff_mem_lineOx hOp hy) hOy.symm (homOff_ne_O hOp hOq hq hy)
      ⟨mem_lineOf_right hpx, mem_lineOf_left hpx⟩
      ⟨homOff_mem_par hOp hx, mem_parallelThrough q _⟩
      ⟨mem_lineOf_left hpy, mem_lineOf_right hpy⟩
      ⟨mem_parallelThrough q _, homOff_mem_par hOp hy⟩
      (directionOf_eq_iff.mp (directionOf_parallelThrough q _).symm)
      (directionOf_eq_iff.mp (directionOf_parallelThrough q _).symm)
      hxy (homOff_ne hOp hOq hq hx hy hxy)

private lemma homOn_not_parallel {O p q r : P} (hOp : O ≠ p) (hr : r ∉ lineOf L hOp)
    {x : P} (hx : x ∈ lineOf L hOp) :
    ¬ Parallel P (lineOf L hOp) (parallelThrough (homOff (q := q) hOp r hr)
      (directionOf P (lineOf L (show r ≠ x from fun e ↦ hr (e ▸ hx))))) := by
  have hxr : x ≠ r := fun e ↦ hr (e ▸ hx)
  have hnp : ¬ Parallel P (lineOf L hxr.symm) (lineOf L hOp) := by
    rw [lineOf_comm hxr.symm]; exact not_parallel_lineOf_notMem hx hr
  exact fun hpar ↦ not_parallel_parallelThrough_left hnp _ hpar.symm

private noncomputable def homOn {O p q : P} (hOp : O ≠ p)
    (r : P) (hr : r ∉ lineOf L hOp) (x : P) (hx : x ∈ lineOf L hOp) : P :=
  AffinePlane.interPoint (homOn_not_parallel (q := q) hOp hr hx)

private lemma homOn_mem {O p q r : P} (hOp : O ≠ p) (hr : r ∉ lineOf L hOp)
    {x : P} (hx : x ∈ lineOf L hOp) : homOn (q := q) hOp r hr x hx ∈ lineOf L hOp :=
  AffinePlane.interPoint_mem_left _

private lemma homOn_mem_par {O p q r : P} (hOp : O ≠ p) (hr : r ∉ lineOf L hOp)
    {x : P} (hx : x ∈ lineOf L hOp) :
    homOn (q := q) hOp r hr x hx ∈ parallelThrough (homOff (q := q) hOp r hr)
      (directionOf P (lineOf L (show r ≠ x from fun e ↦ hr (e ▸ hx)))) :=
  AffinePlane.interPoint_mem_right _

private lemma homOn_O {O p q r : P} (hOp : O ≠ p) (hr : r ∉ lineOf L hOp) :
    homOn (q := q) hOp r hr O (mem_lineOf_left hOp) = O := by
  symm; rw [homOn, AffinePlane.eq_interPoint_iff]
  refine ⟨mem_lineOf_left hOp, ?_⟩
  let hOr : O ≠ r := fun e ↦ hr (e ▸ mem_lineOf_left hOp)
  have hl : lineOf L hOr = parallelThrough (homOff (q := q) hOp r hr)
      (directionOf P (lineOf L hOr.symm)) :=
    eq_parallelThrough_iff.mpr ⟨homOff_mem_lineOx hOp hr, by rw [lineOf_comm hOr.symm]⟩
  exact hl ▸ mem_lineOf_left hOr

private lemma homOn_p {O p q r : P} (hOp : O ≠ p) (hq : q ∈ lineOf L hOp)
    (hr : r ∉ lineOf L hOp) :
    homOn (q := q) hOp r hr p (mem_lineOf_right hOp) = q := by
  symm; rw [homOn, AffinePlane.eq_interPoint_iff]
  refine ⟨hq, ?_⟩
  let hpr : p ≠ r := fun e ↦ hr (e ▸ mem_lineOf_right hOp)
  have hl : parallelThrough q (directionOf P (lineOf L hpr)) =
      parallelThrough (homOff (q := q) hOp r hr) (directionOf P (lineOf L hpr.symm)) :=
    eq_parallelThrough_iff.mpr ⟨homOff_mem_par hOp hr, by
      rw [directionOf_parallelThrough, lineOf_comm hpr.symm]⟩
  exact hl ▸ mem_parallelThrough q _

private lemma homOn_ne_O {O p q r : P} (hOp : O ≠ p) (hOq : O ≠ q) (hq : q ∈ lineOf L hOp)
    (hr : r ∉ lineOf L hOp) {x : P} (hx : x ∈ lineOf L hOp) (hxO : x ≠ O) :
    homOn (q := q) hOp r hr x hx ≠ O := by
  intro heq
  let hOr : O ≠ r := fun e ↦ hr (e ▸ mem_lineOf_left hOp)
  let hrx : r ≠ x := fun e ↦ hr (e ▸ hx)
  have hO_par : O ∈ parallelThrough (homOff (q := q) hOp r hr) (directionOf P (lineOf L hrx)) := by
    have h := homOn_mem_par (q := q) hOp hr hx; rwa [heq] at h
  have hl_par : parallelThrough (homOff (q := q) hOp r hr) (directionOf P (lineOf L hrx)) =
      lineOf L hOr :=
    (PartialLinear.eq_or_eq (mem_parallelThrough _ _) hO_par (homOff_mem_lineOx hOp hr)
      (mem_lineOf_left hOr)).resolve_left (homOff_ne_O hOp hOq hq hr)
  have hdir : directionOf P (lineOf L hrx) = directionOf P (lineOf L hOr) := by
    rw [← directionOf_parallelThrough (homOff (q := q) hOp r hr) (directionOf P (lineOf L hrx)),
      hl_par]
  have hl_eq : lineOf L hrx = lineOf L hOr :=
    eq_of_parallel_of_mem (directionOf_eq_iff.mp hdir) (mem_lineOf_left hrx) (mem_lineOf_right hOr)
  have hl_ne : lineOf L hOp ≠ lineOf L hOr := fun h ↦ hr (h ▸ mem_lineOf_right hOr)
  exact hxO (eq_of_mem_two_ne_lines hl_ne hx (mem_lineOf_left hOp)
    (hl_eq ▸ mem_lineOf_right hrx) (mem_lineOf_left hOr))

private lemma homOn_off_parallel_notMem [IsDesarguesian P L] {O p q r : P}
    (hOp : O ≠ p) (hOq : O ≠ q) (hq : q ∈ lineOf L hOp) (hpq : p ≠ q)
    (hr : r ∉ lineOf L hOp) {x s : P} (hx : x ∈ lineOf L hOp) (hxO : x ≠ O)
    (hs : s ∉ lineOf L hOp)
    (hsr : s ∉ lineOf L (show O ≠ r from fun e ↦ hr (e ▸ mem_lineOf_left hOp))) :
    Parallel P
      (lineOf L (show homOn (q := q) hOp r hr x hx ≠ homOff (q := q) hOp s hs from
        fun e ↦ homOff_notMem hOp hOq hq hs (e ▸ homOn_mem hOp hr hx)))
      (lineOf L (show x ≠ s from fun e ↦ hs (e ▸ hx))) := by
  let hOr : O ≠ r := fun e ↦ hr (e ▸ mem_lineOf_left hOp)
  let hOs : O ≠ s := fun e ↦ hs (e ▸ mem_lineOf_left hOp)
  let hrx : r ≠ x := fun e ↦ hr (e ▸ hx)
  have hrs : r ≠ s := fun e ↦ hsr (e ▸ mem_lineOf_right hOr)
  have hlAB : lineOf L hOp ≠ lineOf L hOr := fun h ↦ hr (h ▸ mem_lineOf_right hOr)
  have hlAC : lineOf L hOp ≠ lineOf L hOs := fun h ↦ hs (h ▸ mem_lineOf_right hOs)
  have hlBC : lineOf L hOr ≠ lineOf L hOs := fun h ↦ hsr (h ▸ mem_lineOf_right hOs)
  exact desargues_concurrent_lineOf
    (mem_lineOf_left hOp) (mem_lineOf_left hOr) (mem_lineOf_left hOs)
    hlAB hlAC hlBC
    hx (homOn_mem hOp hr hx) hxO (homOn_ne_O hOp hOq hq hr hx hxO)
    (mem_lineOf_right hOr) (homOff_mem_lineOx hOp hr) (homOff_ne_self hOp hq hpq hr).symm
    (mem_lineOf_right hOs) (homOff_mem_lineOx hOp hs) hOs.symm (homOff_ne_O hOp hOq hq hs)
    ⟨mem_lineOf_right hrx, mem_lineOf_left hrx⟩
    ⟨homOn_mem_par hOp hr hx, mem_parallelThrough _ _⟩
    ⟨mem_lineOf_left hrs, mem_lineOf_right hrs⟩
    ⟨mem_lineOf_left (homOff_ne hOp hOq hq hr hs hrs),
      mem_lineOf_right (homOff_ne hOp hOq hq hr hs hrs)⟩
    (directionOf_eq_iff.mp (directionOf_parallelThrough _ _).symm)
    (homOff_parallel hOp hOq hq hpq hr hs hrs).symm
    (fun e ↦ hs (e ▸ hx))
    (fun e ↦ homOff_notMem hOp hOq hq hs (e ▸ homOn_mem hOp hr hx))

private lemma exists_point_off_two_lines {O : P} {l₁ l₂ : L} (h₁ : O ∈ l₁) (h₂ : O ∈ l₂) :
    ∃ t : P, t ∉ l₁ ∧ t ∉ l₂ := by
  obtain ⟨d₁, d₂, d₃, h12, h13, h23⟩ := AffinePlane.exists_three_directions (P := P) (L := L)
  have ⟨d', hd₁, hd₂⟩ : ∃ d' : Direction P L, d' ≠ directionOf P l₁ ∧ d' ≠ directionOf P l₂ := by
    by_cases e₁ : d₁ = directionOf P l₁ ∨ d₁ = directionOf P l₂
    · by_cases e₂ : d₂ = directionOf P l₁ ∨ d₂ = directionOf P l₂
      · refine ⟨d₃, fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases e₁ with h1 | h1 <;> rcases e₂ with h2 | h2
          · exact h12 (h1.trans h2.symm)
          · exact h13 (h1.trans h.symm)
          · exact h23 (h2.trans h.symm)
          · exact h12 (h1.trans h2.symm)
        · rcases e₁ with h1 | h1 <;> rcases e₂ with h2 | h2
          · exact h12 (h1.trans h2.symm)
          · exact h23 (h2.trans h.symm)
          · exact h13 (h1.trans h.symm)
          · exact h12 (h1.trans h2.symm)
      · push Not at e₂; exact ⟨d₂, e₂⟩
    · push Not at e₁; exact ⟨d₁, e₁⟩
  obtain ⟨a, b, hab, ha, hb⟩ := AffinePlane.exists_pair_mem_line (parallelThrough O d')
  have ⟨t, htO, ht_mem⟩ : ∃ t : P, t ≠ O ∧ t ∈ parallelThrough O d' := by
    by_cases haO : a = O
    · exact ⟨b, fun e ↦ hab (haO.trans e.symm), hb⟩
    · exact ⟨a, haO, ha⟩
  refine ⟨t, fun ht1 ↦ hd₁ ?_, fun ht2 ↦ hd₂ ?_⟩
  · have hl : parallelThrough O d' = l₁ :=
      (PartialLinear.eq_or_eq ht_mem (mem_parallelThrough O d') ht1 h₁).resolve_left htO
    rw [← directionOf_parallelThrough O d', hl]
  · have hl : parallelThrough O d' = l₂ :=
      (PartialLinear.eq_or_eq ht_mem (mem_parallelThrough O d') ht2 h₂).resolve_left htO
    rw [← directionOf_parallelThrough O d', hl]

private lemma homOn_off_parallel [IsDesarguesian P L] {O p q r : P}
    (hOp : O ≠ p) (hOq : O ≠ q) (hq : q ∈ lineOf L hOp) (hpq : p ≠ q)
    (hr : r ∉ lineOf L hOp) {x s : P} (hx : x ∈ lineOf L hOp) (hs : s ∉ lineOf L hOp) :
    Parallel P
      (lineOf L (show homOn (q := q) hOp r hr x hx ≠ homOff (q := q) hOp s hs from
        fun e ↦ homOff_notMem hOp hOq hq hs (e ▸ homOn_mem hOp hr hx)))
      (lineOf L (show x ≠ s from fun e ↦ hs (e ▸ hx))) := by
  let hxs : x ≠ s := fun e ↦ hs (e ▸ hx)
  let hxs' : homOn (q := q) hOp r hr x hx ≠ homOff (q := q) hOp s hs :=
    fun e ↦ homOff_notMem hOp hOq hq hs (e ▸ homOn_mem hOp hr hx)
  rcases eq_or_ne O x with rfl | hOx
  · let hOs : O ≠ s := fun e ↦ hs (by rw [← e]; exact mem_lineOf_left hOp)
    have h1 : lineOf L hxs' = lineOf L hOs :=
      (eq_lineOf (by rw [homOn_O hOp hr]; exact mem_lineOf_left hOs)
        (homOff_mem_lineOx hOp hs)).symm
    rw [h1]
  have hxO : x ≠ O := hOx.symm
  rcases eq_or_ne r s with rfl | hrs_ne
  · let hrx : r ≠ x := fun e ↦ hs (e ▸ hx)
    have hl : parallelThrough (homOff (q := q) hOp r hr) (directionOf P (lineOf L hrx)) =
        lineOf L hxs' :=
      eq_lineOf (homOn_mem_par hOp hr hx) (mem_parallelThrough _ _)
    have hdir : directionOf P (lineOf L hxs') = directionOf P (lineOf L hxs) := by
      rw [← hl, directionOf_parallelThrough, lineOf_comm hrx]
    exact directionOf_eq_iff.mp hdir
  let hOr : O ≠ r := fun e ↦ hr (by rw [← e]; exact mem_lineOf_left hOp)
  by_cases hsr : s ∈ lineOf L hOr
  · obtain ⟨t, ht_l0, ht_Or⟩ :=
      exists_point_off_two_lines (mem_lineOf_left (L := L) hOp) (mem_lineOf_left (L := L) hOr)
    let hOt : O ≠ t := fun e ↦ ht_l0 (by rw [← e]; exact mem_lineOf_left hOp)
    let hOs : O ≠ s := fun e ↦ hs (by rw [← e]; exact mem_lineOf_left hOp)
    have hts : t ≠ s := fun e ↦ ht_Or (e ▸ hsr)
    have hxt : x ≠ t := fun e ↦ ht_l0 (e ▸ hx)
    have hxt' : homOn (q := q) hOp r hr x hx ≠ homOff (q := q) hOp t ht_l0 :=
      fun e ↦ homOff_notMem hOp hOq hq ht_l0 (e ▸ homOn_mem hOp hr hx)
    have hpar_xt := homOn_off_parallel_notMem hOp hOq hq hpq hr hx hxO ht_l0 ht_Or
    have hpar_ts := homOff_parallel hOp hOq hq hpq ht_l0 hs hts
    have hlOs_Or : lineOf L hOs = lineOf L hOr := (eq_lineOf (mem_lineOf_left hOr) hsr).symm
    have hlAB : lineOf L hOp ≠ lineOf L hOt := fun h ↦ ht_l0 (h ▸ mem_lineOf_right hOt)
    have hlAC : lineOf L hOp ≠ lineOf L hOs := fun h ↦ hs (h ▸ mem_lineOf_right hOs)
    have hlBC : lineOf L hOt ≠ lineOf L hOs := fun h ↦
      ht_Or (by rw [← hlOs_Or, ← h]; exact mem_lineOf_right hOt)
    exact desargues_concurrent_lineOf
      (mem_lineOf_left hOp) (mem_lineOf_left hOt) (mem_lineOf_left hOs)
      hlAB hlAC hlBC
      hx (homOn_mem hOp hr hx) hxO (homOn_ne_O hOp hOq hq hr hx hxO)
      (mem_lineOf_right hOt) (homOff_mem_lineOx hOp ht_l0)
      (homOff_ne_self hOp hq hpq ht_l0).symm
      (mem_lineOf_right hOs) (homOff_mem_lineOx hOp hs) hOs.symm (homOff_ne_O hOp hOq hq hs)
      ⟨mem_lineOf_left hxt, mem_lineOf_right hxt⟩
      ⟨mem_lineOf_left hxt', mem_lineOf_right hxt'⟩
      ⟨mem_lineOf_left hts, mem_lineOf_right hts⟩
      ⟨mem_lineOf_left (homOff_ne hOp hOq hq ht_l0 hs hts),
        mem_lineOf_right (homOff_ne hOp hOq hq ht_l0 hs hts)⟩
      hpar_xt.symm hpar_ts.symm hxs hxs'
  · exact homOn_off_parallel_notMem hOp hOq hq hpq hr hx hxO hs hsr

private noncomputable def homFun {O p q : P} (hOp : O ≠ p)
    (r : P) (hr : r ∉ lineOf L hOp) (x : P) : P := by
  classical exact if hx : x ∈ lineOf L hOp then homOn (q := q) hOp r hr x hx
    else homOff (q := q) hOp x hx

private lemma homFun_of_mem {O p q r : P} (hOp : O ≠ p) (hr : r ∉ lineOf L hOp)
    {x : P} (hx : x ∈ lineOf L hOp) :
    homFun (q := q) hOp r hr x = homOn (q := q) hOp r hr x hx := by
  unfold homFun; split_ifs; rfl

private lemma homFun_of_notMem {O p q r : P} (hOp : O ≠ p) (hr : r ∉ lineOf L hOp)
    {x : P} (hx : x ∉ lineOf L hOp) :
    homFun (q := q) hOp r hr x = homOff (q := q) hOp x hx := by
  unfold homFun; split_ifs; rfl

private lemma homFun_O {O p q r : P} (hOp : O ≠ p) (hr : r ∉ lineOf L hOp) :
    homFun (q := q) hOp r hr O = O := by
  rw [homFun_of_mem hOp hr (mem_lineOf_left hOp), homOn_O]

private lemma homFun_p {O p q r : P} (hOp : O ≠ p) (hq : q ∈ lineOf L hOp)
    (hr : r ∉ lineOf L hOp) :
    homFun (q := q) hOp r hr p = q := by
  rw [homFun_of_mem hOp hr (mem_lineOf_right hOp), homOn_p hOp hq hr]

private lemma homFun_injective {O p q r : P} (hOp : O ≠ p) (hOq : O ≠ q)
    (hq : q ∈ lineOf L hOp) (hr : r ∉ lineOf L hOp) :
    Function.Injective (homFun (q := q) hOp r hr) := by
  intro x y hxy
  by_contra hne
  by_cases hx : x ∈ lineOf L hOp <;> by_cases hy : y ∈ lineOf L hOp
  · rw [homFun_of_mem hOp hr hx, homFun_of_mem hOp hr hy] at hxy
    let hrx : r ≠ x := fun e ↦ hr (e ▸ hx)
    let hry : r ≠ y := fun e ↦ hr (e ▸ hy)
    have hz_ne_r' : homOn (q := q) hOp r hr x hx ≠ homOff (q := q) hOp r hr := fun e ↦
      homOff_notMem hOp hOq hq hr (e ▸ homOn_mem hOp hr hx)
    have hpar_eq : parallelThrough (homOff (q := q) hOp r hr) (directionOf P (lineOf L hrx)) =
        parallelThrough (homOff (q := q) hOp r hr) (directionOf P (lineOf L hry)) :=
      (PartialLinear.eq_or_eq (homOn_mem_par hOp hr hx) (mem_parallelThrough _ _)
        (hxy ▸ homOn_mem_par hOp hr hy) (mem_parallelThrough _ _)).resolve_left hz_ne_r'
    have hdir : directionOf P (lineOf L hrx) = directionOf P (lineOf L hry) := by
      rw [← directionOf_parallelThrough _ (directionOf P (lineOf L hrx)), hpar_eq,
        directionOf_parallelThrough]
    have hl_eq : lineOf L hrx = lineOf L hry :=
      eq_of_parallel_of_mem (directionOf_eq_iff.mp hdir) (mem_lineOf_left hrx) (mem_lineOf_left hry)
    have hl_ne : lineOf L hrx ≠ lineOf L hOp := fun h ↦ hr (h ▸ mem_lineOf_left hrx)
    exact hne (eq_of_mem_two_ne_lines hl_ne
      (mem_lineOf_right hrx) (hl_eq ▸ mem_lineOf_right hry) hx hy)
  · rw [homFun_of_mem hOp hr hx, homFun_of_notMem hOp hr hy] at hxy
    exact homOff_notMem hOp hOq hq hy (hxy ▸ homOn_mem hOp hr hx)
  · rw [homFun_of_notMem hOp hr hx, homFun_of_mem hOp hr hy] at hxy
    exact homOff_notMem hOp hOq hq hx (hxy ▸ homOn_mem hOp hr hy)
  · rw [homFun_of_notMem hOp hr hx, homFun_of_notMem hOp hr hy] at hxy
    exact homOff_ne hOp hOq hq hx hy hne hxy

private lemma homFun_parallel [IsDesarguesian P L] {O p q r : P}
    (hOp : O ≠ p) (hOq : O ≠ q) (hq : q ∈ lineOf L hOp) (hpq : p ≠ q)
    (hr : r ∉ lineOf L hOp) {x y : P} (hxy : x ≠ y) :
    Parallel P (lineOf L ((homFun_injective hOp hOq hq hr).ne hxy)) (lineOf L hxy) := by
  by_cases hx : x ∈ lineOf L hOp <;> by_cases hy : y ∈ lineOf L hOp
  · have hl1 : lineOf L ((homFun_injective hOp hOq hq hr).ne hxy) = lineOf L hOp :=
      (eq_lineOf (homFun_of_mem hOp hr hx ▸ homOn_mem hOp hr hx)
        (homFun_of_mem hOp hr hy ▸ homOn_mem hOp hr hy)).symm
    have hl2 : lineOf L hxy = lineOf L hOp := (eq_lineOf hx hy).symm
    rw [hl1, hl2]
  · have h := homOn_off_parallel hOp hOq hq hpq hr hx hy
    have hl : lineOf L ((homFun_injective hOp hOq hq hr).ne hxy) =
        lineOf L (show homOn (q := q) hOp r hr x hx ≠ homOff (q := q) hOp y hy from
          fun e ↦ homOff_notMem hOp hOq hq hy (e ▸ homOn_mem hOp hr hx)) :=
      eq_lineOf
        (by rw [← homFun_of_mem (q := q) hOp hr hx]; exact mem_lineOf_left _)
        (by rw [← homFun_of_notMem (q := q) hOp hr hy]; exact mem_lineOf_right _)
    rw [hl]; exact h
  · have h := homOn_off_parallel hOp hOq hq hpq hr hy hx
    have hl1 : lineOf L ((homFun_injective hOp hOq hq hr).ne hxy) =
        lineOf L (show homOn (q := q) hOp r hr y hy ≠ homOff (q := q) hOp x hx from
          fun e ↦ homOff_notMem hOp hOq hq hx (e ▸ homOn_mem hOp hr hy)) :=
      eq_lineOf
        (by rw [← homFun_of_mem (q := q) hOp hr hy]; exact mem_lineOf_right _)
        (by rw [← homFun_of_notMem (q := q) hOp hr hx]; exact mem_lineOf_left _)
    rw [hl1, lineOf_comm hxy]; exact h
  · have h := homOff_parallel hOp hOq hq hpq hx hy hxy
    have hl : lineOf L ((homFun_injective hOp hOq hq hr).ne hxy) =
        lineOf L (homOff_ne hOp hOq hq hx hy hxy) :=
      eq_lineOf
        (by rw [← homFun_of_notMem (q := q) hOp hr hx]; exact mem_lineOf_left _)
        (by rw [← homFun_of_notMem (q := q) hOp hr hy]; exact mem_lineOf_right _)
    rw [hl]; exact h

private lemma homFun_left_inv [IsDesarguesian P L] {O p q r : P}
    (hOp : O ≠ p) (hOq : O ≠ q) (hq : q ∈ lineOf L hOp) (hpq : p ≠ q)
    (hr : r ∉ lineOf L hOp) :
    let hr' : r ∉ lineOf L hOq := eq_lineOf (mem_lineOf_left hOp) hq ▸ hr
    ∀ x : P, homFun (q := p) hOq r hr' (homFun (q := q) hOp r hr x) = x := by
  intro hr'
  have hl0 : lineOf L hOp = lineOf L hOq := eq_lineOf (mem_lineOf_left hOp) hq
  have hp : p ∈ lineOf L hOq := hl0 ▸ mem_lineOf_right hOp
  have hoff_inv : ∀ {x : P} (hx : x ∉ lineOf L hOp),
      homFun (q := p) hOq r hr' (homFun (q := q) hOp r hr x) = x := by
    intro x hx
    have hfx_notMem : homOff (q := q) hOp x hx ∉ lineOf L hOq :=
      hl0 ▸ homOff_notMem hOp hOq hq hx
    rw [homFun_of_notMem hOp hr hx, homFun_of_notMem hOq hr' hfx_notMem]
    symm; rw [homOff, AffinePlane.eq_interPoint_iff]
    let hOx : O ≠ x := fun e ↦ hx (e ▸ mem_lineOf_left hOp)
    let hpx : p ≠ x := fun e ↦ hx (e ▸ mem_lineOf_right hOp)
    let hOfx : O ≠ homOff (q := q) hOp x hx := (homOff_ne_O hOp hOq hq hx).symm
    let hqfx : q ≠ homOff (q := q) hOp x hx :=
      fun e ↦ hfx_notMem (e ▸ mem_lineOf_right hOq)
    have hlOx : lineOf L hOx = lineOf L hOfx :=
      eq_lineOf (mem_lineOf_left hOx) (homOff_mem_lineOx hOp hx)
    have hlq : parallelThrough q (directionOf P (lineOf L hpx)) = lineOf L hqfx :=
      eq_lineOf (mem_parallelThrough q _) (homOff_mem_par hOp hx)
    have hdir : directionOf P (lineOf L hqfx) = directionOf P (lineOf L hpx) := by
      rw [← hlq, directionOf_parallelThrough]
    have hlpx : lineOf L hpx = parallelThrough p (directionOf P (lineOf L hqfx)) :=
      eq_parallelThrough_iff.mpr ⟨mem_lineOf_left hpx, hdir.symm⟩
    exact ⟨hlOx ▸ mem_lineOf_right hOx, hlpx ▸ mem_lineOf_right hpx⟩
  intro x
  by_cases hx : x ∈ lineOf L hOp
  · have hxr : x ≠ r := fun e ↦ hr (e ▸ hx)
    have hfx_mem : homFun (q := q) hOp r hr x ∈ lineOf L hOq :=
      hl0 ▸ (homFun_of_mem hOp hr hx ▸ homOn_mem hOp hr hx)
    have hgfx_mem : homFun (q := p) hOq r hr' (homFun (q := q) hOp r hr x) ∈ lineOf L hOp :=
      hl0.symm ▸ (homFun_of_mem hOq hr' hfx_mem ▸ homOn_mem hOq hr' hfx_mem)
    have hfr_inv : homFun (q := p) hOq r hr' (homFun (q := q) hOp r hr r) = r := hoff_inv hr
    have hpar1 := homFun_parallel hOp hOq hq hpq hr hxr
    have hpar2 := homFun_parallel hOq hOp hp hpq.symm hr'
      ((homFun_injective hOp hOq hq hr).ne hxr)
    let lg := lineOf L ((homFun_injective hOq hOp hp hr').ne
      ((homFun_injective hOp hOq hq hr).ne hxr))
    have hpar : Parallel P lg (lineOf L hxr) := hpar2.trans hpar1
    have hr_in : r ∈ lg := (congrArg (· ∈ lg) hfr_inv).mp (mem_lineOf_right _)
    have hl_eq : lg = lineOf L hxr := eq_of_parallel_of_mem hpar hr_in (mem_lineOf_right hxr)
    have hgfx_in : homFun (q := p) hOq r hr' (homFun (q := q) hOp r hr x) ∈ lineOf L hxr :=
      hl_eq ▸ mem_lineOf_left _
    have hl_ne : lineOf L hxr ≠ lineOf L hOp := fun h ↦ hr (h ▸ mem_lineOf_right hxr)
    exact eq_of_mem_two_ne_lines hl_ne hgfx_in (mem_lineOf_left hxr) hgfx_mem hx
  · exact hoff_inv hx

/-- In a Desarguesian affine plane, for any center `O` and points `p ≠ O`, `q ≠ O` collinear with
`O`, there exists an affine dilatation fixing `O` and mapping `p` to `q`. -/
theorem exists_homothety [IsDesarguesian P L] {O p q : P}
    (hOp : O ≠ p) (hOq : O ≠ q) (hq : q ∈ lineOf L hOp) :
    ∃ δ : AffineDilatation P L, δ O = O ∧ δ p = q := by
  rcases eq_or_ne p q with rfl | hpq
  · exact ⟨1, AffineDilatation.one_apply O, AffineDilatation.one_apply p⟩
  · obtain ⟨r, hr⟩ := Nondegenerate.exists_point (P := P) (lineOf L hOp)
    have hp : p ∈ lineOf L hOq := eq_lineOf (mem_lineOf_left hOp) hq ▸ mem_lineOf_right hOp
    have hr' : r ∉ lineOf L hOq := eq_lineOf (mem_lineOf_left hOp) hq ▸ hr
    let e : P ≃ P :=
      { toFun := homFun (q := q) hOp r hr
        invFun := homFun (q := p) hOq r hr'
        left_inv := homFun_left_inv hOp hOq hq hpq hr
        right_inv := homFun_left_inv hOq hOp hp hpq.symm hr' }
    refine ⟨⟨e, fun {x y} hxy ↦ ?_⟩, homFun_O hOp hr, homFun_p hOp hq hr⟩
    exact homFun_parallel hOp hOq hq hpq hr hxy

/-- In a Desarguesian affine plane, for any center `O` and points `p ≠ O`, `q ≠ O` collinear with
`O`, there exists a unique affine dilatation fixing `O` and mapping `p` to `q`. -/
theorem existsUnique_homothety [IsDesarguesian P L] {O p q : P}
    (hOp : O ≠ p) (hOq : O ≠ q) (hq : q ∈ lineOf L hOp) :
    ∃! δ : AffineDilatation P L, δ O = O ∧ δ p = q := by
  obtain ⟨δ, hδO, hδp⟩ := exists_homothety hOp hOq hq
  exact ⟨δ, ⟨hδO, hδp⟩, fun δ' ⟨hδ'O, hδ'p⟩ ↦
    AffineDilatation.eq_of_apply_eq_of_ne hOp (hδ'O.trans hδO.symm) (hδ'p.trans hδp.symm)⟩

end Homothety

end Configuration

end
