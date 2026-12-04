module

public import PaperLib.Combinatorics.Configuration.AffineDilatation

/-!
# Translations in Desarguesian Affine Planes

Proves the existence and uniqueness of translations sending any point `p` to any point `q` in a
Desarguesian combinatorial affine plane (`Configuration.AffinePlane`,
`Configuration.IsDesarguesian`), following Artin's geometric construction, under standard Lean
axioms.

## Main declarations

- `Configuration.exists_translation`: in a Desarguesian affine plane, for any two points `p` and `q`
  there exists a translation `τ : AffineDilatation P L` sending `p` to `q`.
- `Configuration.existsUnique_translation`: in a Desarguesian affine plane, for any two points `p`
  and `q` there exists a unique translation `τ : AffineDilatation P L` sending `p` to `q`.
-/

public section

namespace Configuration

section DesarguesTranslation

variable {P L : Type*} [Membership P L] [AffinePlane P L]

private lemma parallel_parallelThrough (x : P) (l : L) :
    Parallel P (parallelThrough x (directionOf P l)) l :=
  directionOf_eq_iff.mp (directionOf_parallelThrough x (directionOf P l))

private lemma parallelThrough_eq_of_mem {x y : P} {d : Direction P L}
    (hy : y ∈ parallelThrough x d) : parallelThrough y d = parallelThrough x d :=
  (eq_parallelThrough_iff.mpr ⟨hy, directionOf_parallelThrough x d⟩).symm

private lemma parallelThrough_eq_self {x : P} {l : L} (hx : x ∈ l) :
    parallelThrough x (directionOf P l) = l :=
  (eq_parallelThrough_iff.mpr ⟨hx, rfl⟩).symm

omit [AffinePlane P L] in
private lemma notMem_of_parallel_ne {l₁ l₂ : L} (hpar : Parallel P l₁ l₂) (hne : l₁ ≠ l₂)
    {x : P} (hx : x ∈ l₁) : x ∉ l₂ :=
  fun hx₂ ↦ hne (hpar.eq_of_mem hx hx₂)

private lemma lineOf_congr {a b a' b' : P} (hab : a ≠ b) (hab' : a' ≠ b')
    (ha : a = a') (hb : b = b') : lineOf L hab = lineOf L hab' := by
  subst ha; subst hb; rfl

private lemma parallel_of_desargues_parallel [IsDesarguesian P L]
    {A B C A' B' C' : P} {lAA' lBB' lCC' lAB lA'B' lBC lB'C' : L}
    (hA : A ∈ lAA') (hA' : A' ∈ lAA') (hB : B ∈ lBB') (hB' : B' ∈ lBB')
    (hC : C ∈ lCC') (hC' : C' ∈ lCC')
    (hAB_A : A ∈ lAB) (hAB_B : B ∈ lAB) (hA'B'_A' : A' ∈ lA'B') (hA'B'_B' : B' ∈ lA'B')
    (hBC_B : B ∈ lBC) (hBC_C : C ∈ lBC) (hB'C'_B' : B' ∈ lB'C') (hB'C'_C' : C' ∈ lB'C')
    (hBB' : B ≠ B') (hparAB : Parallel P lAB lA'B') (hparBC : Parallel P lBC lB'C')
    (h12 : lAA' ≠ lBB') (h13 : lAA' ≠ lCC') (h23 : lBB' ≠ lCC')
    (hp12 : Parallel P lAA' lBB') (hp23 : Parallel P lBB' lCC')
    (hAC : A ≠ C) (hA'C' : A' ≠ C') :
    Parallel P (lineOf L hAC) (lineOf L hA'C') := by
  by_cases hleq : lineOf L hAC = lineOf L hA'C'
  · exact hleq ▸ Parallel.refl _
  · have hp13 : Parallel P lAA' lCC' := hp12.trans hp23
    have hlAB : lAB ≠ lA'B' := fun e ↦
      h12 (hp12.eq_of_mem hA
        (((PartialLinear.eq_or_eq hAB_B (e ▸ hA'B'_B') hB hB').resolve_left hBB') ▸ hAB_A))
    have hlBC : lBC ≠ lB'C' := fun e ↦
      h23 (hp23.eq_of_mem
        (((PartialLinear.eq_or_eq hBC_B (e ▸ hB'C'_B') hB hB').resolve_left hBB') ▸ hBC_C) hC)
    have h14 : lAA' ≠ lineOf L hAC := fun e ↦
      notMem_of_parallel_ne hp13 h13 (e ▸ mem_lineOf_right hAC) hC
    have h24 : lBB' ≠ lineOf L hAC := fun e ↦
      notMem_of_parallel_ne hp12 h12 hA (e ▸ mem_lineOf_left hAC)
    have h34 : lCC' ≠ lineOf L hAC := fun e ↦
      notMem_of_parallel_ne hp13 h13 hA (e ▸ mem_lineOf_left hAC)
    have h15 : lAA' ≠ lineOf L hA'C' := fun e ↦
      notMem_of_parallel_ne hp13 h13 (e ▸ mem_lineOf_right hA'C') hC'
    have h25 : lBB' ≠ lineOf L hA'C' := fun e ↦
      notMem_of_parallel_ne hp12 h12 hA' (e ▸ mem_lineOf_left hA'C')
    have h35 : lCC' ≠ lineOf L hA'C' := fun e ↦
      notMem_of_parallel_ne hp13 h13 hA' (e ▸ mem_lineOf_left hA'C')
    apply IsDesarguesian.desargues (A := A) (B := B) (C := C) (A' := A') (B' := B') (C' := C')
      (lAA' := lAA') (lBB' := lBB') (lCC' := lCC')
      (lAB := lAB) (lA'B' := lA'B') (lBC := lBC) (lB'C' := lB'C')
    rw [isDesarguesConfig_def]
    refine ⟨⟨hA, hA'⟩, ⟨hB, hB'⟩, ⟨hC, hC'⟩, ⟨hAB_A, hAB_B⟩, ⟨hA'B'_A', hA'B'_B'⟩,
      ⟨hBC_B, hBC_C⟩, ⟨hB'C'_B', hB'C'_C'⟩, ⟨mem_lineOf_left hAC, mem_lineOf_right hAC⟩,
      ⟨mem_lineOf_left hA'C', mem_lineOf_right hA'C'⟩, hAC, hA'C', hlAB, hlBC, ?_,
      hparAB, hparBC, Or.inl ⟨hp12, hp23⟩⟩
    simp [h12, h13, h23, h14, h24, h34, h15, h25, h35, hleq]

private lemma not_parallel_transOff {p q x : P} (hpq : p ≠ q) (hx : x ∉ lineOf L hpq) :
    ¬ Parallel P (parallelThrough x (directionOf P (lineOf L hpq)))
      (parallelThrough q (directionOf P (lineOf L
        (show p ≠ x from fun e ↦ hx (e ▸ mem_lineOf_left hpq))))) :=
  not_parallel_parallelThrough_parallelThrough
    (fun h ↦ not_parallel_lineOf_notMem (mem_lineOf_left hpq) hx (directionOf_eq_iff.mp h.symm))
    x q

private noncomputable def transOff {p q : P} (hpq : p ≠ q) (x : P) (hx : x ∉ lineOf L hpq) : P :=
  AffinePlane.interPoint (not_parallel_transOff hpq hx)

private lemma transOff_mem_parallel {p q x : P} (hpq : p ≠ q) (hx : x ∉ lineOf L hpq) :
    transOff hpq x hx ∈ parallelThrough x (directionOf P (lineOf L hpq)) :=
  AffinePlane.interPoint_mem_left (not_parallel_transOff hpq hx)

private lemma transOff_mem_side {p q x : P} (hpq : p ≠ q) (hx : x ∉ lineOf L hpq) :
    transOff hpq x hx ∈ parallelThrough q (directionOf P (lineOf L
      (show p ≠ x from fun e ↦ hx (e ▸ mem_lineOf_left hpq)))) :=
  AffinePlane.interPoint_mem_right (not_parallel_transOff hpq hx)

private lemma transOff_notMem {p q x : P} (hpq : p ≠ q) (hx : x ∉ lineOf L hpq) :
    transOff hpq x hx ∉ lineOf L hpq := fun hmem ↦
  hx (((parallel_parallelThrough x (lineOf L hpq)).eq_of_mem
    (transOff_mem_parallel hpq hx) hmem) ▸ mem_parallelThrough x _)

private lemma transOff_ne_self {p q x : P} (hpq : p ≠ q) (hx : x ∉ lineOf L hpq) :
    transOff hpq x hx ≠ x := fun hfix ↦ by
  have hpx : p ≠ x := fun e ↦ hx (e ▸ mem_lineOf_left hpq)
  have heq : parallelThrough q (directionOf P (lineOf L hpx)) = lineOf L hpx :=
    (parallel_parallelThrough q (lineOf L hpx)).eq_of_mem
      (by have h := transOff_mem_side hpq hx; rwa [hfix] at h) (mem_lineOf_right hpx)
  exact hx ((eq_lineOf (mem_lineOf_left hpx) (heq ▸ mem_parallelThrough q _) :
    lineOf L hpx = lineOf L hpq) ▸ mem_lineOf_right hpx)

private lemma transOff_ne_transOff {p q x y : P} (hpq : p ≠ q)
    (hx : x ∉ lineOf L hpq) (hy : y ∉ lineOf L hpq) (hxy : x ≠ y) :
    transOff hpq x hx ≠ transOff hpq y hy := by
  let l₀ := lineOf L hpq; let d₀ := directionOf P l₀
  by_cases hyx : y ∈ parallelThrough x d₀
  · intro heq
    have hpx : p ≠ x := fun e ↦ hx (e ▸ mem_lineOf_left hpq)
    have hpy : p ≠ y := fun e ↦ hy (e ▸ mem_lineOf_left hpq)
    have hqne : q ≠ transOff hpq x hx := fun e ↦ transOff_notMem hpq hx (e ▸ mem_lineOf_right hpq)
    have hm : parallelThrough q (directionOf P (lineOf L hpx)) =
        parallelThrough q (directionOf P (lineOf L hpy)) :=
      (PartialLinear.eq_or_eq (mem_parallelThrough q _) (transOff_mem_side hpq hx)
        (mem_parallelThrough q _) (by rw [heq]; exact transOff_mem_side hpq hy)).resolve_left hqne
    have hdir : directionOf P (lineOf L hpx) = directionOf P (lineOf L hpy) := by
      rw [← directionOf_parallelThrough q (directionOf P (lineOf L hpx)), hm,
        directionOf_parallelThrough]
    have hlpx : lineOf L hpx = lineOf L hpy :=
      (directionOf_eq_iff.mp hdir).eq_of_mem (mem_lineOf_left hpx) (mem_lineOf_left hpy)
    have hl : lineOf L hpx = parallelThrough x d₀ :=
      (PartialLinear.eq_or_eq (mem_lineOf_right hpx) (hlpx ▸ mem_lineOf_right hpy)
        (mem_parallelThrough x d₀) hyx).resolve_left hxy
    have hpar : parallelThrough x d₀ = l₀ :=
      (parallel_parallelThrough x l₀).eq_of_mem (hl ▸ mem_lineOf_left hpx) (mem_lineOf_left hpq)
    exact hx (Eq.mp (congrArg (x ∈ ·) hpar) (mem_parallelThrough x d₀))
  · intro heq
    have hpar := (parallel_parallelThrough x l₀).trans (parallel_parallelThrough y l₀).symm
    have hl := hpar.eq_of_mem (transOff_mem_parallel hpq hx) (heq ▸ transOff_mem_parallel hpq hy)
    exact hyx (hl ▸ mem_parallelThrough y d₀)

private lemma transOff_parallel [IsDesarguesian P L] {p q x y : P} (hpq : p ≠ q)
    (hx : x ∉ lineOf L hpq) (hy : y ∉ lineOf L hpq) (hxy : x ≠ y) :
    Parallel P (lineOf L (transOff_ne_transOff hpq hx hy hxy)) (lineOf L hxy) := by
  let l₀ := lineOf L hpq; let d₀ := directionOf P l₀
  let lx := parallelThrough x d₀; let ly := parallelThrough y d₀
  by_cases hyx : y ∈ lx
  · have hlxy : lx = lineOf L hxy := eq_lineOf (mem_parallelThrough x d₀) hyx
    have hy' : transOff hpq y hy ∈ lx :=
      Eq.mp (congrArg (transOff hpq y hy ∈ ·) (parallelThrough_eq_of_mem hyx))
        (transOff_mem_parallel hpq hy)
    rw [← (eq_lineOf (transOff_mem_parallel hpq hx) hy' :
      lx = lineOf L (transOff_ne_transOff hpq hx hy hxy)), ← hlxy]
  · have hpx : p ≠ x := fun e ↦ hx (e ▸ mem_lineOf_left hpq)
    have hpy : p ≠ y := fun e ↦ hy (e ▸ mem_lineOf_left hpq)
    exact (parallel_of_desargues_parallel
      (mem_parallelThrough x d₀) (transOff_mem_parallel hpq hx)
      (mem_lineOf_left hpq) (mem_lineOf_right hpq)
      (mem_parallelThrough y d₀) (transOff_mem_parallel hpq hy)
      (mem_lineOf_right hpx) (mem_lineOf_left hpx)
      (transOff_mem_side hpq hx) (mem_parallelThrough q _)
      (mem_lineOf_left hpy) (mem_lineOf_right hpy)
      (mem_parallelThrough q _) (transOff_mem_side hpq hy)
      hpq (parallel_parallelThrough q (lineOf L hpx)).symm
      (parallel_parallelThrough q (lineOf L hpy)).symm
      (fun e ↦ hx (Eq.mp (congrArg (x ∈ ·) e) (mem_parallelThrough x d₀)))
      (fun e ↦ hyx (Eq.mp (congrArg (y ∈ ·) e.symm) (mem_parallelThrough y d₀)))
      (fun e ↦ hy (Eq.mp (congrArg (y ∈ ·) e.symm) (mem_parallelThrough y d₀)))
      (parallel_parallelThrough x l₀) (parallel_parallelThrough y l₀).symm
      hxy (transOff_ne_transOff hpq hx hy hxy)).symm

private lemma not_parallel_transOn {p q r x : P} (hpq : p ≠ q)
    (hr : r ∉ lineOf L hpq) (hx : x ∈ lineOf L hpq) :
    ¬ Parallel P (lineOf L hpq)
      (parallelThrough (transOff hpq r hr) (directionOf P (lineOf L
        (show r ≠ x from fun e ↦ hr (e.symm ▸ hx))))) := by
  have hrx : r ≠ x := fun e ↦ hr (e.symm ▸ hx)
  have hnp := not_parallel_of_mem_of_notMem (mem_lineOf_right hrx) hx (mem_lineOf_left hrx) hr
  exact fun h ↦ not_parallel_parallelThrough_left hnp (transOff hpq r hr) h.symm

private noncomputable def transOn {p q : P} (hpq : p ≠ q) (r : P) (hr : r ∉ lineOf L hpq)
    (x : P) (hx : x ∈ lineOf L hpq) : P :=
  AffinePlane.interPoint (not_parallel_transOn hpq hr hx)

private lemma transOn_mem {p q r x : P} (hpq : p ≠ q)
    (hr : r ∉ lineOf L hpq) (hx : x ∈ lineOf L hpq) :
    transOn hpq r hr x hx ∈ lineOf L hpq :=
  AffinePlane.interPoint_mem_left (not_parallel_transOn hpq hr hx)

private lemma transOn_mem_side {p q r x : P} (hpq : p ≠ q)
    (hr : r ∉ lineOf L hpq) (hx : x ∈ lineOf L hpq) :
    transOn hpq r hr x hx ∈ parallelThrough (transOff hpq r hr) (directionOf P (lineOf L
      (show r ≠ x from fun e ↦ hr (e.symm ▸ hx)))) :=
  AffinePlane.interPoint_mem_right (not_parallel_transOn hpq hr hx)

private lemma transOn_apply_left {p q r : P} (hpq : p ≠ q) (hr : r ∉ lineOf L hpq) :
    transOn hpq r hr p (mem_lineOf_left hpq) = q := by
  symm; rw [transOn, AffinePlane.eq_interPoint_iff]
  refine ⟨mem_lineOf_right hpq, ?_⟩
  have hpr : p ≠ r := fun e ↦ hr (e ▸ mem_lineOf_left hpq)
  have hr' : transOff hpq r hr ∈ parallelThrough q (directionOf P (lineOf L hpr.symm)) := by
    rw [lineOf_comm hpr.symm]; exact transOff_mem_side hpq hr
  exact (parallelThrough_eq_of_mem hr').symm ▸ mem_parallelThrough q _

private lemma transOn_ne_self {p q r x : P} (hpq : p ≠ q)
    (hr : r ∉ lineOf L hpq) (hx : x ∈ lineOf L hpq) :
    transOn hpq r hr x hx ≠ x := fun hfix ↦ by
  have hrx : r ≠ x := fun e ↦ hr (e.symm ▸ hx)
  have heq : parallelThrough (transOff hpq r hr) (directionOf P (lineOf L hrx)) = lineOf L hrx :=
    (parallel_parallelThrough _ (lineOf L hrx)).eq_of_mem
      (by have h := transOn_mem_side hpq hr hx; rwa [hfix] at h) (mem_lineOf_right hrx)
  have hline : lineOf L hrx = parallelThrough r (directionOf P (lineOf L hpq)) :=
    (PartialLinear.eq_or_eq (heq ▸ mem_parallelThrough _ _) (mem_lineOf_left hrx)
      (transOff_mem_parallel hpq hr) (mem_parallelThrough r _)).resolve_left
      (transOff_ne_self hpq hr)
  exact hr (((parallel_parallelThrough r (lineOf L hpq)).eq_of_mem
    (hline ▸ mem_lineOf_right hrx) hx) ▸ mem_parallelThrough r _)

private lemma transOn_ne_transOn {p q r x y : P} (hpq : p ≠ q) (hr : r ∉ lineOf L hpq)
    (hx : x ∈ lineOf L hpq) (hy : y ∈ lineOf L hpq) (hxy : x ≠ y) :
    transOn hpq r hr x hx ≠ transOn hpq r hr y hy := fun heq ↦ by
  have hrx : r ≠ x := fun e ↦ hr (e.symm ▸ hx)
  have hry : r ≠ y := fun e ↦ hr (e.symm ▸ hy)
  have hr'ne : transOff hpq r hr ≠ transOn hpq r hr x hx :=
    fun e ↦ transOff_notMem hpq hr (e ▸ transOn_mem hpq hr hx)
  have hm : parallelThrough (transOff hpq r hr) (directionOf P (lineOf L hrx)) =
      parallelThrough (transOff hpq r hr) (directionOf P (lineOf L hry)) :=
    (PartialLinear.eq_or_eq (mem_parallelThrough _ _) (transOn_mem_side hpq hr hx)
      (mem_parallelThrough _ _) (by rw [heq]; exact transOn_mem_side hpq hr hy)).resolve_left hr'ne
  have hdir : directionOf P (lineOf L hrx) = directionOf P (lineOf L hry) := by
    rw [← directionOf_parallelThrough (transOff hpq r hr) (directionOf P (lineOf L hrx)), hm,
      directionOf_parallelThrough]
  have hlrx : lineOf L hrx = lineOf L hry :=
    (directionOf_eq_iff.mp hdir).eq_of_mem (mem_lineOf_left hrx) (mem_lineOf_left hry)
  have hl : lineOf L hrx = lineOf L hpq :=
    (PartialLinear.eq_or_eq (mem_lineOf_right hrx) (hlrx ▸ mem_lineOf_right hry) hx hy).resolve_left
      hxy
  exact hr (hl ▸ mem_lineOf_left hrx)

private lemma transOn_off_parallel_of_notMem [IsDesarguesian P L] {p q r x s : P} (hpq : p ≠ q)
    (hr : r ∉ lineOf L hpq) (hx : x ∈ lineOf L hpq) (hs : s ∉ lineOf L hpq)
    (hsr : s ∉ parallelThrough r (directionOf P (lineOf L hpq))) :
    Parallel P
      (lineOf L (show transOn hpq r hr x hx ≠ transOff hpq s hs from
        fun e ↦ transOff_notMem hpq hs (e ▸ transOn_mem hpq hr hx)))
      (lineOf L (show x ≠ s from fun e ↦ hs (e ▸ hx))) := by
  let l₀ := lineOf L hpq; let d₀ := directionOf P l₀
  have hrx : r ≠ x := fun e ↦ hr (e.symm ▸ hx)
  have hrs : r ≠ s := fun e ↦ hsr (e ▸ mem_parallelThrough r d₀)
  exact (parallel_of_desargues_parallel
    hx (transOn_mem hpq hr hx)
    (mem_parallelThrough r d₀) (transOff_mem_parallel hpq hr)
    (mem_parallelThrough s d₀) (transOff_mem_parallel hpq hs)
    (mem_lineOf_right hrx) (mem_lineOf_left hrx)
    (transOn_mem_side hpq hr hx) (mem_parallelThrough _ _)
    (mem_lineOf_left hrs) (mem_lineOf_right hrs)
    (mem_lineOf_left (transOff_ne_transOff hpq hr hs hrs))
    (mem_lineOf_right (transOff_ne_transOff hpq hr hs hrs))
    (transOff_ne_self hpq hr).symm
    (parallel_parallelThrough _ (lineOf L hrx)).symm
    (transOff_parallel hpq hr hs hrs).symm
    (fun e ↦ hr (Eq.mp (congrArg (r ∈ ·) e.symm) (mem_parallelThrough r d₀)))
    (fun e ↦ hs (Eq.mp (congrArg (s ∈ ·) e.symm) (mem_parallelThrough s d₀)))
    (fun e ↦ hsr (Eq.mp (congrArg (s ∈ ·) e.symm) (mem_parallelThrough s d₀)))
    (parallel_parallelThrough r l₀).symm
    ((parallel_parallelThrough r l₀).trans (parallel_parallelThrough s l₀).symm)
    (fun e ↦ hs (e ▸ hx))
    (fun e ↦ transOff_notMem hpq hs (e ▸ transOn_mem hpq hr hx))).symm

private lemma order_two_mem_base {p q r z : P} (hpq : p ≠ q) (hr : r ∉ lineOf L hpq)
    (hall : ∀ t : P, t ∈ lineOf L hpq ∨ t ∈ parallelThrough r (directionOf P (lineOf L hpq)))
    (hz : z ∈ lineOf L hpq) : z = p ∨ z = q := by
  let l₀ := lineOf L hpq; let d₀ := directionOf P l₀; let lr := parallelThrough r d₀
  have hpr : p ≠ r := fun e ↦ hr (e ▸ mem_lineOf_left hpq)
  have hqr : q ≠ r := fun e ↦ hr (e ▸ mem_lineOf_right hpq)
  have hnp_qr_pr : ¬ Parallel P (lineOf L hqr) (lineOf L hpr) := fun hpar ↦ by
    have heq := hpar.eq_of_mem (mem_lineOf_right hqr) (mem_lineOf_right hpr)
    have hl : lineOf L hpr = l₀ := eq_lineOf (mem_lineOf_left hpr) (heq ▸ mem_lineOf_left hqr)
    exact hr (Eq.mp (congrArg (r ∈ ·) hl) (mem_lineOf_right hpr))
  have hnp := not_parallel_parallelThrough_left hnp_qr_pr z
  let w := AffinePlane.interPoint hnp
  have hwm := AffinePlane.interPoint_mem_left hnp
  have hwpr := AffinePlane.interPoint_mem_right hnp
  rcases hall w with hwl₀ | hwlr
  · left
    have hwp : w = p :=
      (PartialLinear.eq_or_eq hwl₀ (mem_lineOf_left hpq) hwpr (mem_lineOf_left hpr)).resolve_right
        fun e ↦ hr (e ▸ mem_lineOf_right hpr)
    by_contra hzp
    have hm : parallelThrough z (directionOf P (lineOf L hqr)) = l₀ :=
      (PartialLinear.eq_or_eq (mem_parallelThrough z _) (Eq.mp (congrArg (· ∈ _) hwp) hwm)
        hz (mem_lineOf_left hpq)).resolve_left hzp
    have hl0 := (hm ▸ parallel_parallelThrough z (lineOf L hqr)).eq_of_mem
      (mem_lineOf_right hpq) (mem_lineOf_left hqr)
    exact hr (Eq.mp (congrArg (r ∈ ·) hl0.symm) (mem_lineOf_right hqr))
  · right
    have hlr_ne_l₀ : lr ≠ l₀ := fun e ↦ hr (Eq.mp (congrArg (r ∈ ·) e) (mem_parallelThrough r d₀))
    have hwr : w = r :=
      (PartialLinear.eq_or_eq hwpr (mem_lineOf_right hpr) hwlr
        (mem_parallelThrough r d₀)).resolve_right fun e ↦
          notMem_of_parallel_ne (parallel_parallelThrough r l₀) hlr_ne_l₀
            (Eq.mp (congrArg (p ∈ ·) e) (mem_lineOf_left hpr)) (mem_lineOf_left hpq)
    have hm := (parallel_parallelThrough z (lineOf L hqr)).eq_of_mem
      (Eq.mp (congrArg (· ∈ _) hwr) hwm) (mem_lineOf_right hqr)
    exact (PartialLinear.eq_or_eq hz (mem_lineOf_right hpq)
      (Eq.mp (congrArg (z ∈ ·) hm) (mem_parallelThrough z _))
      (mem_lineOf_left hqr)).resolve_right fun e ↦ hr (e ▸ mem_lineOf_right hqr)

private lemma order_two_mem_parallel {p q r z : P} (hpq : p ≠ q) (hr : r ∉ lineOf L hpq)
    (hall : ∀ t : P, t ∈ lineOf L hpq ∨ t ∈ parallelThrough r (directionOf P (lineOf L hpq)))
    (hz : z ∈ parallelThrough r (directionOf P (lineOf L hpq))) :
    z = r ∨ z = transOff hpq r hr := by
  let l₀ := lineOf L hpq; let d₀ := directionOf P l₀; let lr := parallelThrough r d₀
  have hpr : p ≠ r := fun e ↦ hr (e ▸ mem_lineOf_left hpq)
  have hnp : ¬ Parallel P (parallelThrough z (directionOf P (lineOf L hpr))) l₀ :=
    not_parallel_parallelThrough_left (not_parallel_lineOf_notMem (mem_lineOf_left hpq) hr) z
  have hwm := AffinePlane.interPoint_mem_left hnp
  rcases order_two_mem_base hpq hr hall (AffinePlane.interPoint_mem_right hnp) with hwp | hwq
  · left
    have hm := (parallel_parallelThrough z (lineOf L hpr)).eq_of_mem
      (Eq.mp (congrArg (· ∈ _) hwp) hwm) (mem_lineOf_left hpr)
    have hlr_ne_l₀ : lr ≠ l₀ := fun e ↦ hr (Eq.mp (congrArg (r ∈ ·) e) (mem_parallelThrough r d₀))
    exact (PartialLinear.eq_or_eq hz (mem_parallelThrough r d₀)
      (Eq.mp (congrArg (z ∈ ·) hm) (mem_parallelThrough z _))
      (mem_lineOf_right hpr)).resolve_right fun e ↦
        notMem_of_parallel_ne (parallel_parallelThrough r l₀) hlr_ne_l₀
          (Eq.mp (congrArg (p ∈ ·) e.symm) (mem_lineOf_left hpr)) (mem_lineOf_left hpq)
  · right
    have hpar := (parallel_parallelThrough z (lineOf L hpr)).trans
      (parallel_parallelThrough q (lineOf L hpr)).symm
    have hm := hpar.eq_of_mem (Eq.mp (congrArg (· ∈ _) hwq) hwm) (mem_parallelThrough q _)
    exact (AffinePlane.eq_interPoint_iff (not_parallel_transOff hpq hr)).mpr
      ⟨hz, Eq.mp (congrArg (z ∈ ·) hm) (mem_parallelThrough z _)⟩

private lemma transOn_off_parallel [IsDesarguesian P L] {p q r x s : P} (hpq : p ≠ q)
    (hr : r ∉ lineOf L hpq) (hx : x ∈ lineOf L hpq) (hs : s ∉ lineOf L hpq) :
    Parallel P
      (lineOf L (show transOn hpq r hr x hx ≠ transOff hpq s hs from
        fun e ↦ transOff_notMem hpq hs (e ▸ transOn_mem hpq hr hx)))
      (lineOf L (show x ≠ s from fun e ↦ hs (e ▸ hx))) := by
  let l₀ := lineOf L hpq; let d₀ := directionOf P l₀; let lr := parallelThrough r d₀
  have hxs : x ≠ s := fun e ↦ hs (e ▸ hx)
  have hxs' : transOn hpq r hr x hx ≠ transOff hpq s hs :=
    fun e ↦ transOff_notMem hpq hs (e ▸ transOn_mem hpq hr hx)
  by_cases hxp : x = p
  · subst hxp
    have hqmem : transOn hpq r hr x hx ∈ parallelThrough q (directionOf P (lineOf L hxs)) := by
      rw [transOn_apply_left hpq hr]; exact mem_parallelThrough q _
    exact (eq_lineOf hqmem (transOff_mem_side hpq hs) :
      parallelThrough q (directionOf P (lineOf L hxs)) = lineOf L hxs') ▸
      parallel_parallelThrough q (lineOf L hxs)
  by_cases hsr_eq : s = r
  · subst hsr_eq
    have hl : parallelThrough (transOff hpq s hs) (directionOf P (lineOf L hxs.symm)) =
        lineOf L hxs' := eq_lineOf (transOn_mem_side hpq hr hx) (mem_parallelThrough _ _)
    rw [← hl, lineOf_comm hxs]
    exact parallel_parallelThrough (transOff hpq s hs) (lineOf L hxs.symm)
  by_cases hsr : s ∉ lr
  · exact transOn_off_parallel_of_notMem hpq hr hx hs hsr
  · push Not at hsr
    by_cases hex : ∃ t : P, t ∉ l₀ ∧ t ∉ lr
    · obtain ⟨t, ht0, htr⟩ := hex
      have hts : t ≠ s := fun e ↦ htr (e ▸ hsr)
      have hxt : x ≠ t := fun e ↦ ht0 (e ▸ hx)
      have hxt' : transOn hpq r hr x hx ≠ transOff hpq t ht0 :=
        fun e ↦ transOff_notMem hpq ht0 (e ▸ transOn_mem hpq hr hx)
      exact (parallel_of_desargues_parallel
        hx (transOn_mem hpq hr hx)
        (mem_parallelThrough t d₀) (transOff_mem_parallel hpq ht0)
        (mem_parallelThrough s d₀) (transOff_mem_parallel hpq hs)
        (mem_lineOf_left hxt) (mem_lineOf_right hxt)
        (mem_lineOf_left hxt') (mem_lineOf_right hxt')
        (mem_lineOf_left hts) (mem_lineOf_right hts)
        (mem_lineOf_left (transOff_ne_transOff hpq ht0 hs hts))
        (mem_lineOf_right (transOff_ne_transOff hpq ht0 hs hts))
        (transOff_ne_self hpq ht0).symm
        (transOn_off_parallel_of_notMem hpq hr hx ht0 htr).symm
        (transOff_parallel hpq ht0 hs hts).symm
        (fun e ↦ ht0 (Eq.mp (congrArg (t ∈ ·) e.symm) (mem_parallelThrough t d₀)))
        (fun e ↦ hs (Eq.mp (congrArg (s ∈ ·) e.symm) (mem_parallelThrough s d₀)))
        (fun e ↦ htr (Eq.mp (congrArg (t ∈ ·) (e.trans (parallelThrough_eq_of_mem hsr)))
          (mem_parallelThrough t d₀)))
        (parallel_parallelThrough t l₀).symm
        ((parallel_parallelThrough t l₀).trans (parallel_parallelThrough s l₀).symm)
        hxs hxs').symm
    · have hall : ∀ t : P, t ∈ l₀ ∨ t ∈ lr := fun t ↦ by
        by_contra h; push Not at h; exact hex ⟨t, h.1, h.2⟩
      have hxq : x = q := (order_two_mem_base hpq hr hall hx).resolve_left hxp
      have hsr' : s = transOff hpq r hr :=
        (order_two_mem_parallel hpq hr hall hsr).resolve_left hsr_eq
      have htx : transOn hpq r hr x hx = p :=
        (order_two_mem_base hpq hr hall (transOn_mem hpq hr hx)).resolve_right
          (hxq ▸ transOn_ne_self hpq hr hx)
      have hts : transOff hpq s hs = r :=
        (order_two_mem_parallel hpq hr hall
          (Eq.mp (congrArg (transOff hpq s hs ∈ ·) (parallelThrough_eq_of_mem hsr))
            (transOff_mem_parallel hpq hs))).resolve_right (hsr' ▸ transOff_ne_self hpq hs)
      have hpr : p ≠ r := fun e ↦ hr (e ▸ mem_lineOf_left hpq)
      have hl2 : parallelThrough q (directionOf P (lineOf L hpr)) = lineOf L hxs :=
        eq_lineOf (by rw [hxq]; exact mem_parallelThrough q _)
          (by rw [hsr']; exact transOff_mem_side hpq hr)
      rw [lineOf_congr hxs' hpr htx hts, ← hl2]
      exact (parallel_parallelThrough q (lineOf L hpr)).symm

private noncomputable def transFun {p q : P} (hpq : p ≠ q) (r : P) (hr : r ∉ lineOf L hpq)
    (x : P) : P := by
  classical
  exact if hx : x ∈ lineOf L hpq then transOn hpq r hr x hx else transOff hpq x hx

private lemma transFun_of_mem {p q r x : P} (hpq : p ≠ q) (hr : r ∉ lineOf L hpq)
    (hx : x ∈ lineOf L hpq) : transFun hpq r hr x = transOn hpq r hr x hx := by
  unfold transFun; classical simp only [hx, ↓reduceDIte]

private lemma transFun_of_notMem {p q r x : P} (hpq : p ≠ q) (hr : r ∉ lineOf L hpq)
    (hx : x ∉ lineOf L hpq) : transFun hpq r hr x = transOff hpq x hx := by
  unfold transFun; classical simp only [hx, ↓reduceDIte]

private lemma transFun_ne_self {p q r : P} (hpq : p ≠ q) (hr : r ∉ lineOf L hpq) (x : P) :
    transFun hpq r hr x ≠ x := by
  by_cases hx : x ∈ lineOf L hpq
  · rw [transFun_of_mem hpq hr hx]; exact transOn_ne_self hpq hr hx
  · rw [transFun_of_notMem hpq hr hx]; exact transOff_ne_self hpq hx

private lemma transFun_injective {p q r : P} (hpq : p ≠ q) (hr : r ∉ lineOf L hpq) :
    Function.Injective (transFun hpq r hr) := by
  intro x y hxy; by_contra hne
  by_cases hx : x ∈ lineOf L hpq <;> by_cases hy : y ∈ lineOf L hpq
  · rw [transFun_of_mem hpq hr hx, transFun_of_mem hpq hr hy] at hxy
    exact transOn_ne_transOn hpq hr hx hy hne hxy
  · rw [transFun_of_mem hpq hr hx, transFun_of_notMem hpq hr hy] at hxy
    exact transOff_notMem hpq hy (hxy ▸ transOn_mem hpq hr hx)
  · rw [transFun_of_notMem hpq hr hx, transFun_of_mem hpq hr hy] at hxy
    exact transOff_notMem hpq hx (hxy.symm ▸ transOn_mem hpq hr hy)
  · rw [transFun_of_notMem hpq hr hx, transFun_of_notMem hpq hr hy] at hxy
    exact transOff_ne_transOff hpq hx hy hne hxy

private lemma transFun_parallel [IsDesarguesian P L] {p q r : P} (hpq : p ≠ q)
    (hr : r ∉ lineOf L hpq) {x y : P} (hxy : x ≠ y) :
    Parallel P (lineOf L ((transFun_injective hpq hr).ne hxy)) (lineOf L hxy) := by
  by_cases hx : x ∈ lineOf L hpq <;> by_cases hy : y ∈ lineOf L hpq
  · have hfx : transFun hpq r hr x ∈ lineOf L hpq := by
      rw [transFun_of_mem hpq hr hx]; exact transOn_mem hpq hr hx
    have hfy : transFun hpq r hr y ∈ lineOf L hpq := by
      rw [transFun_of_mem hpq hr hy]; exact transOn_mem hpq hr hy
    rw [(eq_lineOf hx hy).symm, (eq_lineOf hfx hfy).symm]
  · have hne' : transOn hpq r hr x hx ≠ transOff hpq y hy :=
      fun e ↦ transOff_notMem hpq hy (e ▸ transOn_mem hpq hr hx)
    rw [lineOf_congr ((transFun_injective hpq hr).ne hxy) hne'
      (transFun_of_mem hpq hr hx) (transFun_of_notMem hpq hr hy)]
    exact transOn_off_parallel hpq hr hx hy
  · have hne' : transOn hpq r hr y hy ≠ transOff hpq x hx :=
      fun e ↦ transOff_notMem hpq hx (e ▸ transOn_mem hpq hr hy)
    rw [lineOf_comm ((transFun_injective hpq hr).ne hxy),
      lineOf_congr ((transFun_injective hpq hr).ne hxy).symm hne'
        (transFun_of_mem hpq hr hy) (transFun_of_notMem hpq hr hx), lineOf_comm hxy]
    exact transOn_off_parallel hpq hr hy hx
  · rw [lineOf_congr ((transFun_injective hpq hr).ne hxy) (transOff_ne_transOff hpq hx hy hxy)
      (transFun_of_notMem hpq hr hx) (transFun_of_notMem hpq hr hy)]
    exact transOff_parallel hpq hx hy hxy

private lemma transFun_left_inv_off {p q r x : P} (hpq : p ≠ q) (hr : r ∉ lineOf L hpq)
    (hx : x ∉ lineOf L hpq) :
    transFun hpq.symm r (fun h ↦ hr (lineOf_comm (L := L) hpq ▸ h))
      (transFun hpq r hr x) = x := by
  have hr' : r ∉ lineOf L hpq.symm := fun h ↦ hr (lineOf_comm (L := L) hpq ▸ h)
  have hcomm : lineOf L hpq.symm = lineOf L hpq := (lineOf_comm hpq).symm
  have hfx : transFun hpq r hr x = transOff hpq x hx := transFun_of_notMem hpq hr hx
  have hfx_not : transFun hpq r hr x ∉ lineOf L hpq.symm := by
    rw [hcomm, hfx]; exact transOff_notMem hpq hx
  rw [transFun_of_notMem hpq.symm hr' hfx_not]
  symm; rw [transOff, AffinePlane.eq_interPoint_iff]
  constructor
  · have hmem : transFun hpq r hr x ∈ parallelThrough x (directionOf P (lineOf L hpq.symm)) := by
      rw [hcomm, hfx]; exact transOff_mem_parallel hpq hx
    exact (parallelThrough_eq_of_mem hmem).symm ▸ mem_parallelThrough x _
  · have hpx : p ≠ x := fun e ↦ hx (e ▸ mem_lineOf_left hpq)
    have hqfx : q ≠ transFun hpq r hr x := fun e ↦ hfx_not (e ▸ mem_lineOf_left hpq.symm)
    have hl : parallelThrough q (directionOf P (lineOf L hpx)) = lineOf L hqfx :=
      eq_lineOf (mem_parallelThrough q _) (by rw [hfx]; exact transOff_mem_side hpq hx)
    have hdir : directionOf P (lineOf L hqfx) = directionOf P (lineOf L hpx) := by
      rw [← hl, directionOf_parallelThrough]
    rw [hdir, parallelThrough_eq_self (mem_lineOf_left hpx)]
    exact mem_lineOf_right hpx

private lemma transFun_left_inv [IsDesarguesian P L] {p q r : P} (hpq : p ≠ q)
    (hr : r ∉ lineOf L hpq) (x : P) :
    transFun hpq.symm r (fun h ↦ hr (lineOf_comm (L := L) hpq ▸ h))
      (transFun hpq r hr x) = x := by
  by_cases hx : x ∈ lineOf L hpq
  · have hr' : r ∉ lineOf L hpq.symm := fun h ↦ hr (lineOf_comm (L := L) hpq ▸ h)
    have hcomm : lineOf L hpq.symm = lineOf L hpq := (lineOf_comm hpq).symm
    let f := transFun hpq r hr; let g := transFun hpq.symm r hr'
    have hfx_mem : f x ∈ lineOf L hpq.symm := by
      rw [hcomm]; change transFun hpq r hr x ∈ lineOf L hpq
      rw [transFun_of_mem hpq hr hx]; exact transOn_mem hpq hr hx
    have hgfx_mem : g (f x) ∈ lineOf L hpq := by
      rw [← hcomm]; change transFun hpq.symm r hr' (f x) ∈ lineOf L hpq.symm
      rw [transFun_of_mem hpq.symm hr' hfx_mem]; exact transOn_mem hpq.symm hr' hfx_mem
    have hxr : x ≠ r := fun e ↦ hr (e ▸ hx)
    have hfxfr : f x ≠ f r := (transFun_injective hpq hr).ne hxr
    have hgxgr : g (f x) ≠ g (f r) := (transFun_injective hpq.symm hr').ne hfxfr
    have hpar := (transFun_parallel hpq.symm hr' hfxfr).trans (transFun_parallel hpq hr hxr)
    have hrmem : r ∈ lineOf L hgxgr :=
      Eq.mp (congrArg (· ∈ lineOf L hgxgr) (transFun_left_inv_off hpq hr hr)) (mem_lineOf_right _)
    have hgfx_lxr : g (f x) ∈ lineOf L hxr :=
      (hpar.eq_of_mem hrmem (mem_lineOf_right hxr)) ▸ mem_lineOf_left hgxgr
    exact (PartialLinear.eq_or_eq hgfx_mem hx hgfx_lxr (mem_lineOf_left hxr)).resolve_right
      fun e ↦ hr (e ▸ mem_lineOf_right hxr)
  · exact transFun_left_inv_off hpq hr hx

end DesarguesTranslation

/-- In a Desarguesian affine plane, for any two points `p` and `q`, there exists a translation
sending `p` to `q`. -/
theorem exists_translation {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] (p q : P) :
    ∃ τ : AffineDilatation P L, τ.IsTranslation ∧ τ p = q := by
  rcases eq_or_ne p q with rfl | hpq
  · exact ⟨1, AffineDilatation.isTranslation_one, AffineDilatation.one_apply p⟩
  · obtain ⟨r, hr⟩ := Nondegenerate.exists_point (P := P) (lineOf L hpq)
    have hr' : r ∉ lineOf L hpq.symm := fun h ↦ hr (lineOf_comm (L := L) hpq ▸ h)
    let e : P ≃ P :=
      { toFun := transFun hpq r hr
        invFun := transFun hpq.symm r hr'
        left_inv := transFun_left_inv hpq hr
        right_inv := transFun_left_inv hpq.symm hr' }
    refine ⟨⟨e, fun h ↦ transFun_parallel hpq hr h⟩,
      (AffineDilatation.isTranslation_def _).mpr (Or.inr (transFun_ne_self hpq hr)), ?_⟩
    change transFun hpq r hr p = q
    rw [transFun_of_mem hpq hr (mem_lineOf_left hpq), transOn_apply_left]

/-- In a Desarguesian affine plane, for any two points `p` and `q`, there exists a unique
translation sending `p` to `q`. -/
theorem existsUnique_translation {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] (p q : P) :
    ∃! τ : AffineDilatation P L, τ.IsTranslation ∧ τ p = q := by
  obtain ⟨τ, hτ, hτp⟩ := exists_translation (L := L) p q
  exact ⟨τ, ⟨hτ, hτp⟩, fun σ ⟨hσ, hσp⟩ ↦
    AffineDilatation.translation_eq_of_apply_eq hσ hτ (hσp.trans hτp.symm)⟩

end Configuration

end
