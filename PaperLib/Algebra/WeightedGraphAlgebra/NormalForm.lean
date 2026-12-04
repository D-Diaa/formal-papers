module

public import PaperLib.Algebra.WeightedGraphAlgebra.NormalForm.Basis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Protected-Boundary Ideals, Occurrence Counts, and Complete Subgraph Embeddings

Downstream algebraic consequences of the Hazrat–Preusser normal-form basis theorem
(`PaperLib.Algebra.WeightedGraphAlgebra.NormalForm.Basis`) for weighted Leavitt path algebras
`Quiver.WeightedLeavittPathAlgebra k V w`:

1. **Protected-boundary nod-path theorems**:
   * Sandwich concatenation `Quiver.NodPath.eval_mul_eval_mul_eval_of_protected`;
   * Two-sided principal ideal characterization
     `Quiver.WeightedLeavittPathAlgebra.coe_twoSidedIdeal_span_singleton_nodPath`;
   * Doubled-length lower bound `Quiver.NodPath.eval_mul_mul_eval_mem_span_length`;
   * Non-overlapping occurrence count super-additivity
     `Quiver.NodPath.eval_mul_eval_mem_span_nonOverlappingCount`;
   * Suffix-preserving left multiplication and left-ideal characterization
     `Quiver.NodPath.eval_mul_eval_of_leftProtected`, `Quiver.NodPath.suffixSpan`,
     `Quiver.NodPath.mul_mem_suffixSpan`, `Quiver.NodPath.suffixSpan_eq_leftIdeal`.
2. **Complete weighted subgraph monomorphism**:
   `Quiver.FullSubquiver.inclHom` and `Quiver.FullSubquiver.inclHom_injective`.
3. **Non-vacuity and separation witnesses**:
   concrete positive and negative witnesses on `WeightedRoseQuiver 2` with weight `2` over `ℤ`.

## Main declarations
* Protected-boundary API: `Quiver.WeightedLeavittPathAlgebra.smul_mem_twoSidedIdeal`,
  `Quiver.NodPath.eval_mul_eval_mul_eval_of_protected`,
  `Quiver.WeightedLeavittPathAlgebra.coe_twoSidedIdeal_span_singleton_nodPath`,
  `Quiver.NodPath.eval_mul_mul_eval_mem_span_length`,
  `Quiver.NodPath.eval_mul_eval_mem_span_nonOverlappingCount`,
  `Quiver.NodPath.eval_mul_eval_of_leftProtected`, `Quiver.NodPath.suffixSpan`,
  `Quiver.NodPath.mul_mem_suffixSpan`, `Quiver.NodPath.suffixSpan_eq_leftIdeal`.
* Complete subquivers: `Quiver.FullSubquiver.inclHom`, `Quiver.FullSubquiver.inclHom_injective`.
* Witnesses: `Quiver.exists_isForbiddenPair_and_not_weightedRose2`,
  `Quiver.exists_protected_and_not_weightedRose2`, `Quiver.exists_nodPath_and_not_weightedRose2`,
  `Quiver.exists_isCompleteSubquiver_and_not`, `Quiver.nonOverlappingCount_witness`.
-/

public section

universe u v w

namespace Quiver

/-! ### 1. Protected-boundary nod-path theorems -/

section ProtectedBoundary

variable {k : Type w} [CommRing k] {V : Type u} [Quiver.{v} V] {w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+}
variable {spec : ∀ u : V, IsRegularVertex u → Star u}

private theorem mem_span_eval_nodPath
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u)
    {M : Submodule k (WeightedLeavittPathAlgebra k V w)}
    (h : ∀ p : NodPath V w spec, p.val.eval k ∈ M) (x : WeightedLeavittPathAlgebra k V w) :
    x ∈ M := by
  have htop := span_eval_nodPath_eq_top (k := k) spec hspec
  have hle : Submodule.span k (Set.range (fun p : NodPath V w spec ↦ p.val.eval k)) ≤ M := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact h p
  exact hle (htop.symm ▸ Submodule.mem_top)

/-- Every two-sided ideal of `WeightedLeavittPathAlgebra k V w` is closed under `k`-scalar
multiplication (via local units). -/
theorem WeightedLeavittPathAlgebra.smul_mem_twoSidedIdeal
    (I : TwoSidedIdeal (WeightedLeavittPathAlgebra k V w)) (c : k)
    {x : WeightedLeavittPathAlgebra k V w} (hx : x ∈ I) : c • x ∈ I := by
  obtain ⟨F, hL, _⟩ := exists_finsetVertexSum_mul_eq x
  rw [← hL, ← smul_mul_assoc]
  exact TwoSidedIdeal.mul_mem_left I (c • finsetVertexSum F) x hx

/-- Sandwich concatenation: if `p` is a nonempty nod-path with left-protected first letter and
right-protected last letter, then for any endpoint-compatible nod-paths `a` and `b`,
`(a ++ p) ++ b` is a nod-path whose evaluation equals `a.eval * p.eval * b.eval`. -/
theorem NodPath.eval_mul_eval_mul_eval_of_protected {p a b : NodPath V w spec}
    (hp : p.val.letters ≠ [])
    (hL : IsLeftProtected spec (p.val.letters.head hp))
    (hR : IsRightProtected spec (p.val.letters.getLast hp))
    (ha : a.val.tgt = p.val.src) (hb : p.val.tgt = b.val.src) :
    IsNodPath spec ((a.val.comp p.val ha).comp b.val ((DPath.comp_tgt a.val p.val ha).trans hb)) ∧
      a.val.eval k * p.val.eval k * b.val.eval k =
        ((a.val.comp p.val ha).comp b.val ((DPath.comp_tgt a.val p.val ha).trans hb)).eval k := by
  have hap : IsNodPath spec (a.val.comp p.val ha) :=
    (NodPath.compOfLeftProtected a p ha hp hL).property
  have hap_ne : (a.val.comp p.val ha).letters ≠ [] := by simp [hp]
  have hlast : (a.val.comp p.val ha).letters.getLast hap_ne = p.val.letters.getLast hp := by
    simp only [DPath.comp_letters]
    exact List.getLast_append_of_ne_nil _ hp
  have hb' : (a.val.comp p.val ha).tgt = b.val.src := (DPath.comp_tgt a.val p.val ha).trans hb
  have hapb : IsNodPath spec ((a.val.comp p.val ha).comp b.val hb') :=
    (isNodPath_comp_iff (a.val.comp p.val ha) b.val hb').mpr
      ⟨hap, b.property, fun _ _ ↦ (isRightProtected_iff spec _).mp (hlast ▸ hR) _⟩
  exact ⟨hapb, by rw [DPath.eval_comp, DPath.eval_comp]⟩

/-- Principal two-sided ideal of a protected nod-path: for a nonempty nod-path `p` with
left-protected first letter and right-protected last letter, `TwoSidedIdeal.span {p.val.eval k}`
equals (as a set) the `k`-linear span of `{q.val.eval k | p.val.letters <:+: q.val.letters}`. -/
theorem WeightedLeavittPathAlgebra.coe_twoSidedIdeal_span_singleton_nodPath
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u)
    {p : NodPath V w spec} (hp : p.val.letters ≠ [])
    (hL : IsLeftProtected spec (p.val.letters.head hp))
    (hR : IsRightProtected spec (p.val.letters.getLast hp)) :
    (TwoSidedIdeal.span ({p.val.eval k} : Set (WeightedLeavittPathAlgebra k V w)) :
      Set (WeightedLeavittPathAlgebra k V w)) =
    (Submodule.span k {x | ∃ q : NodPath V w spec,
      p.val.letters <:+: q.val.letters ∧ x = q.val.eval k} :
      Set (WeightedLeavittPathAlgebra k V w)) := by
  let M : Submodule k (WeightedLeavittPathAlgebra k V w) :=
    Submodule.span k {x | ∃ q : NodPath V w spec,
      p.val.letters <:+: q.val.letters ∧ x = q.val.eval k}
  have hmem_M : ∀ q : NodPath V w spec, p.val.letters <:+: q.val.letters → q.val.eval k ∈ M :=
    fun q hq ↦ Submodule.subset_span ⟨q, hq, rfl⟩
  have hsplit_infix : ∀ {q : NodPath V w spec}, p.val.letters <:+: q.val.letters →
      ∃ (q₁ q₃ : NodPath V w spec) (h₁ : q₁.val.tgt = p.val.src) (h₂ : p.val.tgt = q₃.val.src),
        q.val.eval k = q₁.val.eval k * p.val.eval k * q₃.val.eval k := by
    rintro q ⟨pre, suf, hq⟩
    have hq_eq : q.val.letters = pre ++ (p.val.letters ++ suf) := by
      rw [← hq, List.append_assoc]
    obtain ⟨q₁, q₂₃, h₁, _, hq₂₃, hq_eq₁⟩ := NodPath.exists_comp_of_letters_eq_append hq_eq
    obtain ⟨p', q₃, h₂, hp', _, hq_eq₂⟩ := NodPath.exists_comp_of_letters_eq_append hq₂₃
    have hp_eq : p' = p := Subtype.ext (DPath.ext_of_letters (hp' ▸ hp) hp')
    have h₁' : q₁.val.tgt = p.val.src := h₁.trans (by rw [hq_eq₂, DPath.comp_src, hp_eq])
    have h₂' : p.val.tgt = q₃.val.src := hp_eq ▸ h₂
    have hq_eval : q.val.eval k = q₁.val.eval k * p.val.eval k * q₃.val.eval k := by
      rw [hq_eq₁, DPath.eval_comp, hq_eq₂, DPath.eval_comp, hp_eq, mul_assoc]
    exact ⟨q₁, q₃, h₁', h₂', hq_eval⟩
  have hleft : ∀ (a : WeightedLeavittPathAlgebra k V w) {y}, y ∈ M → a * y ∈ M := by
    intro a y hy
    refine Submodule.span_induction (p := fun y _ ↦ a * y ∈ M) ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact M.add_mem h₁ h₂)
      (fun c _ _ h ↦ by rw [mul_smul_comm]; exact M.smul_mem c h) hy
    rintro _ ⟨q, hinf, rfl⟩
    obtain ⟨q₁, q₃, _, h₂, hq_eval⟩ := hsplit_infix hinf
    rw [hq_eval, ← mul_assoc, ← mul_assoc]
    let N : Submodule k (WeightedLeavittPathAlgebra k V w) :=
      { carrier := {z | z * p.val.eval k * q₃.val.eval k ∈ M}
        zero_mem' := by simp
        add_mem' := fun {z₁ z₂} hz₁ hz₂ ↦ by
          change (z₁ + z₂) * p.val.eval k * q₃.val.eval k ∈ M
          rw [add_mul, add_mul]; exact M.add_mem hz₁ hz₂
        smul_mem' := fun c z hz ↦ by
          change (c • z) * p.val.eval k * q₃.val.eval k ∈ M
          rw [smul_mul_assoc, smul_mul_assoc]; exact M.smul_mem c hz }
    exact mem_span_eval_nodPath hspec (M := N) (fun r ↦ by
      change r.val.eval k * p.val.eval k * q₃.val.eval k ∈ M
      by_cases hrt : r.val.tgt = p.val.src
      · obtain ⟨hnod, heval⟩ :=
          NodPath.eval_mul_eval_mul_eval_of_protected (k := k) hp hL hR hrt h₂
        rw [heval]
        exact hmem_M ⟨_, hnod⟩ ⟨r.val.letters, q₃.val.letters, by simp [List.append_assoc]⟩
      · rw [DPath.eval_mul_eval_of_ne hrt, zero_mul]; exact M.zero_mem) (a * q₁.val.eval k)
  have hright : ∀ {y} (b : WeightedLeavittPathAlgebra k V w), y ∈ M → y * b ∈ M := by
    intro y b hy
    refine Submodule.span_induction (p := fun y _ ↦ y * b ∈ M) ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact M.add_mem h₁ h₂)
      (fun c _ _ h ↦ by rw [smul_mul_assoc]; exact M.smul_mem c h) hy
    rintro _ ⟨q, hinf, rfl⟩
    obtain ⟨q₁, q₃, h₁, _, hq_eval⟩ := hsplit_infix hinf
    rw [hq_eval, mul_assoc (q₁.val.eval k * p.val.eval k)]
    let N : Submodule k (WeightedLeavittPathAlgebra k V w) :=
      { carrier := {z | q₁.val.eval k * p.val.eval k * z ∈ M}
        zero_mem' := by simp
        add_mem' := fun {z₁ z₂} hz₁ hz₂ ↦ by
          change q₁.val.eval k * p.val.eval k * (z₁ + z₂) ∈ M
          rw [mul_add]; exact M.add_mem hz₁ hz₂
        smul_mem' := fun c z hz ↦ by
          change q₁.val.eval k * p.val.eval k * (c • z) ∈ M
          rw [mul_smul_comm]; exact M.smul_mem c hz }
    exact mem_span_eval_nodPath hspec (M := N) (fun r ↦ by
      change q₁.val.eval k * p.val.eval k * r.val.eval k ∈ M
      by_cases hrt : p.val.tgt = r.val.src
      · obtain ⟨hnod, heval⟩ :=
          NodPath.eval_mul_eval_mul_eval_of_protected (k := k) hp hL hR h₁ hrt
        rw [heval]
        exact hmem_M ⟨_, hnod⟩ ⟨q₁.val.letters, r.val.letters, by simp [List.append_assoc]⟩
      · rw [mul_assoc, DPath.eval_mul_eval_of_ne hrt, mul_zero]; exact M.zero_mem)
      (q₃.val.eval k * b)
  ext x
  simp only [SetLike.mem_coe]
  constructor
  · intro hx
    induction hx using TwoSidedIdeal.span_induction with
    | mem y hy =>
      obtain rfl := Set.mem_singleton_iff.mp hy
      exact hmem_M p List.infix_rfl
    | zero => exact M.zero_mem
    | add _ _ _ _ h₁ h₂ => exact M.add_mem h₁ h₂
    | neg _ _ h => exact M.neg_mem h
    | left_absorb a _ _ h => exact hleft a h
    | right_absorb b _ _ h => exact hright b h
  · intro hx
    refine Submodule.span_induction (p := fun y _ ↦ y ∈ TwoSidedIdeal.span {p.val.eval k})
      ?_ (TwoSidedIdeal.zero_mem _) (fun _ _ _ _ h₁ h₂ ↦ TwoSidedIdeal.add_mem _ h₁ h₂)
      (fun c _ _ h ↦ smul_mem_twoSidedIdeal _ c h) hx
    rintro _ ⟨q, hinf, rfl⟩
    obtain ⟨q₁, q₃, _, _, hq_eval⟩ := hsplit_infix hinf
    rw [hq_eval]
    exact TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span (Set.mem_singleton _)))

/-- Doubled-length lower bound: for a nonempty nod-path `p` with left-protected first letter and
right-protected last letter, and any `x : WeightedLeavittPathAlgebra k V w`,
`p.val.eval k * x * p.val.eval k` lies in the `k`-linear span of nod-paths of length at least
`2 * p.val.length`. -/
theorem NodPath.eval_mul_mul_eval_mem_span_length
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u)
    {p : NodPath V w spec} (hp : p.val.letters ≠ [])
    (hL : IsLeftProtected spec (p.val.letters.head hp))
    (hR : IsRightProtected spec (p.val.letters.getLast hp))
    (x : WeightedLeavittPathAlgebra k V w) :
    p.val.eval k * x * p.val.eval k ∈
      Submodule.span k {y | ∃ q : NodPath V w spec,
        2 * p.val.length ≤ q.val.length ∧ y = q.val.eval k} := by
  let M : Submodule k (WeightedLeavittPathAlgebra k V w) :=
    Submodule.span k {y | ∃ q : NodPath V w spec,
      2 * p.val.length ≤ q.val.length ∧ y = q.val.eval k}
  let N : Submodule k (WeightedLeavittPathAlgebra k V w) :=
    { carrier := {z | p.val.eval k * z * p.val.eval k ∈ M}
      zero_mem' := by simp
      add_mem' := fun {z₁ z₂} hz₁ hz₂ ↦ by
        change p.val.eval k * (z₁ + z₂) * p.val.eval k ∈ M
        rw [mul_add, add_mul]; exact M.add_mem hz₁ hz₂
      smul_mem' := fun c z hz ↦ by
        change p.val.eval k * (c • z) * p.val.eval k ∈ M
        rw [mul_smul_comm, smul_mul_assoc]; exact M.smul_mem c hz }
  exact mem_span_eval_nodPath hspec (M := N) (fun a ↦ by
    change p.val.eval k * a.val.eval k * p.val.eval k ∈ M
    by_cases hpa : p.val.tgt = a.val.src
    · by_cases hap : a.val.tgt = p.val.src
      · let pa := NodPath.compOfRightProtected p a hpa hp hR
        have hpa_tgt : pa.val.tgt = p.val.src := by
          dsimp only [pa]; rw [NodPath.compOfRightProtected_val, DPath.comp_tgt]; exact hap
        let pap := NodPath.compOfLeftProtected pa p hpa_tgt hp hL
        have heval : p.val.eval k * a.val.eval k * p.val.eval k = pap.val.eval k := by
          dsimp only [pap]
          rw [NodPath.compOfLeftProtected_val, DPath.eval_comp]
          dsimp only [pa]
          rw [NodPath.compOfRightProtected_val, DPath.eval_comp]
        rw [heval]
        refine Submodule.subset_span ⟨pap, ?_, rfl⟩
        have hlen : pap.val.length = p.val.length + a.val.length + p.val.length := by
          dsimp only [pap]
          rw [NodPath.compOfLeftProtected_val, DPath.comp_length]
          dsimp only [pa]
          rw [NodPath.compOfRightProtected_val, DPath.comp_length]
        omega
      · rw [mul_assoc, DPath.eval_mul_eval_of_ne hap, mul_zero]; exact M.zero_mem
    · rw [DPath.eval_mul_eval_of_ne hpa, zero_mul]; exact M.zero_mem) x

/-- Non-overlapping occurrence count super-additivity: for a nonempty nod-path `p` with
left-protected first letter and right-protected last letter, and any two nod-paths `q₁, q₂`,
`q₁.val.eval k * q₂.val.eval k` lies in the `k`-linear span of nod-paths `o` whose non-overlapping
count of `p.val.letters` is at least the sum of the counts in `q₁` and `q₂`. -/
theorem NodPath.eval_mul_eval_mem_span_nonOverlappingCount
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u)
    {p : NodPath V w spec} (hp : p.val.letters ≠ [])
    (hL : IsLeftProtected spec (p.val.letters.head hp))
    (hR : IsRightProtected spec (p.val.letters.getLast hp))
    (q₁ q₂ : NodPath V w spec) :
    q₁.val.eval k * q₂.val.eval k ∈
      Submodule.span k {y | ∃ o : NodPath V w spec,
        nonOverlappingCount p.val.letters q₁.val.letters +
          nonOverlappingCount p.val.letters q₂.val.letters ≤
          nonOverlappingCount p.val.letters o.val.letters ∧
        y = o.val.eval k} := by
  let m₁ := nonOverlappingCount p.val.letters q₁.val.letters
  let m₂ := nonOverlappingCount p.val.letters q₂.val.letters
  let M : Submodule k (WeightedLeavittPathAlgebra k V w) :=
    Submodule.span k {y | ∃ o : NodPath V w spec,
      m₁ + m₂ ≤ nonOverlappingCount p.val.letters o.val.letters ∧ y = o.val.eval k}
  by_cases hm₁ : 1 ≤ m₁
  · have hc₁ := (le_nonOverlappingCount_iff hp q₁.val.letters m₁).mp le_rfl
    obtain ⟨L₁_ls, R₁_ls, hq₁_ls, hsuf₁, hcnt₁⟩ := hc₁.exists_split_suffix hm₁
    obtain ⟨L₁, R₁, _, hL₁_ls, _, hq₁_eq⟩ := NodPath.exists_comp_of_letters_eq_append hq₁_ls
    have hL₁_ne : L₁.val.letters ≠ [] := by
      rcases hsuf₁ with ⟨t, ht⟩
      rw [hL₁_ls, ← ht]; simp [hp]
    have hL₁_last : L₁.val.letters.getLast hL₁_ne = p.val.letters.getLast hp := by
      rcases hsuf₁ with ⟨t, ht⟩
      have : L₁.val.letters = t ++ p.val.letters := hL₁_ls.trans ht.symm
      simp_rw [this]
      exact List.getLast_append_of_ne_nil _ hp
    have hL₁_R : IsRightProtected spec (L₁.val.letters.getLast hL₁_ne) := hL₁_last ▸ hR
    have hL₁_cnt : m₁ ≤ nonOverlappingCount p.val.letters L₁.val.letters :=
      (le_nonOverlappingCount_iff hp _ m₁).mpr (hL₁_ls.symm ▸ hcnt₁)
    by_cases hm₂ : 1 ≤ m₂
    · have hc₂ := (le_nonOverlappingCount_iff hp q₂.val.letters m₂).mp le_rfl
      obtain ⟨L₂_ls, R₂_ls, hq₂_ls, hpre₂, hcnt₂⟩ := hc₂.exists_split_prefix hm₂
      obtain ⟨L₂, R₂, _, _, hR₂_ls, hq₂_eq⟩ := NodPath.exists_comp_of_letters_eq_append hq₂_ls
      have hR₂_ne : R₂.val.letters ≠ [] := by
        rcases hpre₂ with ⟨t, ht⟩
        rw [hR₂_ls, ← ht]; simp [hp]
      have hR₂_head : R₂.val.letters.head hR₂_ne = p.val.letters.head hp := by
        rcases hpre₂ with ⟨t, ht⟩
        have : R₂.val.letters = p.val.letters ++ t := hR₂_ls.trans ht.symm
        simp_rw [this]
        exact List.head_append_of_ne_nil hp
      have hR₂_L : IsLeftProtected spec (R₂.val.letters.head hR₂_ne) := hR₂_head ▸ hL
      have hR₂_cnt : m₂ ≤ nonOverlappingCount p.val.letters R₂.val.letters :=
        (le_nonOverlappingCount_iff hp _ m₂).mpr (hR₂_ls.symm ▸ hcnt₂)
      have hmul : q₁.val.eval k * q₂.val.eval k =
          L₁.val.eval k * (R₁.val.eval k * L₂.val.eval k) * R₂.val.eval k := by
        rw [hq₁_eq, hq₂_eq, DPath.eval_comp, DPath.eval_comp]; simp only [mul_assoc]
      rw [hmul]
      let N : Submodule k (WeightedLeavittPathAlgebra k V w) :=
        { carrier := {z | L₁.val.eval k * z * R₂.val.eval k ∈ M}
          zero_mem' := by simp
          add_mem' := fun {z₁ z₂} hz₁ hz₂ ↦ by
            change L₁.val.eval k * (z₁ + z₂) * R₂.val.eval k ∈ M
            rw [mul_add, add_mul]; exact M.add_mem hz₁ hz₂
          smul_mem' := fun c z hz ↦ by
            change L₁.val.eval k * (c • z) * R₂.val.eval k ∈ M
            rw [mul_smul_comm, smul_mul_assoc]; exact M.smul_mem c hz }
      exact mem_span_eval_nodPath hspec (M := N) (fun b ↦ by
        change L₁.val.eval k * b.val.eval k * R₂.val.eval k ∈ M
        by_cases h₁ : L₁.val.tgt = b.val.src
        · by_cases h₂ : b.val.tgt = R₂.val.src
          · let L₁b := NodPath.compOfRightProtected L₁ b h₁ hL₁_ne hL₁_R
            have hL₁b_tgt : L₁b.val.tgt = R₂.val.src := by
              dsimp only [L₁b]; rw [NodPath.compOfRightProtected_val, DPath.comp_tgt]; exact h₂
            let o := NodPath.compOfLeftProtected L₁b R₂ hL₁b_tgt hR₂_ne hR₂_L
            have heval : L₁.val.eval k * b.val.eval k * R₂.val.eval k = o.val.eval k := by
              dsimp only [o]
              rw [NodPath.compOfLeftProtected_val, DPath.eval_comp]
              dsimp only [L₁b]
              rw [NodPath.compOfRightProtected_val, DPath.eval_comp]
            rw [heval]
            refine Submodule.subset_span ⟨o, ?_, rfl⟩
            have hadd1 := nonOverlappingCount_add_le_append p.val.letters
              (L₁.val.letters ++ b.val.letters) R₂.val.letters
            have hadd2 := nonOverlappingCount_add_le_append p.val.letters
              L₁.val.letters b.val.letters
            have holets : o.val.letters = L₁.val.letters ++ b.val.letters ++ R₂.val.letters := by
              dsimp only [o]
              rw [NodPath.compOfLeftProtected_val, DPath.comp_letters]
              dsimp only [L₁b]
              rw [NodPath.compOfRightProtected_val, DPath.comp_letters]
            rw [holets]
            omega
          · rw [mul_assoc, DPath.eval_mul_eval_of_ne h₂, mul_zero]; exact M.zero_mem
        · rw [DPath.eval_mul_eval_of_ne h₁, zero_mul]; exact M.zero_mem)
        (R₁.val.eval k * L₂.val.eval k)
    · have hm₂0 : m₂ = 0 := by omega
      have hmul : q₁.val.eval k * q₂.val.eval k =
          L₁.val.eval k * (R₁.val.eval k * q₂.val.eval k) := by
        rw [hq₁_eq, DPath.eval_comp, mul_assoc]
      rw [hmul]
      let N : Submodule k (WeightedLeavittPathAlgebra k V w) :=
        { carrier := {z | L₁.val.eval k * z ∈ M}
          zero_mem' := by simp
          add_mem' := fun {z₁ z₂} hz₁ hz₂ ↦ by
            change L₁.val.eval k * (z₁ + z₂) ∈ M; rw [mul_add]; exact M.add_mem hz₁ hz₂
          smul_mem' := fun c z hz ↦ by
            change L₁.val.eval k * (c • z) ∈ M; rw [mul_smul_comm]; exact M.smul_mem c hz }
      exact mem_span_eval_nodPath hspec (M := N) (fun b ↦ by
        change L₁.val.eval k * b.val.eval k ∈ M
        by_cases h₁ : L₁.val.tgt = b.val.src
        · let o := NodPath.compOfRightProtected L₁ b h₁ hL₁_ne hL₁_R
          have heval : L₁.val.eval k * b.val.eval k = o.val.eval k := by
            dsimp only [o]; rw [NodPath.compOfRightProtected_val, DPath.eval_comp]
          rw [heval]
          refine Submodule.subset_span ⟨o, ?_, rfl⟩
          have hadd := nonOverlappingCount_add_le_append p.val.letters L₁.val.letters b.val.letters
          have holets : o.val.letters = L₁.val.letters ++ b.val.letters := by
            dsimp only [o]; rw [NodPath.compOfRightProtected_val, DPath.comp_letters]
          rw [holets]
          omega
        · rw [DPath.eval_mul_eval_of_ne h₁]; exact M.zero_mem) (R₁.val.eval k * q₂.val.eval k)
  · have hm₁0 : m₁ = 0 := by omega
    by_cases hm₂ : 1 ≤ m₂
    · have hc₂ := (le_nonOverlappingCount_iff hp q₂.val.letters m₂).mp le_rfl
      obtain ⟨L₂_ls, R₂_ls, hq₂_ls, hpre₂, hcnt₂⟩ := hc₂.exists_split_prefix hm₂
      obtain ⟨L₂, R₂, _, _, hR₂_ls, hq₂_eq⟩ := NodPath.exists_comp_of_letters_eq_append hq₂_ls
      have hR₂_ne : R₂.val.letters ≠ [] := by
        rcases hpre₂ with ⟨t, ht⟩
        rw [hR₂_ls, ← ht]; simp [hp]
      have hR₂_head : R₂.val.letters.head hR₂_ne = p.val.letters.head hp := by
        rcases hpre₂ with ⟨t, ht⟩
        have : R₂.val.letters = p.val.letters ++ t := hR₂_ls.trans ht.symm
        simp_rw [this]
        exact List.head_append_of_ne_nil hp
      have hR₂_L : IsLeftProtected spec (R₂.val.letters.head hR₂_ne) := hR₂_head ▸ hL
      have hR₂_cnt : m₂ ≤ nonOverlappingCount p.val.letters R₂.val.letters :=
        (le_nonOverlappingCount_iff hp _ m₂).mpr (hR₂_ls.symm ▸ hcnt₂)
      have hmul : q₁.val.eval k * q₂.val.eval k =
          (q₁.val.eval k * L₂.val.eval k) * R₂.val.eval k := by
        rw [hq₂_eq, DPath.eval_comp, mul_assoc]
      rw [hmul]
      let N : Submodule k (WeightedLeavittPathAlgebra k V w) :=
        { carrier := {z | z * R₂.val.eval k ∈ M}
          zero_mem' := by simp
          add_mem' := fun {z₁ z₂} hz₁ hz₂ ↦ by
            change (z₁ + z₂) * R₂.val.eval k ∈ M; rw [add_mul]; exact M.add_mem hz₁ hz₂
          smul_mem' := fun c z hz ↦ by
            change (c • z) * R₂.val.eval k ∈ M; rw [smul_mul_assoc]; exact M.smul_mem c hz }
      exact mem_span_eval_nodPath hspec (M := N) (fun b ↦ by
        change b.val.eval k * R₂.val.eval k ∈ M
        by_cases h₂ : b.val.tgt = R₂.val.src
        · let o := NodPath.compOfLeftProtected b R₂ h₂ hR₂_ne hR₂_L
          have heval : b.val.eval k * R₂.val.eval k = o.val.eval k := by
            dsimp only [o]; rw [NodPath.compOfLeftProtected_val, DPath.eval_comp]
          rw [heval]
          refine Submodule.subset_span ⟨o, ?_, rfl⟩
          have hadd := nonOverlappingCount_add_le_append p.val.letters b.val.letters R₂.val.letters
          have holets : o.val.letters = b.val.letters ++ R₂.val.letters := by
            dsimp only [o]; rw [NodPath.compOfLeftProtected_val, DPath.comp_letters]
          rw [holets]
          omega
        · rw [DPath.eval_mul_eval_of_ne h₂]; exact M.zero_mem) (q₁.val.eval k * L₂.val.eval k)
    · have hm₂0 : m₂ = 0 := by omega
      exact mem_span_eval_nodPath hspec (M := M) (fun o ↦
        Submodule.subset_span ⟨o, by omega, rfl⟩) (q₁.val.eval k * q₂.val.eval k)

/-! #### Suffix preservation and left-ideal characterization -/

/-- Pointwise suffix preservation: multiplying a left-protected nonempty nod-path `s` on the left
by any nod-path `a` yields either `0` (when endpoints fail to match) or the nod-path concatenation
`(a ++ s).eval k`, which has `s.val.letters` as a suffix. -/
theorem NodPath.eval_mul_eval_of_leftProtected (a s : NodPath V w spec)
    (hs : s.val.letters ≠ []) (hL : IsLeftProtected spec (s.val.letters.head hs)) :
    a.val.eval k * s.val.eval k = 0 ∨
      ∃ h : a.val.tgt = s.val.src,
        a.val.eval k * s.val.eval k = (NodPath.compOfLeftProtected a s h hs hL).val.eval k ∧
        s.val.letters <:+ (NodPath.compOfLeftProtected a s h hs hL).val.letters := by
  by_cases h : a.val.tgt = s.val.src
  · exact Or.inr ⟨h, by simp, ⟨a.val.letters, rfl⟩⟩
  · exact Or.inl (DPath.eval_mul_eval_of_ne h)

variable (k) in
/-- The `k`-linear span of all nod-paths admitting some element of `S` as a suffix. -/
noncomputable def NodPath.suffixSpan (S : Set (NodPath V w spec)) :
    Submodule k (WeightedLeavittPathAlgebra k V w) :=
  Submodule.span k {x | ∃ o : NodPath V w spec,
    (∃ s ∈ S, s.val.letters <:+ o.val.letters) ∧ x = o.val.eval k}

/-- Definitional unfolding of `NodPath.suffixSpan`. -/
theorem NodPath.suffixSpan_def (S : Set (NodPath V w spec)) :
    NodPath.suffixSpan k S =
      Submodule.span k {x | ∃ o : NodPath V w spec,
        (∃ s ∈ S, s.val.letters <:+ o.val.letters) ∧ x = o.val.eval k} := by rfl

/-- Every generator `s ∈ S` evaluates into `NodPath.suffixSpan k S`. -/
theorem NodPath.eval_mem_suffixSpan {S : Set (NodPath V w spec)} {s : NodPath V w spec}
    (hs : s ∈ S) : s.val.eval k ∈ NodPath.suffixSpan k S :=
  Submodule.subset_span ⟨s, ⟨s, hs, List.suffix_rfl⟩, rfl⟩

/-- Left-ideal closure of `NodPath.suffixSpan`: if every `s ∈ S` is nonempty with left-protected
first letter, then `NodPath.suffixSpan k S` is closed under left multiplication by arbitrary
elements of `WeightedLeavittPathAlgebra k V w`. -/
theorem NodPath.mul_mem_suffixSpan
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u)
    {S : Set (NodPath V w spec)}
    (hS : ∀ s ∈ S, ∃ hs : s.val.letters ≠ [], IsLeftProtected spec (s.val.letters.head hs))
    (x : WeightedLeavittPathAlgebra k V w) {y : WeightedLeavittPathAlgebra k V w}
    (hy : y ∈ NodPath.suffixSpan k S) : x * y ∈ NodPath.suffixSpan k S := by
  refine Submodule.span_induction (p := fun y _ ↦ x * y ∈ NodPath.suffixSpan k S) ?_
    (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact (NodPath.suffixSpan k S).add_mem h₁ h₂)
    (fun c _ _ h ↦ by rw [mul_smul_comm]; exact (NodPath.suffixSpan k S).smul_mem c h) hy
  rintro _ ⟨o, ⟨s, hsS, ⟨pre, ho_ls⟩⟩, rfl⟩
  obtain ⟨hs_ne, hL⟩ := hS s hsS
  obtain ⟨o₁, s', _, _, hs'_ls, ho_eq⟩ := NodPath.exists_comp_of_letters_eq_append ho_ls.symm
  have hs'_eq : s' = s := Subtype.ext (DPath.ext_of_letters (hs'_ls ▸ hs_ne) hs'_ls)
  rw [ho_eq, DPath.eval_comp, hs'_eq, ← mul_assoc]
  let N : Submodule k (WeightedLeavittPathAlgebra k V w) :=
    { carrier := {z | z * s.val.eval k ∈ NodPath.suffixSpan k S}
      zero_mem' := by simp
      add_mem' := fun {z₁ z₂} hz₁ hz₂ ↦ by
        change (z₁ + z₂) * s.val.eval k ∈ NodPath.suffixSpan k S
        rw [add_mul]; exact (NodPath.suffixSpan k S).add_mem hz₁ hz₂
      smul_mem' := fun c z hz ↦ by
        change (c • z) * s.val.eval k ∈ NodPath.suffixSpan k S
        rw [smul_mul_assoc]; exact (NodPath.suffixSpan k S).smul_mem c hz }
  exact mem_span_eval_nodPath hspec (M := N) (fun b ↦ by
    change b.val.eval k * s.val.eval k ∈ NodPath.suffixSpan k S
    rcases NodPath.eval_mul_eval_of_leftProtected (k := k) b s hs_ne hL with
      h0 | ⟨h, heval, hsuf⟩
    · rw [h0]; exact (NodPath.suffixSpan k S).zero_mem
    · rw [heval]
      exact Submodule.subset_span
        ⟨NodPath.compOfLeftProtected b s h hs_ne hL, ⟨s, hsS, hsuf⟩, rfl⟩)
    (x * o₁.val.eval k)

/-- Left-ideal minimality of `NodPath.suffixSpan`: any additive subgroup closed under left
multiplication by `WeightedLeavittPathAlgebra k V w` that contains `{s.val.eval k | s ∈ S}`
contains `NodPath.suffixSpan k S`. -/
theorem NodPath.suffixSpan_subset_of_left_mul {S : Set (NodPath V w spec)}
    (hS : ∀ s ∈ S, s.val.letters ≠ [])
    {L : AddSubgroup (WeightedLeavittPathAlgebra k V w)}
    (hL_mul : ∀ a y, y ∈ L → a * y ∈ L) (hL_gen : ∀ s ∈ S, s.val.eval k ∈ L) :
    (NodPath.suffixSpan k S : Set (WeightedLeavittPathAlgebra k V w)) ⊆ L := by
  intro x hx
  refine Submodule.span_induction (p := fun y _ ↦ y ∈ L) ?_ L.zero_mem
    (fun _ _ _ _ h₁ h₂ ↦ L.add_mem h₁ h₂) (fun c y _ hy ↦ ?_) hx
  · rintro _ ⟨o, ⟨s, hsS, ⟨pre, ho_ls⟩⟩, rfl⟩
    obtain ⟨o₁, s', _, _, hs'_ls, ho_eq⟩ := NodPath.exists_comp_of_letters_eq_append ho_ls.symm
    have hs'_eq : s' = s := Subtype.ext (DPath.ext_of_letters (hs'_ls ▸ hS s hsS) hs'_ls)
    rw [ho_eq, DPath.eval_comp, hs'_eq]
    exact hL_mul (o₁.val.eval k) (s.val.eval k) (hL_gen s hsS)
  · obtain ⟨F, hF, _⟩ := WeightedLeavittPathAlgebra.exists_finsetVertexSum_mul_eq y
    rw [← hF, ← smul_mul_assoc]
    exact hL_mul (c • WeightedLeavittPathAlgebra.finsetVertexSum F) y hy

/-- Exact left-ideal equality: for a set `S` of nonempty left-protected nod-paths,
`NodPath.suffixSpan k S` equals the left ideal generated by `{s.val.eval k | s ∈ S}`. -/
theorem NodPath.suffixSpan_eq_leftIdeal
    (hspec : ∀ u (hu : IsRegularVertex u), (w (spec u hu).2 : ℕ) = vertexWeight w u)
    {S : Set (NodPath V w spec)}
    (hS : ∀ s ∈ S, ∃ hs : s.val.letters ≠ [], IsLeftProtected spec (s.val.letters.head hs)) :
    (NodPath.suffixSpan k S : Set (WeightedLeavittPathAlgebra k V w)) =
      {x | ∀ L : AddSubgroup (WeightedLeavittPathAlgebra k V w),
        (∀ a y, y ∈ L → a * y ∈ L) → (∀ s ∈ S, s.val.eval k ∈ L) → x ∈ L} := by
  ext x
  constructor
  · intro hx L hL_mul hL_gen
    exact NodPath.suffixSpan_subset_of_left_mul (fun s hs ↦ (hS s hs).1) hL_mul hL_gen hx
  · intro hx
    exact hx (NodPath.suffixSpan k S).toAddSubgroup
      (fun a y hy ↦ NodPath.mul_mem_suffixSpan hspec hS a hy)
      (fun s hs ↦ NodPath.eval_mem_suffixSpan hs)

end ProtectedBoundary

/-! ### 2. Complete weighted subgraph monomorphism -/

section CompleteSubgraph

variable (k : Type w) [CommRing k] (V : Type u) [Quiver.{v} V] (w : ∀ ⦃a b : V⦄, (a ⟶ b) → ℕ+)

namespace FullSubquiver

/-- Canonical non-unital `k`-algebra homomorphism induced by a complete weighted subquiver
`S : Set V`. -/
noncomputable def inclHom (S : Set V) (hS : IsCompleteSubquiver S) :
    WeightedLeavittPathAlgebra k (FullSubquiver S) (restrictWeight w S) →ₙₐ[k]
      WeightedLeavittPathAlgebra k V w :=
  WeightedLeavittPathAlgebra.lift
    (vp := fun u ↦ WeightedLeavittPathAlgebra.vertex u.val)
    (ep := fun _ _ e i ↦ WeightedLeavittPathAlgebra.arrow (k := k) (w := w) e i)
    (gp := fun _ _ e i ↦ WeightedLeavittPathAlgebra.ghost (k := k) (w := w) e i)
    (h_idem := fun u ↦ WeightedLeavittPathAlgebra.vertex_mul_self u.val)
    (h_orth := fun _ _ hne ↦
      WeightedLeavittPathAlgebra.vertex_mul_vertex_of_ne (fun h ↦ hne (FullSubquiver.ext h)))
    (h_ve := fun _ _ e i ↦ WeightedLeavittPathAlgebra.vertex_mul_arrow (k := k) (w := w) e i)
    (h_ev := fun _ _ e i ↦ WeightedLeavittPathAlgebra.arrow_mul_vertex (k := k) (w := w) e i)
    (h_vg := fun _ _ e i ↦ WeightedLeavittPathAlgebra.vertex_mul_ghost (k := k) (w := w) e i)
    (h_gv := fun _ _ e i ↦ WeightedLeavittPathAlgebra.ghost_mul_vertex (k := k) (w := w) e i)
    (h_ck1_diag := fun _ _ e ↦
      WeightedLeavittPathAlgebra.sum_ghost_mul_arrow_self (k := k) (w := w) e)
    (h_ck1_off := fun u x y hne ↦
      WeightedLeavittPathAlgebra.sum_ghost_mul_arrow_of_ne (k := k) (w := w)
        (x := starEmbedding u x) (y := starEmbedding u y)
        (fun h ↦ hne ((starEmbedding u).injective h)))
    (h_ck2 := fun u hu i j ↦ by
      have hne : Nonempty (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).1
      have huV : IsRegularVertex u.val := ((isRegularVertex_iff hS u).mp hu).1
      have hw : vertexWeight (restrictWeight w S) u = vertexWeight w u.val :=
        vertexWeight_restrictWeight hS w hu
      let e := starEquiv hS u hne
      have hrel := WeightedLeavittPathAlgebra.sum_arrow_mul_ghost (k := k) (w := w) huV
        ⟨i.1, hw ▸ i.2⟩ ⟨j.1, hw ▸ j.2⟩
      have hbij :
          (∑ x ∈ (@Set.finite_univ (Star u) (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset,
            (if hi : i.1 < (restrictWeight w S x.2 : ℕ) then
              WeightedLeavittPathAlgebra.arrow (k := k) (w := w) x.2 ⟨i.1, hi⟩ else 0) *
            (if hj : j.1 < (restrictWeight w S x.2 : ℕ) then
              WeightedLeavittPathAlgebra.ghost (k := k) (w := w) x.2 ⟨j.1, hj⟩ else 0)) =
          ∑ y ∈ (@Set.finite_univ (Star u.val)
              (isRegularVertex_iff_nonempty_star.mp huV).2).toFinset,
            (if hi : i.1 < (w y.2 : ℕ) then
              WeightedLeavittPathAlgebra.arrow (k := k) (w := w) y.2 ⟨i.1, hi⟩ else 0) *
            (if hj : j.1 < (w y.2 : ℕ) then
              WeightedLeavittPathAlgebra.ghost (k := k) (w := w) y.2 ⟨j.1, hj⟩ else 0) :=
        Finset.sum_equiv e (fun x ↦ by simp) fun x _ ↦ by
          have hz : e x = ⟨x.1.val, x.2⟩ := starEquiv_apply hS u hne x
          generalize e x = z at hz
          subst hz
          rfl
      exact hbij.trans (hrel.trans (by
        by_cases h : i = j
        · subst h; simp
        · have hne' : (⟨i.1, hw ▸ i.2⟩ : Fin (vertexWeight w u.val)) ≠ ⟨j.1, hw ▸ j.2⟩ :=
            fun heq ↦ h (Fin.ext (Fin.mk.inj heq))
          simp [h, hne'])))

variable {k V w}

@[simp, grind =] theorem inclHom_vertex {S : Set V} (hS : IsCompleteSubquiver S)
    (u : FullSubquiver S) :
    inclHom k V w S hS (WeightedLeavittPathAlgebra.vertex u) =
      WeightedLeavittPathAlgebra.vertex u.val := by
  exact WeightedLeavittPathAlgebra.lift_vertex (k := k) (V := FullSubquiver S)
    (w := restrictWeight w S) _ _ _ _ _ _ _ _ _ _ _ _ u

@[simp, grind =] theorem inclHom_arrow {S : Set V} (hS : IsCompleteSubquiver S)
    {a b : FullSubquiver S} (e : a ⟶ b) (i : Fin (restrictWeight w S e : ℕ)) :
    inclHom k V w S hS (WeightedLeavittPathAlgebra.arrow e i) =
      WeightedLeavittPathAlgebra.arrow (k := k) (w := w) e i := by
  exact WeightedLeavittPathAlgebra.lift_arrow (k := k) (V := FullSubquiver S)
    (w := restrictWeight w S) _ _ _ _ _ _ _ _ _ _ _ _ e i

@[simp, grind =] theorem inclHom_ghost {S : Set V} (hS : IsCompleteSubquiver S)
    {a b : FullSubquiver S} (e : a ⟶ b) (i : Fin (restrictWeight w S e : ℕ)) :
    inclHom k V w S hS (WeightedLeavittPathAlgebra.ghost e i) =
      WeightedLeavittPathAlgebra.ghost (k := k) (w := w) e i := by
  exact WeightedLeavittPathAlgebra.lift_ghost (k := k) (V := FullSubquiver S)
    (w := restrictWeight w S) _ _ _ _ _ _ _ _ _ _ _ _ e i

private def mapDLetter {S : Set V} :
    DLetter (FullSubquiver S) (restrictWeight w S) → DLetter V w
  | .arrow e i => .arrow e i
  | .ghost e i => .ghost e i

private theorem mapDLetter_injective {S : Set V} :
    Function.Injective (mapDLetter (V := V) (w := w) (S := S)) := by
  rintro (⟨e₁, i₁⟩ | ⟨e₁, i₁⟩) (⟨e₂, i₂⟩ | ⟨e₂, i₂⟩) h
  · rename_i a₁ b₁ a₂ b₂
    cases a₁ with | mk u₁ hu₁ =>
    cases b₁ with | mk v₁ hv₁ =>
    cases a₂ with | mk u₂ hu₂ =>
    cases b₂ with | mk v₂ hv₂ =>
    cases h; rfl
  · cases h
  · cases h
  · rename_i a₁ b₁ a₂ b₂
    cases a₁ with | mk u₁ hu₁ =>
    cases b₁ with | mk v₁ hv₁ =>
    cases a₂ with | mk u₂ hu₂ =>
    cases b₂ with | mk v₂ hv₂ =>
    cases h; rfl

private theorem mapDLetter_src {S : Set V} (l : DLetter (FullSubquiver S) (restrictWeight w S)) :
    (mapDLetter l).src = l.src.val := by cases l <;> rfl

private theorem mapDLetter_tgt {S : Set V} (l : DLetter (FullSubquiver S) (restrictWeight w S)) :
    (mapDLetter l).tgt = l.tgt.val := by cases l <;> rfl

private theorem mapDLetter_isLetterChain {S : Set V} {s t : FullSubquiver S}
    {ls : List (DLetter (FullSubquiver S) (restrictWeight w S))}
    (h : IsLetterChain s t ls) : IsLetterChain s.val t.val (ls.map mapDLetter) := by
  induction ls generalizing s with
  | nil => exact congrArg FullSubquiver.val h
  | cons l ls ih =>
    rcases h with ⟨rfl, hls⟩
    exact ⟨mapDLetter_src l, by simpa [mapDLetter_tgt] using ih hls⟩

private def mapDPath {S : Set V}
    (p : DPath (FullSubquiver S) (restrictWeight w S)) : DPath V w where
  src := p.src.val
  tgt := p.tgt.val
  letters := p.letters.map mapDLetter
  compatible := mapDLetter_isLetterChain p.compatible

private theorem mapDPath_injective {S : Set V} :
    Function.Injective (mapDPath (V := V) (w := w) (S := S)) := by
  intro p q h
  have hsrc : p.src = q.src := FullSubquiver.ext (congrArg DPath.src h)
  have hls : p.letters = q.letters :=
    List.map_injective_iff.mpr mapDLetter_injective (congrArg DPath.letters h)
  exact DPath.ext_of_src_letters hsrc hls

private theorem inclHom_eval_dPath {S : Set V} (hS : IsCompleteSubquiver S)
    (p : DPath (FullSubquiver S) (restrictWeight w S)) :
    inclHom k V w S hS (p.eval k) = (mapDPath p).eval k := by
  rcases p with ⟨s, t, ls, hc⟩
  induction ls generalizing s with
  | nil =>
    cases hc
    change inclHom k V w S hS ((DPath.vertex t).eval k) = (DPath.vertex t.val).eval k
    rw [DPath.eval_vertex, DPath.eval_vertex, inclHom_vertex]
  | cons l ls ih =>
    rcases hc with ⟨rfl, hls⟩
    let ptail : DPath (FullSubquiver S) (restrictWeight w S) := ⟨l.tgt, t, ls, hls⟩
    have h1 : (⟨l.src, t, l :: ls, ⟨rfl, hls⟩⟩ : DPath (FullSubquiver S) (restrictWeight w S)) =
        DPath.cons l ptail rfl := rfl
    have h2_tgt : (mapDLetter l).tgt = (mapDPath ptail).src := mapDLetter_tgt l
    have h2 : mapDPath (DPath.cons l ptail rfl) =
        DPath.cons (mapDLetter l) (mapDPath ptail) h2_tgt :=
      DPath.ext_of_src_letters (mapDLetter_src l).symm rfl
    have hl : inclHom k V w S hS (l.eval k) = (mapDLetter l).eval k := by
      cases l with
      | arrow e i =>
        exact (congrArg (inclHom k V w S hS) (DLetter.eval_arrow e i)).trans
          ((inclHom_arrow hS e i).trans (DLetter.eval_arrow (w := w) e i).symm)
      | ghost e i =>
        exact (congrArg (inclHom k V w S hS) (DLetter.eval_ghost e i)).trans
          ((inclHom_ghost hS e i).trans (DLetter.eval_ghost (w := w) e i).symm)
    rw [h1, DPath.eval_cons, map_mul, hl, ih l.tgt hls, h2,
      DPath.eval_cons (mapDLetter l) (mapDPath ptail) h2_tgt]

/-- Complete weighted subgraph monomorphism: the homomorphism `FullSubquiver.inclHom` induced by
any complete weighted subquiver `S : Set V` is injective. -/
theorem inclHom_injective {S : Set V} (hS : IsCompleteSubquiver S) :
    Function.Injective (inclHom k V w S hS) := by
  classical
  let specS := defaultSpecialEdge (restrictWeight w S)
  let hspecS := defaultSpecialEdge_weight (restrictWeight w S)
  let specV : ∀ v : V, IsRegularVertex v → Star v := fun v hv ↦
    if h : ∃ hvS : v ∈ S, IsRegularVertex (⟨v, hvS⟩ : FullSubquiver S) then
      starEmbedding (⟨v, h.1⟩ : FullSubquiver S) (specS ⟨v, h.1⟩ h.2)
    else
      defaultSpecialEdge w v hv
  have hspecV_of_reg : ∀ (u : FullSubquiver S) (huS : IsRegularVertex u)
      (huV : IsRegularVertex u.val), specV u.val huV = starEmbedding u (specS u huS) := by
    rintro ⟨v, hvS⟩ huS huV
    have hex : ∃ hvS' : v ∈ S, IsRegularVertex (⟨v, hvS'⟩ : FullSubquiver S) := ⟨hvS, huS⟩
    dsimp only [specV]
    simp only [hex, ↓reduceDIte]
  have hspecV : ∀ v (hv : IsRegularVertex v), (w (specV v hv).2 : ℕ) = vertexWeight w v := by
    intro v hv
    by_cases hex : ∃ hvS : v ∈ S, IsRegularVertex (⟨v, hvS⟩ : FullSubquiver S)
    · rcases hex with ⟨hvS, huS⟩
      rw [hspecV_of_reg ⟨v, hvS⟩ huS hv]
      exact (hspecS ⟨v, hvS⟩ huS).trans (vertexWeight_restrictWeight hS w huS)
    · have hsp : specV v hv = defaultSpecialEdge w v hv := by
        dsimp only [specV]; simp only [hex, ↓reduceDIte]
      generalize hz : specV v hv = z at hsp
      subst hsp
      exact defaultSpecialEdge_weight w v hv
  have hforb : ∀ l₁ l₂ : DLetter (FullSubquiver S) (restrictWeight w S),
      IsForbiddenPair specV (mapDLetter l₁) (mapDLetter l₂) →
      IsForbiddenPair specS l₁ l₂ := by
    intro l₁ l₂ hf
    cases l₁ with
    | ghost e i =>
      cases l₂ with
      | ghost f j => exact False.elim (not_isForbiddenPair_ghost_ghost specV _ _ _ _ hf)
      | arrow f j =>
        exact (isForbiddenPair_ghost_arrow_iff specS e i f j).mpr
          ((isForbiddenPair_ghost_arrow_iff specV e i f j).mp hf)
    | arrow e i =>
      cases l₂ with
      | arrow f j => exact False.elim (not_isForbiddenPair_arrow_arrow specV _ _ _ _ hf)
      | ghost f j =>
        rename_i a₁ b₁ a₂ b₂
        rcases a₁ with ⟨v₁, hv₁⟩; rcases b₁ with ⟨w₁, hw₁⟩
        rcases a₂ with ⟨v₂, hv₂⟩; rcases b₂ with ⟨w₂, hw₂⟩
        have hv : v₁ = v₂ := by
          rcases (isForbiddenPair_iff specV _ _).mp hf with ⟨_, _, _, _, h₁, h₂⟩ | hbad
          · cases h₁; cases h₂; rfl
          · rcases hbad with ⟨_, _, _, _, _, _, _, _, hbad, _⟩; cases hbad
        subst hv
        rcases (isForbiddenPair_arrow_ghost_iff specV e i f j).mp hf with ⟨huV, he, hf'⟩
        have hregS : IsRegularVertex (⟨v₁, hv₁⟩ : FullSubquiver S) :=
          (isRegularVertex_iff hS ⟨v₁, hv₁⟩).mpr ⟨huV, ⟨⟨⟨w₁, hw₁⟩, e⟩⟩⟩
        have hspV := hspecV_of_reg ⟨v₁, hv₁⟩ hregS huV
        have heS : (⟨⟨w₁, hw₁⟩, e⟩ : Star (⟨v₁, hv₁⟩ : FullSubquiver S)) =
            specS ⟨v₁, hv₁⟩ hregS := (starEmbedding ⟨v₁, hv₁⟩).injective (he.trans hspV)
        have hfS : (⟨⟨w₂, hw₂⟩, f⟩ : Star (⟨v₁, hv₁⟩ : FullSubquiver S)) =
            specS ⟨v₁, hv₁⟩ hregS := (starEmbedding ⟨v₁, hv₁⟩).injective (hf'.trans hspV)
        exact (isForbiddenPair_arrow_ghost_iff specS e i f j).mpr ⟨hregS, heS, hfS⟩
  let mapNod : NodPath (FullSubquiver S) (restrictWeight w S) specS → NodPath V w specV :=
    fun p ↦ ⟨mapDPath p.val, by
      rw [isNodPath_iff, mapDPath, List.isChain_map]
      exact ((isNodPath_iff specS p.val).mp p.property).imp fun _ _ hnf hf ↦ hnf (hforb _ _ hf)⟩
  have hmapNod_inj : Function.Injective mapNod :=
    fun p q h ↦ Subtype.ext (mapDPath_injective (congrArg Subtype.val h))
  let bS := WeightedLeavittPathAlgebra.nodPathBasis k (FullSubquiver S) (restrictWeight w S)
    specS hspecS
  let bV := WeightedLeavittPathAlgebra.nodPathBasis k V w specV hspecV
  have hlin : LinearIndependent k (fun p ↦ (inclHom k V w S hS) (bS p)) := by
    have hfun : (fun p ↦ (inclHom k V w S hS) (bS p)) = fun p ↦ bV (mapNod p) := by
      ext p
      simp only [bS, bV, WeightedLeavittPathAlgebra.nodPathBasis_apply]
      exact inclHom_eval_dPath hS p.val
    rw [hfun]
    exact bV.linearIndependent.comp mapNod hmapNod_inj
  intro x y hxy
  have hsub : inclHom k V w S hS (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have h0 : Finsupp.linearCombination k (fun p ↦ inclHom k V w S hS (bS p))
      (bS.repr (x - y)) = 0 := by
    calc _ = inclHom k V w S hS
            (Finsupp.linearCombination k (fun p ↦ bS p) (bS.repr (x - y))) := by
          rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
            Finsupp.sum, map_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ (map_smul _ _ _).symm
      _ = inclHom k V w S hS (x - y) := congrArg _ (bS.linearCombination_repr (x - y))
      _ = 0 := hsub
  have hrepr0 : bS.repr (x - y) = 0 := (linearIndependent_iff.mp hlin) _ h0
  exact sub_eq_zero.mp (bS.repr.injective (hrepr0.trans (map_zero _).symm))

end FullSubquiver

end CompleteSubgraph

/-! ### 3. Non-vacuity and separation witnesses on `WeightedRoseQuiver 2` -/

section Witnesses

/-- Special-edge choice on `WeightedRoseQuiver 2` selecting loop `0`. -/
@[expose] def weightedRose2Spec :
    ∀ u : WeightedRoseQuiver 2, IsRegularVertex u → Star u :=
  fun _ _ ↦ ⟨.base, (0 : Fin 2)⟩

/-- Weight compatibility for `weightedRose2Spec` on `WeightedRoseQuiver 2` with weight `2`. -/
theorem weightedRose2Spec_weight (u : WeightedRoseQuiver 2) (hu : IsRegularVertex u) :
    (roseWeight 2 2 (weightedRose2Spec u hu).2 : ℕ) = vertexWeight (roseWeight 2 2) u := by
  rw [vertexWeight_roseWeight (by decide : 0 < 2)]; rfl

/-- Real arrow letter on `WeightedRoseQuiver 2` with weight `2`. -/
abbrev weightedRose2Arrow (e i : Fin 2) :
    DLetter (WeightedRoseQuiver 2) (roseWeight 2 2) :=
  DLetter.arrow (a := .base) (b := .base) e i

/-- Ghost arrow letter on `WeightedRoseQuiver 2` with weight `2`. -/
abbrev weightedRose2Ghost (e i : Fin 2) :
    DLetter (WeightedRoseQuiver 2) (roseWeight 2 2) :=
  DLetter.ghost (a := .base) (b := .base) e i

/-- Positive and negative witnesses for `IsForbiddenPair` on `WeightedRoseQuiver 2` with weight
`2`: `(e^(0)_0, (e^(0)_0)^*)` and `((e^(0)_0)^*, e^(1)_0)` are forbidden, while
`(e^(1)_1, (e^(1)_1)^*)` is not forbidden. -/
theorem exists_isForbiddenPair_and_not_weightedRose2 :
    IsForbiddenPair weightedRose2Spec (weightedRose2Arrow 0 0) (weightedRose2Ghost 0 0) ∧
      IsForbiddenPair weightedRose2Spec (weightedRose2Ghost 0 0) (weightedRose2Arrow 1 0) ∧
      ¬ IsForbiddenPair weightedRose2Spec (weightedRose2Arrow 1 1) (weightedRose2Ghost 1 1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (isForbiddenPair_arrow_ghost_iff weightedRose2Spec _ _ _ _).mpr
      ⟨isRegularVertex_weightedRoseQuiver (by decide) .base, rfl, rfl⟩
  · exact (isForbiddenPair_ghost_arrow_iff weightedRose2Spec _ _ _ _).mpr ⟨rfl, rfl⟩
  · intro h
    rcases (isForbiddenPair_arrow_ghost_iff (w := roseWeight 2 2) weightedRose2Spec
      (a := .base) (b₁ := .base) (b₂ := .base) (1 : Fin 2) (1 : Fin 2) (1 : Fin 2)
      (1 : Fin 2)).mp h with ⟨_, he, _⟩
    cases he

/-- Positive and negative witnesses for `IsLeftProtected` and `IsRightProtected` on
`WeightedRoseQuiver 2` with weight `2`. -/
theorem exists_protected_and_not_weightedRose2 :
    IsLeftProtected weightedRose2Spec (weightedRose2Arrow 0 1) ∧
      ¬ IsLeftProtected weightedRose2Spec (weightedRose2Arrow 0 0) ∧
      IsRightProtected weightedRose2Spec (weightedRose2Ghost 0 1) ∧
      ¬ IsRightProtected weightedRose2Spec (weightedRose2Ghost 0 0) := by
  refine ⟨isLeftProtected_arrow_of_pos weightedRose2Spec _ (by decide), ?_,
    isRightProtected_ghost_of_pos weightedRose2Spec _ (by decide), ?_⟩
  · intro h
    exact (isLeftProtected_iff _ _).mp h (weightedRose2Ghost 0 0)
      ((isForbiddenPair_ghost_arrow_iff weightedRose2Spec _ _ _ _).mpr ⟨rfl, rfl⟩)
  · intro h
    exact (isRightProtected_iff _ _).mp h (weightedRose2Arrow 0 0)
      ((isForbiddenPair_ghost_arrow_iff weightedRose2Spec _ _ _ _).mpr ⟨rfl, rfl⟩)

/-- Nontrivial witness for `IsNodPath` and `¬ IsNodPath`, plus nonvanishing of a protected nod-path
evaluation in `WeightedLeavittPathAlgebra ℤ (WeightedRoseQuiver 2) (roseWeight 2 2)`. -/
theorem exists_nodPath_and_not_weightedRose2 :
    let pGood : DPath (WeightedRoseQuiver 2) (roseWeight 2 2) :=
      DPath.cons (weightedRose2Arrow 1 1) (DPath.single (weightedRose2Ghost 1 1)) rfl
    let pBad : DPath (WeightedRoseQuiver 2) (roseWeight 2 2) :=
      DPath.cons (weightedRose2Arrow 0 0) (DPath.single (weightedRose2Ghost 0 0)) rfl
    IsNodPath weightedRose2Spec pGood ∧ ¬ IsNodPath weightedRose2Spec pBad ∧
      pGood.eval ℤ ≠ 0 := by
  intro pGood pBad
  have hgood : IsNodPath weightedRose2Spec pGood := by
    rw [isNodPath_cons_iff]
    refine ⟨isNodPath_single _ _, fun _ ↦ ?_⟩
    exact exists_isForbiddenPair_and_not_weightedRose2.2.2
  have hbad : ¬ IsNodPath weightedRose2Spec pBad := by
    rw [isNodPath_cons_iff]
    rintro ⟨_, hf⟩
    exact hf (by simp) exists_isForbiddenPair_and_not_weightedRose2.1
  have hne : pGood.eval ℤ ≠ 0 :=
    NodPath.eval_ne_zero (k := ℤ) weightedRose2Spec_weight ⟨pGood, hgood⟩
  exact ⟨hgood, hbad, hne⟩

/-- Positive and negative witnesses for `IsCompleteSubquiver` on a nontrivial 2-vertex quiver. -/
theorem exists_isCompleteSubquiver_and_not :
    let : Quiver.{0} Bool := ⟨fun _ _ ↦ Unit⟩
    IsCompleteSubquiver (Set.univ : Set Bool) ∧ ¬ IsCompleteSubquiver ({true} : Set Bool) := by
  let : Quiver.{0} Bool := ⟨fun _ _ ↦ Unit⟩
  refine ⟨isCompleteSubquiver_univ, fun h ↦ ?_⟩
  have hfalse : false ∈ ({true} : Set Bool) :=
    (isCompleteSubquiver_iff _).mp h (Set.mem_singleton true)
      ⟨true, Set.mem_singleton true, ⟨()⟩⟩ ⟨()⟩
  exact absurd (Set.mem_singleton_iff.mp hfalse) (by decide)

/-- Concrete positive witness for `nonOverlappingCount`: `[1, 1]` occurs twice non-overlapping in
`[1, 1, 1, 1, 1]`. -/
theorem nonOverlappingCount_witness :
    nonOverlappingCount ([1, 1] : List ℕ) [1, 1, 1, 1, 1] = 2 := by
  have hge : 2 ≤ nonOverlappingCount ([1, 1] : List ℕ) [1, 1, 1, 1, 1] := by
    rw [le_nonOverlappingCount_iff (by decide), hasNonOverlappingCopies_succ_iff]
    exact ⟨[], [1, 1, 1], rfl, (hasNonOverlappingCopies_one_iff _ _).mpr ⟨[], [1], rfl⟩⟩
  have hle : nonOverlappingCount ([1, 1] : List ℕ) [1, 1, 1, 1, 1] ≤ 2 := by
    by_contra h
    have h3 : 3 ≤ nonOverlappingCount ([1, 1] : List ℕ) [1, 1, 1, 1, 1] := by omega
    rw [le_nonOverlappingCount_iff (by decide), hasNonOverlappingCopies_succ_iff] at h3
    rcases h3 with ⟨p₁, s₁, h₁, hs₁⟩
    rw [hasNonOverlappingCopies_succ_iff] at hs₁
    rcases hs₁ with ⟨p₂, s₂, h₂, hs₂⟩
    rw [hasNonOverlappingCopies_succ_iff] at hs₂
    rcases hs₂ with ⟨p₃, s₃, h₃, _⟩
    have hl₁ := congrArg List.length h₁
    have hl₂ := congrArg List.length h₂
    have hl₃ := congrArg List.length h₃
    simp at hl₁ hl₂ hl₃
    omega
  omega

end Witnesses

end Quiver
