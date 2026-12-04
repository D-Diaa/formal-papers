module

public import PaperLib.Algebra.KTheory.QuillenBuilding.SimplicialFlagChain
public import PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.BorelSerreCompact
public import PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.CramerFrameOrbit

/-!
# Voronoï Equivariant Nerve Orbit Bounds and Homology Torsion Caps over $\mathcal{O}_F$

Following Voronoï (*J. Reine Angew. Math.* **133**, 1908), Borel–Serre (*Comment. Math. Helv.*
**48**, 1973), Ash (*Math. Ann.* **225**, 1977), and Soulé (*Invent. Math.* **55**, 1979;
*Duke Math. J.* **97**, 1999), this module constructs the equivariant poset nerve of well-rounded
minimal cells over $\mathcal{O}_F$:
1. On `MinCell F N`, `cellStab F C` has order $\le 3^{[F : \mathbb{Q}] N^2}$ and controls isotropy
   modules in `AddCommGroup.IsInSouleSerreClass ([F : ℚ] * N + 2)`, while `congThreeKer F N` acts
   freely (`stabilizer = ⊥`).
2. `Nat.card (OrbitSimplex F N k) ≤ nfCellBound F 46 6 N` and
   `Nat.card (CongSimplex F N k) ≤ nfCellBound F 48 6 N` via Hermite–Cramer frame encodings.
3. Integer boundary matrices `orbitBdryMat` and `congBdryMat`
   ($\partial_k \circ \partial_{k+1} = 0$, column norm $\le k + 2$) yield `nfCellBound F 54 6 N`
   bounds on integral homology torsion, multi-prime primary torsion sums, and `padicHomology ℓ`
   under `IsRatExact`.
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.HermiteOrbitBound

open Finset Function Matrix Module NumberField Submodule
open PaperLib.AlgebraicKTheory.SimplicialPoset
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.PerfectFormCone
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.EquivariantSmithBound
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.BorelSerreCompact
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.MinkowskiTorsionCap
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.ArchimedeanTraceCone
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.CramerFrameOrbit
open scoped Matrix Pointwise nonZeroDivisors

universe u

/-! ### 1. Well-Rounded Minimal Cells, Stabilizer Serre Classes, and Free Level-$3$ Action -/

/-- Well-rounded minimal cell predicate on a finite subset $S \subseteq \mathcal{O}_F^N$:
$|S| \le N + [F : \mathbb{Q}] N^2$ (Carathéodory cone-dimension bound), $S$ contains the columns of
a nonsingular $N \times N$ frame, and $S \subseteq \mathrm{archMinVecs}(F, H)$ for some archimedean
Hermitian metric $H$. -/
@[expose]
def IsWellRounded (F : Type u) [Field F] [NumberField F] (N : ℕ)
    (S : Finset (Fin N → 𝓞 F)) : Prop :=
  S.card ≤ N + Module.finrank ℚ F * N ^ 2 ∧
    (∃ M : Matrix (Fin N) (Fin N) (𝓞 F), (∀ j : Fin N, M.col j ∈ S) ∧ M.det ≠ 0) ∧
    (∃ H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ,
      IsArchMetric F N H ∧ (S : Set (Fin N → 𝓞 F)) ⊆ archMinVecs F H)

/-- Unfolding characterization of `IsWellRounded`. -/
theorem isWellRounded_iff (F : Type u) [Field F] [NumberField F] (N : ℕ)
    (S : Finset (Fin N → 𝓞 F)) :
    IsWellRounded F N S ↔
      S.card ≤ N + Module.finrank ℚ F * N ^ 2 ∧
        (∃ M : Matrix (Fin N) (Fin N) (𝓞 F), (∀ j : Fin N, M.col j ∈ S) ∧ M.det ≠ 0) ∧
        (∃ H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ,
          IsArchMetric F N H ∧ (S : Set (Fin N → 𝓞 F)) ⊆ archMinVecs F H) :=
  Iff.rfl

/-- Standard basis frame `{e_0, …, e_{N-1}}` in $\mathcal{O}_F^N$. -/
@[expose]
noncomputable def stdFrameFinset (F : Type u) [Field F] (N : ℕ) :
    Finset (Fin N → 𝓞 F) := by
  classical
  exact Finset.univ.image fun j : Fin N ↦ (Pi.single j (1 : 𝓞 F) : Fin N → 𝓞 F)

/-- Signed standard frame `{e_0, …, e_{N-1}, -e_0}` in $\mathcal{O}_F^N$ for $1 \le N$. -/
@[expose]
noncomputable def signedFrameFinset (F : Type u) [Field F] {N : ℕ} (hN : 1 ≤ N) :
    Finset (Fin N → 𝓞 F) := by
  classical
  exact insert (-Pi.single ⟨0, hN⟩ (1 : 𝓞 F)) (stdFrameFinset F N)

/-- For $1 \le N$, `stdFrameFinset F N` satisfies `IsWellRounded F N`. -/
theorem isWellRounded_stdFrame (F : Type u) [Field F] [NumberField F] {N : ℕ} (hN : 1 ≤ N) :
    IsWellRounded F N (stdFrameFinset F N) := by
  classical
  refine ⟨?_, ⟨1, ?_, by simp⟩, ⟨stdArchMetric F N, isArchMetric_stdArchMetric F N, ?_⟩⟩
  · unfold stdFrameFinset
    calc (Finset.univ.image fun j : Fin N ↦ (Pi.single j (1 : 𝓞 F) : Fin N → 𝓞 F)).card
        ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
      _ = N := Fintype.card_fin N
      _ ≤ N + Module.finrank ℚ F * N ^ 2 := Nat.le_add_right _ _
  · intro j
    unfold stdFrameFinset
    rw [Finset.mem_image]
    refine ⟨j, Finset.mem_univ j, ?_⟩
    funext i
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  · intro v hv
    unfold stdFrameFinset at hv
    rw [Finset.mem_coe, Finset.mem_image] at hv
    obtain ⟨j, _, rfl⟩ := hv
    exact (archMin_stdArchMetric F hN).2 j

/-- For $1 \le N$, `signedFrameFinset F hN` satisfies `IsWellRounded F N`. -/
theorem isWellRounded_signedFrame (F : Type u) [Field F] [NumberField F] {N : ℕ} (hN : 1 ≤ N) :
    IsWellRounded F N (signedFrameFinset F hN) := by
  classical
  have h1_le : 1 ≤ Module.finrank ℚ F * N ^ 2 :=
    Nat.mul_pos Module.finrank_pos (Nat.pow_pos hN)
  have hstd_card : (stdFrameFinset F N).card ≤ N := by
    unfold stdFrameFinset
    exact Finset.card_image_le.trans_eq (Fintype.card_fin N)
  refine ⟨?_, ⟨1, fun j ↦ ?_, by simp⟩, ⟨stdArchMetric F N, isArchMetric_stdArchMetric F N, ?_⟩⟩
  · unfold signedFrameFinset
    have hins := Finset.card_insert_le (-Pi.single ⟨0, hN⟩ (1 : 𝓞 F)) (stdFrameFinset F N)
    omega
  · unfold signedFrameFinset stdFrameFinset
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩)
    funext i
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  · intro v hv
    unfold signedFrameFinset stdFrameFinset at hv
    rcases Finset.mem_insert.mp hv with rfl | hstd
    · have he0 := (archMin_stdArchMetric F hN).2 ⟨0, hN⟩
      rw [mem_archMinVecs_iff] at he0 ⊢
      exact ⟨neg_ne_zero.mpr he0.1, (archTraceEval_neg F _ _).trans he0.2⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hstd
      exact (archMin_stdArchMetric F hN).2 j

/-- For $1 \le N$, the empty finset fails `IsWellRounded F N`. -/
theorem not_isWellRounded_empty (F : Type u) [Field F] [NumberField F] {N : ℕ} (hN : 1 ≤ N) :
    ¬ IsWellRounded F N ∅ := by
  rintro ⟨_, ⟨M, hcols, _⟩, _⟩
  exact Finset.notMem_empty _ (hcols ⟨0, hN⟩)

/-- Closed `0`-binder positive witness #1 for `IsWellRounded` over $\mathbb{Q}$. -/
theorem isWellRounded_rat_std : IsWellRounded ℚ 1 (stdFrameFinset ℚ 1) :=
  isWellRounded_stdFrame ℚ le_rfl

/-- Closed `0`-binder positive witness #2 for `IsWellRounded` over $\mathbb{Q}$. -/
theorem isWellRounded_rat_signed : IsWellRounded ℚ 1 (signedFrameFinset ℚ le_rfl) :=
  isWellRounded_signedFrame ℚ le_rfl

/-- Closed `0`-binder negative witness for `IsWellRounded` over $\mathbb{Q}$. -/
theorem not_isWellRounded_rat_empty : ¬ IsWellRounded ℚ 1 ∅ :=
  not_isWellRounded_empty ℚ le_rfl

/-- Carrier of well-rounded spanning minimal cells in $\mathcal{O}_F^N$, ordered by subset inclusion
of minimal vertex sets. -/
structure MinCell (F : Type u) [Field F] [NumberField F] (N : ℕ) where
  /-- Finite set of minimal vectors defining the Voronoï cell. -/
  verts : Finset (Fin N → 𝓞 F)
  /-- Proof that `verts` satisfies the well-rounded minimal cell axioms. -/
  wellRounded : IsWellRounded F N verts

@[scoped ext]
theorem MinCell.ext {F : Type u} [Field F] [NumberField F] {N : ℕ}
    {C₁ C₂ : MinCell F N} (h : C₁.verts = C₂.verts) : C₁ = C₂ := by
  cases C₁; cases C₂; congr

/-- Partial order on `MinCell F N` induced by subset inclusion of `verts`. -/
scoped instance instPartialOrderMinCell (F : Type u) [Field F] [NumberField F] (N : ℕ) :
    PartialOrder (MinCell F N) :=
  PartialOrder.lift MinCell.verts fun _ _ ↦ MinCell.ext

/-- Standard minimal cell `stdMinCell F hN` ($1 \le N$). -/
@[expose]
noncomputable def stdMinCell (F : Type u) [Field F] [NumberField F] {N : ℕ} (hN : 1 ≤ N) :
    MinCell F N :=
  ⟨stdFrameFinset F N, isWellRounded_stdFrame F hN⟩

/-- Signed minimal cell `signedMinCell F hN` ($1 \le N$). -/
@[expose]
noncomputable def signedMinCell (F : Type u) [Field F] [NumberField F] {N : ℕ} (hN : 1 ≤ N) :
    MinCell F N :=
  ⟨signedFrameFinset F hN, isWellRounded_signedFrame F hN⟩

/-- Strict inclusion `stdMinCell F hN < signedMinCell F hN` for every $1 \le N$. -/
theorem stdMinCell_lt_signedMinCell (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) :
    stdMinCell F hN < signedMinCell F hN := by
  classical
  change (stdFrameFinset F N) ⊂ (signedFrameFinset F hN)
  unfold signedFrameFinset stdFrameFinset
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.subset_insert _ _, fun heq ↦ ?_⟩
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_insert_self _ _)
  have h0 := congrFun hj ⟨0, hN⟩
  by_cases hj0 : j = ⟨0, hN⟩
  · subst hj0
    simp only [Pi.neg_apply, Pi.single_eq_same] at h0
    exact two_ne_zero (one_add_one_eq_two (R := 𝓞 F) ▸ eq_neg_iff_add_eq_zero.mp h0)
  · simp only [Pi.neg_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hj0),
      eq_neg_iff_add_eq_zero, zero_add] at h0
    exact one_ne_zero h0

private theorem mulVec_gl_injective (F : Type u) [Field F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) :
    Function.Injective (fun v : Fin N → 𝓞 F ↦ g.val *ᵥ v) := by
  intro v₁ v₂ h
  have hmul : g⁻¹.val *ᵥ (g.val *ᵥ v₁) = g⁻¹.val *ᵥ (g.val *ᵥ v₂) := congrArg _ h
  simpa [mulVec_mulVec] using hmul

private noncomputable def glImageFinset (F : Type u) [Field F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (S : Finset (Fin N → 𝓞 F)) : Finset (Fin N → 𝓞 F) :=
  @Finset.image _ _ (Classical.decEq (Fin N → 𝓞 F)) (fun v ↦ g.val *ᵥ v) S

private theorem mem_glImageFinset_iff (F : Type u) [Field F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (S : Finset (Fin N → 𝓞 F)) (w : Fin N → 𝓞 F) :
    w ∈ glImageFinset F g S ↔ ∃ v ∈ S, g.val *ᵥ v = w :=
  @Finset.mem_image _ _ (Classical.decEq (Fin N → 𝓞 F)) _ _ _

private theorem card_glImageFinset (F : Type u) [Field F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) (S : Finset (Fin N → 𝓞 F)) :
    (glImageFinset F g S).card = S.card := by
  let _ := Classical.decEq (Fin N → 𝓞 F)
  exact Finset.card_image_of_injective S (mulVec_gl_injective F g)

/-- Well-roundedness is preserved under linear action by `GL (Fin N) (𝓞 F)`. -/
theorem isWellRounded_image_gl (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) {S : Finset (Fin N → 𝓞 F)} (hS : IsWellRounded F N S) :
    IsWellRounded F N
      (@Finset.image _ _ (Classical.decEq (Fin N → 𝓞 F)) (fun v ↦ g.val *ᵥ v) S) := by
  change IsWellRounded F N (glImageFinset F g S)
  obtain ⟨hcard, ⟨M, hcols, hdet⟩, ⟨H, hH, hmin⟩⟩ := hS
  refine ⟨(card_glImageFinset F g S).trans_le hcard,
    ⟨g.val * M, ?_, ?_⟩,
    ⟨archCongruence F g⁻¹ H, isArchMetric_archCongruence F g⁻¹ hH, ?_⟩⟩
  · intro j
    rw [mem_glImageFinset_iff]
    refine ⟨M.col j, hcols j, ?_⟩
    funext i
    simp [Matrix.mul_apply, mulVec, dotProduct]
  · rw [det_mul]
    have hunit : IsUnit g.val.det := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply]
      exact Units.isUnit g.det
    exact mul_ne_zero hunit.ne_zero hdet
  · intro w hw
    rw [Finset.mem_coe, mem_glImageFinset_iff] at hw
    obtain ⟨v, hvS, rfl⟩ := hw
    rw [mem_archMinVecs_archCongruence_iff F g⁻¹ hH, mulVec_mulVec, Units.inv_mul, one_mulVec]
    exact hmin hvS

/-- Left action of `GL (Fin N) (𝓞 F)` on `MinCell F N` by linear action on minimal vertices. -/
noncomputable scoped instance instMulActionMinCell (F : Type u) [Field F] [NumberField F] (N : ℕ) :
    MulAction (GL (Fin N) (𝓞 F)) (MinCell F N) where
  smul g C :=
    ⟨@Finset.image _ _ (Classical.decEq (Fin N → 𝓞 F)) (fun v ↦ g.val *ᵥ v) C.verts,
      isWellRounded_image_gl F g C.wellRounded⟩
  one_smul C := by
    apply MinCell.ext
    ext w
    change w ∈ glImageFinset F 1 C.verts ↔ w ∈ C.verts
    rw [mem_glImageFinset_iff]
    simp
  mul_smul g₁ g₂ C := by
    apply MinCell.ext
    ext w
    change w ∈ glImageFinset F (g₁ * g₂) C.verts ↔
      w ∈ glImageFinset F g₁ (glImageFinset F g₂ C.verts)
    simp only [mem_glImageFinset_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨g₂.val *ᵥ v, ⟨v, hv, rfl⟩, mulVec_mulVec v g₁.val g₂.val⟩
    · rintro ⟨u, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, (mulVec_mulVec v g₁.val g₂.val).symm⟩

/-- Every $g \in \mathrm{GL}_N(\mathcal{O}_F)$ acts strictly monotonically on `MinCell F N`. -/
theorem smul_strictMono_minCell (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (g : GL (Fin N) (𝓞 F)) :
    StrictMono (fun C : MinCell F N ↦ g • C) := by
  intro C₁ C₂ hlt
  have hlt' : C₁.verts ⊂ C₂.verts := hlt
  change glImageFinset F g C₁.verts ⊂ glImageFinset F g C₂.verts
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := (mem_glImageFinset_iff F g C₁.verts w).mp hw
    exact (mem_glImageFinset_iff F g C₂.verts _).mpr ⟨v, hlt'.subset hv, rfl⟩
  · obtain ⟨v, hv₂, hv₁⟩ := Finset.exists_of_ssubset hlt'
    have hmem : g.val *ᵥ v ∈ glImageFinset F g C₁.verts :=
      heq ▸ (mem_glImageFinset_iff F g C₂.verts _).mpr ⟨v, hv₂, rfl⟩
    obtain ⟨u, hu₁, huv⟩ := (mem_glImageFinset_iff F g C₁.verts _).mp hmem
    exact hv₁ (mulVec_gl_injective F g huv ▸ hu₁)

/-- Arithmetic stabilizer subgroup $\mathrm{Stab}_{\mathrm{GL}_N(\mathcal{O}_F)}(C)$ of a minimal
cell $C \in \mathrm{MinCell}(F, N)$. -/
@[expose]
noncomputable def cellStab (F : Type u) [Field F] [NumberField F] {N : ℕ} (C : MinCell F N) :
    Subgroup (GL (Fin N) (𝓞 F)) :=
  MulAction.stabilizer (GL (Fin N) (𝓞 F)) C

/-- **Finiteness of Voronoï Minimal-Cell Stabilizers**: for every $C \in \mathrm{MinCell}(F, N)$,
`cellStab F C` is finite. -/
theorem finite_cellStab (F : Type u) [Field F] [NumberField F] {N : ℕ} (C : MinCell F N) :
    Finite (cellStab F C) := by
  classical
  obtain ⟨_, ⟨M, hcols, hdet⟩, _⟩ := C.wellRounded
  let actOnVerts : cellStab F C → (C.verts → C.verts) := fun g v ↦
    ⟨g.1.val *ᵥ v.1, by
      have heq : (g.1 • C).verts = C.verts := congrArg MinCell.verts g.2
      have hmem : g.1.val *ᵥ v.1 ∈ (g.1 • C).verts :=
        (mem_glImageFinset_iff F g.1 C.verts _).mpr ⟨v.1, v.2, rfl⟩
      rwa [heq] at hmem⟩
  have hinj : Function.Injective actOnVerts := by
    intro g₁ g₂ hact
    apply Subtype.ext
    apply Units.ext
    have hdiff_M : (g₁.1.val - g₂.1.val) * M = 0 := Matrix.ext fun i j ↦ by
      have hv := congrArg Subtype.val (congrFun hact ⟨M.col j, hcols j⟩)
      have hij := congrFun hv i
      simp only [actOnVerts, mulVec, dotProduct] at hij
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.zero_apply, sub_mul,
        Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hij
    have hadj := congrArg (fun X ↦ X * M.adjugate) hdiff_M
    rw [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, zero_mul] at hadj
    refine Matrix.ext fun i j ↦ ?_
    have hij := congrArg (fun X : Matrix (Fin N) (Fin N) (𝓞 F) ↦ X i j) hadj
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul,
      mul_eq_zero] at hij
    exact sub_eq_zero.mp (hij.resolve_left hdet)
  exact Finite.of_injective actOnVerts hinj

/-- Minkowski cardinality cap `Nat.card (cellStab F C) ≤ 3 ^ ([F : ℚ] * N ^ 2)`. -/
theorem natCard_cellStab_le_pow (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (C : MinCell F N) :
    Nat.card (cellStab F C) ≤ 3 ^ (Module.finrank ℚ F * N ^ 2) := by
  have _ : Finite (cellStab F C) := finite_cellStab F C
  exact natCard_finiteSubgroup_le_three_pow F N (cellStab F C)

/-- Cyclotomic prime-threshold coprimality: every prime $\ell > [F : \mathbb{Q}] N + 1$ is coprime
to `Nat.card (cellStab F C)`. -/
theorem coprime_card_cellStab_of_gt (F : Type u) [Field F] [NumberField F] {N ℓ : ℕ}
    (C : MinCell F N) (hℓ : ℓ.Prime) (hgt : Module.finrank ℚ F * N + 1 < ℓ) :
    Nat.Coprime ℓ (Nat.card (cellStab F C)) := by
  have _ : Finite (cellStab F C) := finite_cellStab F C
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  exact coprime_natCard_finiteSubgroup_of_gt F hgt (cellStab F C)

/-- `SouleSerreClass` membership of any module annihilated by `Nat.card (cellStab F C)`. -/
theorem isInSouleSerreClass_cellStab (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (C : MinCell F N) {M : Type*} [AddCommGroup M]
    (hann : ∀ x : M, (Nat.card (cellStab F C)) • x = 0) :
    AddCommGroup.IsInSouleSerreClass (Module.finrank ℚ F * N + 2) M := by
  have _ : Finite (cellStab F C) := finite_cellStab F C
  exact isInSouleSerreClass_of_natCard_annihilator F (cellStab F C) hann

/-- Minkowski's level-$3$ principal congruence subgroup
$\Gamma(3) = \ker\bigl(\mathrm{GL}_N(\mathcal{O}_F) \to
\mathrm{GL}_N(\mathcal{O}_F / (3))\bigr)$. -/
@[expose]
noncomputable def congThreeKer (F : Type u) [Field F] (N : ℕ) :
    Subgroup (GL (Fin N) (𝓞 F)) :=
  congruenceKer F N (natScaleIdeal F 3)

/-- **Strict Freeness of Minkowski's Level-$3$ Congruence Subgroup on Minimal Cells**:
`MulAction.stabilizer (congThreeKer F N) C = ⊥` for every $C \in \mathrm{MinCell}(F, N)$. -/
theorem stabilizer_congThreeKer_eq_bot (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (C : MinCell F N) :
    MulAction.stabilizer (congThreeKer F N) C = ⊥ := by
  have _ : Finite (cellStab F C) := finite_cellStab F C
  rw [eq_bot_iff]
  intro γ hγ
  let toCellStab : MulAction.stabilizer (congThreeKer F N) C → cellStab F C :=
    fun x ↦ ⟨x.1.1, x.2⟩
  have hinj : Function.Injective toCellStab :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun y : cellStab F C ↦ y.1) h))
  have _ : Finite (MulAction.stabilizer (congThreeKer F N) C) :=
    Finite.of_injective toCellStab hinj
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (isOfFinOrder_of_finite (⟨γ, hγ⟩ : MulAction.stabilizer (congThreeKer F N) C))
  have hpow_G : γ.1 ^ m = 1 :=
    congrArg (fun x : MulAction.stabilizer (congThreeKer F N) C ↦ x.1.1) hpow
  exact Subtype.ext
    (eq_one_of_mem_congruenceKer_oddPrime F Nat.prime_three (by decide) γ.2 hm hpow_G)

/-! ### 2. Voronoï Poset Nerve and Singly-Exponential Discriminant Orbit Bounds -/

/-- Order-complex $k$-simplices $C_0 < C_1 < \dots < C_k$ of the Voronoï minimal-cell poset
`MinCell F N`. -/
abbrev NerveSimplex (F : Type u) [Field F] [NumberField F] (N k : ℕ) : Type u :=
  StrictChain (MinCell F N) k

/-- Concrete $1$-simplex `stdMinCell F hN < signedMinCell F hN` in `NerveSimplex F N 1`
($1 \le N$). -/
@[expose]
noncomputable def edgeSimplex (F : Type u) [Field F] [NumberField F] {N : ℕ} (hN : 1 ≤ N) :
    NerveSimplex F N 1 where
  toFun i := if (i : ℕ) = 0 then stdMinCell F hN else signedMinCell F hN
  strictMono' a b hab := by
    fin_cases a <;> fin_cases b
    · exact absurd hab (lt_irrefl _)
    · simpa using stdMinCell_lt_signedMinCell F hN
    · exact absurd (show (1 : ℕ) < 0 from hab) (by omega)
    · exact absurd hab (lt_irrefl _)

/-- Left action of `GL (Fin N) (𝓞 F)` on `NerveSimplex F N k` preserving strict chains. -/
noncomputable scoped instance instMulActionNerve (F : Type u) [Field F] [NumberField F] (N k : ℕ) :
    MulAction (GL (Fin N) (𝓞 F)) (NerveSimplex F N k) where
  smul g σ := ⟨fun a ↦ g • σ a, (smul_strictMono_minCell F g).comp σ.strictMono'⟩
  one_smul σ := StrictChain.ext (funext fun a ↦ one_smul _ (σ a))
  mul_smul g₁ g₂ σ := StrictChain.ext (funext fun a ↦ mul_smul g₁ g₂ (σ a))

/-- Exposed simplicial face map on `NerveSimplex F N` omitting vertex `i`. -/
@[expose]
def nerveFace {F : Type u} [Field F] [NumberField F] {N k : ℕ}
    (i : Fin (k + 2)) (σ : NerveSimplex F N (k + 1)) : NerveSimplex F N k :=
  ⟨σ ∘ i.succAbove, σ.strictMono'.comp (Fin.strictMono_succAbove i)⟩

/-- Equivariance of simplicial faces `nerveFace` under `GL (Fin N) (𝓞 F)`. -/
@[scoped simp]
theorem face_smul_nerve (F : Type u) [Field F] [NumberField F] {N k : ℕ}
    (g : GL (Fin N) (𝓞 F)) (i : Fin (k + 2)) (σ : NerveSimplex F N (k + 1)) :
    nerveFace i (g • σ) = g • nerveFace i σ :=
  StrictChain.ext rfl

/-- Stabilizer subgroup $\mathrm{Stab}_{\mathrm{GL}_N(\mathcal{O}_F)}(\sigma)$ of a nerve
$k$-simplex $\sigma$. -/
@[expose]
noncomputable def simplexStab (F : Type u) [Field F] [NumberField F] {N k : ℕ}
    (σ : NerveSimplex F N k) :
    Subgroup (GL (Fin N) (𝓞 F)) :=
  MulAction.stabilizer (GL (Fin N) (𝓞 F)) σ

/-- Every element fixing a $k$-simplex $\sigma$ fixes its initial vertex $\sigma(0)$. -/
theorem simplexStab_le_cellStab (F : Type u) [Field F] [NumberField F] {N k : ℕ}
    (σ : NerveSimplex F N k) :
    simplexStab F σ ≤ cellStab F (σ 0) :=
  fun _ hg ↦ congrArg (fun τ : NerveSimplex F N k ↦ τ 0) hg

/-- Finiteness and Minkowski cardinality cap for every simplex stabilizer `simplexStab F σ`. -/
theorem finite_and_card_simplexStab (F : Type u) [Field F] [NumberField F] {N k : ℕ}
    (σ : NerveSimplex F N k) :
    Finite (simplexStab F σ) ∧
      Nat.card (simplexStab F σ) ≤ 3 ^ (Module.finrank ℚ F * N ^ 2) := by
  have _ : Finite (cellStab F (σ 0)) := finite_cellStab F (σ 0)
  have hfin : Finite (simplexStab F σ) :=
    Finite.of_injective (Subgroup.inclusion (simplexStab_le_cellStab F σ))
      (Subgroup.inclusion_injective _)
  exact ⟨hfin, natCard_finiteSubgroup_le_three_pow F N (simplexStab F σ)⟩

/-- Cyclotomic prime-threshold coprimality for every simplex stabilizer `simplexStab F σ`. -/
theorem coprime_card_simplexStab_of_gt (F : Type u) [Field F] [NumberField F] {N k ℓ : ℕ}
    (σ : NerveSimplex F N k) (hℓ : ℓ.Prime) (hgt : Module.finrank ℚ F * N + 1 < ℓ) :
    Nat.Coprime ℓ (Nat.card (simplexStab F σ)) := by
  have _ : Finite (simplexStab F σ) := (finite_and_card_simplexStab F σ).1
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  exact coprime_natCard_finiteSubgroup_of_gt F hgt (simplexStab F σ)

/-- `SouleSerreClass` control of positive-degree isotropy homology rows for `simplexStab F σ`. -/
theorem isInSouleSerreClass_simplexStab (F : Type u) [Field F] [NumberField F] {N k : ℕ}
    (σ : NerveSimplex F N k) {M : Type*} [AddCommGroup M]
    (hann : ∀ x : M, (Nat.card (simplexStab F σ)) • x = 0) :
    AddCommGroup.IsInSouleSerreClass (Module.finrank ℚ F * N + 2) M := by
  have _ : Finite (simplexStab F σ) := (finite_and_card_simplexStab F σ).1
  exact isInSouleSerreClass_of_natCard_annihilator F (simplexStab F σ) hann

/-- Strict freeness of `congThreeKer F N` on every nerve simplex $\sigma$. -/
theorem stabilizer_congThreeKer_simplex_eq_bot (F : Type u) [Field F] [NumberField F] {N k : ℕ}
    (σ : NerveSimplex F N k) :
    MulAction.stabilizer (congThreeKer F N) σ = ⊥ := by
  rw [eq_bot_iff]
  intro γ hγ
  have h0 : γ ∈ MulAction.stabilizer (congThreeKer F N) (σ 0) :=
    congrArg (fun τ : NerveSimplex F N k ↦ τ 0) hγ
  rwa [stabilizer_congThreeKer_eq_bot F (σ 0)] at h0

/-- Dimension vanishing of `NerveSimplex F N k` above $k > [F : \mathbb{Q}] N^2$: every strict chain
$C_0 \subsetneq \dots \subsetneq C_k$ satisfies
$N \le |C_0| < \dots < |C_k| \le N + [F : \mathbb{Q}] N^2$. -/
theorem isEmpty_nerveSimplex_of_gt (F : Type u) [Field F] [NumberField F] {N k : ℕ}
    (hgt : Module.finrank ℚ F * N ^ 2 < k) :
    IsEmpty (NerveSimplex F N k) := by
  classical
  refine ⟨fun σ ↦ ?_⟩
  have hN_le : N ≤ (σ 0).verts.card := by
    obtain ⟨_, ⟨M, hcols, hdet⟩, _⟩ := (σ 0).wellRounded
    have hcol_inj : Function.Injective M.col := by
      intro j₁ j₂ hj
      by_contra hne
      have hv0 : M *ᵥ (Pi.single j₁ (1 : 𝓞 F) - Pi.single j₂ (1 : 𝓞 F)) = 0 := by
        rw [mulVec_sub, mulVec_single, mulVec_single, MulOpposite.op_one, one_smul, one_smul,
          hj, sub_self]
      have hadj := congrArg (fun w ↦ (M.adjugate *ᵥ w) j₁) hv0
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero, Pi.smul_apply,
        Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (M := fun _ : Fin N ↦ 𝓞 F) hne,
        sub_zero, smul_eq_mul, mul_one, Pi.zero_apply] at hadj
      exact hdet hadj
    have hsub : Finset.univ.image M.col ⊆ (σ 0).verts := by
      intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact hcols j
    calc N = (Finset.univ : Finset (Fin N)).card := (Fintype.card_fin N).symm
      _ = (Finset.univ.image M.col).card := (Finset.card_image_of_injective _ hcol_inj).symm
      _ ≤ (σ 0).verts.card := Finset.card_le_card hsub
  have hstep : ∀ m : ℕ, (hm : m ≤ k) → N + m ≤ (σ ⟨m, Nat.lt_succ_of_le hm⟩).verts.card := by
    intro m
    induction m with
    | zero =>
        intro _
        exact hN_le
    | succ m ih =>
        intro hm
        have hprev := ih (Nat.le_of_succ_le hm)
        have hlt_chain : σ ⟨m, by omega⟩ < σ ⟨m + 1, Nat.lt_succ_of_le hm⟩ :=
          σ.strictMono' (show (⟨m, by omega⟩ : Fin (k + 1)) < ⟨m + 1, _⟩ by simp)
        have hcard_lt : (σ ⟨m, by omega⟩).verts.card <
            (σ ⟨m + 1, Nat.lt_succ_of_le hm⟩).verts.card :=
          Finset.card_lt_card hlt_chain
        omega
  have htop := hstep k le_rfl
  have hcap := (σ ⟨k, Nat.lt_succ_self k⟩).wellRounded.1
  omega

/-- Quotient of `NerveSimplex F N k` by the arithmetic group `GL (Fin N) (𝓞 F)`. -/
@[expose]
def OrbitSimplex (F : Type u) [Field F] [NumberField F] (N k : ℕ) : Type u :=
  Quotient (MulAction.orbitRel (GL (Fin N) (𝓞 F)) (NerveSimplex F N k))

/-- Quotient of `NerveSimplex F N k` by Minkowski's torsion-free level-$3$ congruence subgroup
`congThreeKer F N`. -/
@[expose]
def CongSimplex (F : Type u) [Field F] [NumberField F] (N k : ℕ) : Type u :=
  Quotient (MulAction.orbitRel (congThreeKer F N) (NerveSimplex F N k))

/-- Nonemptiness of `OrbitSimplex F N 1` and `CongSimplex F N 1` for every $1 \le N$. -/
theorem nonempty_orbit_and_cong_one (F : Type u) [Field F] [NumberField F] {N : ℕ} (hN : 1 ≤ N) :
    Nonempty (OrbitSimplex F N 1) ∧ Nonempty (CongSimplex F N 1) :=
  ⟨⟨Quotient.mk'' (edgeSimplex F hN)⟩, ⟨Quotient.mk'' (edgeSimplex F hN)⟩⟩

private def intModFin {K : ℕ} (z : ℤ) (Δ : ℕ) (h1 : 1 ≤ Δ) (hle : Δ ≤ K) : Fin K :=
  ⟨(z % (Δ : ℤ)).toNat, by
    have hpos : (0 : ℤ) < (Δ : ℤ) := by omega
    have hnn : 0 ≤ z % (Δ : ℤ) := Int.emod_nonneg z hpos.ne'
    have hlt : z % (Δ : ℤ) < (Δ : ℤ) := Int.emod_lt_of_pos z hpos
    omega⟩

private theorem dvd_sub_of_intModFin_eq {K : ℕ} {z₁ z₂ : ℤ} {Δ : ℕ} (h1 : 1 ≤ Δ) (hle : Δ ≤ K)
    (heq : intModFin z₁ Δ h1 hle = intModFin z₂ Δ h1 hle) :
    (Δ : ℤ) ∣ (z₂ - z₁) := by
  have hpos : (0 : ℤ) < (Δ : ℤ) := by omega
  have hnn₁ : 0 ≤ z₁ % (Δ : ℤ) := Int.emod_nonneg z₁ hpos.ne'
  have hnn₂ : 0 ≤ z₂ % (Δ : ℤ) := Int.emod_nonneg z₂ hpos.ne'
  have hnat : (z₁ % (Δ : ℤ)).toNat = (z₂ % (Δ : ℤ)).toNat := congrArg Fin.val heq
  have hmod : z₁ % (Δ : ℤ) = z₂ % (Δ : ℤ) := by omega
  exact Int.ModEq.dvd hmod

/-- **Hermite–Minkowski–Voronoï $\mathrm{GL}_N(\mathcal{O}_F)$-Orbit Bound**: for every $1 \le N$
and every $k \in \mathbb{N}$, `OrbitSimplex F N k` is finite and satisfies
`Nat.card (OrbitSimplex F N k) ≤ (2 * |D_F|) ^ (46 * ([F : ℚ] * N) ^ 6)`. -/
theorem finite_and_card_orbitSimplex (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) (k : ℕ) :
    Finite (OrbitSimplex F N k) ∧
      Nat.card (OrbitSimplex F N k) ≤
        (2 * (NumberField.discr F).natAbs) ^ (46 * (Module.finrank ℚ F * N) ^ 6) := by
  classical
  let d : ℕ := Module.finrank ℚ F
  let m : ℕ := d * N
  let D : ℕ := (NumberField.discr F).natAbs
  let T : ℕ := 2 * D
  have hd : 1 ≤ d := Module.finrank_pos
  have hm : 1 ≤ m := Nat.mul_pos hd hN
  have hD : 1 ≤ D := Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  have hT : 2 ≤ T := by omega
  by_cases hk : d * N ^ 2 < k
  · have hemp_nerve : IsEmpty (NerveSimplex F N k) := isEmpty_nerveSimplex_of_gt F hk
    have _ : IsEmpty (OrbitSimplex F N k) :=
      ⟨fun q ↦ Quotient.inductionOn q fun σ ↦ hemp_nerve.false σ⟩
    let _ : Fintype (OrbitSimplex F N k) := Fintype.ofIsEmpty
    refine ⟨Finite.of_fintype (OrbitSimplex F N k), ?_⟩
    rw [Nat.card_eq_fintype_card]
    exact Nat.zero_le _
  · have hk_le : k ≤ d * N ^ 2 := le_of_not_gt hk
    let K : ℕ := frameDetCap F N
    have hK : 1 ≤ K := one_le_frameDetCap F N
    obtain ⟨hB_fin, hB_ncard⟩ := ncard_normBddInts_nat_le F hK
    let BFinset : Finset (𝓞 F) := hB_fin.toFinset
    let SType := Fin N → BFinset
    let L : ℕ := N + d * N ^ 2
    let FrameCode := Fin K × (Fin N → Fin N → Fin d → Fin K)
    let FullCode := FrameCode × (Fin L → Option SType) × (Fin (k + 1) → Fin L → Bool)
    let repOf : OrbitSimplex F N k → NerveSimplex F N k := Quotient.out
    have hframe_of : ∀ q : OrbitSimplex F N k,
        ∃ M : Matrix (Fin N) (Fin N) (𝓞 F),
          (∀ j : Fin N, M.col j ∈ ((repOf q) 0).verts) ∧ M.det ≠ 0 :=
      fun q ↦ ((repOf q) 0).wellRounded.2.1
    have hmetric_of : ∀ q : OrbitSimplex F N k,
        ∃ H : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ,
          IsArchMetric F N H ∧ (((repOf q) ⟨k, Nat.lt_succ_self k⟩).verts : Set _) ⊆
            archMinVecs F H :=
      fun q ↦ ((repOf q) ⟨k, Nat.lt_succ_self k⟩).wellRounded.2.2
    choose MOf hMOf_cols hMOf_det using hframe_of
    choose HOf hHOf_met hHOf_sub using hmetric_of
    have hsub_top : ∀ (q : OrbitSimplex F N k) (a : Fin (k + 1)),
        ((repOf q) a).verts ⊆ ((repOf q) ⟨k, Nat.lt_succ_self k⟩).verts :=
      fun q a ↦ (repOf q).strictMono'.monotone (Fin.le_last a)
    have hMOf_min : ∀ (q : OrbitSimplex F N k) (j : Fin N),
        (MOf q).col j ∈ archMinVecs F (HOf q) :=
      fun q j ↦ hHOf_sub q (hsub_top q 0 (hMOf_cols q j))
    have hnorm_bounds : ∀ q : OrbitSimplex F N k,
        1 ≤ frameNorm F (MOf q) ∧ frameNorm F (MOf q) ≤ K :=
      fun q ↦ frameNorm_le_cap F hN (hHOf_met q) (hMOf_min q) (hMOf_det q)
    have hcramer_mem : ∀ (q : OrbitSimplex F N k)
        (v : ((repOf q) ⟨k, Nat.lt_succ_self k⟩).verts) (r : Fin N),
        cramerNum F (MOf q) v.1 r ∈ BFinset := by
      intro q v r
      rw [Set.Finite.mem_toFinset]
      exact cramerNum_mem_normBddInts F hN (hHOf_met q) (hMOf_min q) (hMOf_det q)
        (hHOf_sub q v.2) r
    let encode : OrbitSimplex F N k → FullCode := fun q ↦
      let Δ := frameNorm F (MOf q)
      have hΔ1 : 1 ≤ Δ := (hnorm_bounds q).1
      have hΔK : Δ ≤ K := (hnorm_bounds q).2
      let fcode : FrameCode := (⟨Δ - 1, by omega⟩,
        fun i j l ↦ intModFin ((intBasis F).repr (MOf q i j) l) Δ hΔ1 hΔK)
      let topV := ((repOf q) ⟨k, Nat.lt_succ_self k⟩).verts
      let eqv := topV.equivFin
      let listTop : Fin L → Option SType := fun idx ↦
        if h : idx.val < topV.card then
          let v := eqv.symm ⟨idx.val, h⟩
          some fun r ↦ ⟨cramerNum F (MOf q) v.1 r, hcramer_mem q v r⟩
        else none
      let mask : Fin (k + 1) → Fin L → Bool := fun a idx ↦
        if h : idx.val < topV.card then
          decide ((eqv.symm ⟨idx.val, h⟩).1 ∈ ((repOf q) a).verts)
        else false
      (fcode, listTop, mask)
    have hinj : Function.Injective encode := by
      intro q₁ q₂ henc
      have hfcode : (encode q₁).1 = (encode q₂).1 := congrArg Prod.fst henc
      have hlist : (encode q₁).2.1 = (encode q₂).2.1 := congrArg (fun x ↦ x.2.1) henc
      have hmask : (encode q₁).2.2 = (encode q₂).2.2 := congrArg (fun x ↦ x.2.2) henc
      have hΔ1_1 := (hnorm_bounds q₁).1
      have hΔK_1 := (hnorm_bounds q₁).2
      have hΔ1_2 := (hnorm_bounds q₂).1
      have hΔ_eq : frameNorm F (MOf q₁) = frameNorm F (MOf q₂) := by
        have hval : frameNorm F (MOf q₁) - 1 = frameNorm F (MOf q₂) - 1 :=
          congrArg (fun p : FrameCode ↦ p.1.val) hfcode
        omega
      have hmod_dvd : ∀ (i j : Fin N) (l : Fin d),
          (frameNorm F (MOf q₁) : ℤ) ∣
            ((intBasis F).repr (MOf q₂ i j) l - (intBasis F).repr (MOf q₁ i j) l) := by
        intro i j l
        have hentry : (encode q₁).1.2 i j l = (encode q₂).1.2 i j l := by
          rw [hfcode]
        dsimp only [encode] at hentry
        have hentry' : intModFin ((intBasis F).repr (MOf q₁ i j) l) (frameNorm F (MOf q₁))
            hΔ1_1 hΔK_1 =
            intModFin ((intBasis F).repr (MOf q₂ i j) l) (frameNorm F (MOf q₁))
              hΔ1_1 hΔK_1 := by
          convert hentry using 2
        exact dvd_sub_of_intModFin_eq hΔ1_1 hΔK_1 hentry'
      obtain ⟨g, hgM⟩ := exists_gl_mul_of_mod_frameNorm F (hMOf_det q₁) (hMOf_det q₂)
        hΔ_eq hmod_dvd
      have hset_eq : ∀ (q : OrbitSimplex F N k) (a : Fin (k + 1)) (u : Fin N → 𝓞 F),
          (∃ v ∈ ((repOf q) a).verts, cramerNum F (MOf q) v = u) ↔
            ∃ idx : Fin L, (encode q).2.2 a idx = true ∧
              ∃ s : SType, (encode q).2.1 idx = some s ∧ (fun r ↦ (s r).1) = u := by
        intro q a u
        let topV := ((repOf q) ⟨k, Nat.lt_succ_self k⟩).verts
        let eqv := topV.equivFin
        constructor
        · rintro ⟨v, hva, rfl⟩
          have hvtop : v ∈ topV := hsub_top q a hva
          let pos := eqv ⟨v, hvtop⟩
          have hlt : pos.val < L := pos.isLt.trans_le ((repOf q) ⟨k, _⟩).wellRounded.1
          let idx : Fin L := ⟨pos.val, hlt⟩
          have hidx_lt : idx.val < topV.card := pos.isLt
          have hsymm : eqv.symm ⟨idx.val, hidx_lt⟩ = ⟨v, hvtop⟩ := eqv.symm_apply_apply _
          refine ⟨idx, ?_, ⟨fun r ↦ ⟨cramerNum F (MOf q) v r, hcramer_mem q ⟨v, hvtop⟩ r⟩,
            ?_, rfl⟩⟩
          · dsimp only [encode]
            split_ifs with h'
            · rw [hsymm]
              exact decide_eq_true_eq.mpr hva
            · exact absurd hidx_lt h'
          · dsimp only [encode]
            split_ifs with h'
            · congr 1
              funext r
              apply Subtype.ext
              rw [hsymm]
            · exact absurd hidx_lt h'
        · rintro ⟨idx, hmk, s, hls, rfl⟩
          dsimp only [encode] at hmk hls
          split_ifs at hmk hls with hidx
          · have hva : (eqv.symm ⟨idx.val, hidx⟩).1 ∈ ((repOf q) a).verts :=
              decide_eq_true_eq.mp hmk
            have hs : (fun r ↦ ⟨cramerNum F (MOf q) (eqv.symm ⟨idx.val, hidx⟩).1 r,
                hcramer_mem q (eqv.symm ⟨idx.val, hidx⟩) r⟩) = s :=
              Option.some.inj hls
            refine ⟨(eqv.symm ⟨idx.val, hidx⟩).1, hva, ?_⟩
            funext r
            exact congrArg (fun f : SType ↦ (f r).1) hs
      have hverts_eq : ∀ a : Fin (k + 1), ((repOf q₂) a).verts = (g • (repOf q₁) a).verts := by
        intro a
        ext w
        have hmem_rhs : w ∈ (g • (repOf q₁) a).verts ↔ ∃ v₁ ∈ ((repOf q₁) a).verts,
            g.val *ᵥ v₁ = w := mem_glImageFinset_iff F g ((repOf q₁) a).verts w
        rw [hmem_rhs]
        constructor
        · intro hw
          have hu₂ : ∃ v₂ ∈ ((repOf q₂) a).verts,
              cramerNum F (MOf q₂) v₂ = cramerNum F (MOf q₂) w := ⟨w, hw, rfl⟩
          rw [hset_eq q₂ a, ← hlist, ← hmask, ← hset_eq q₁ a] at hu₂
          obtain ⟨v₁, hv₁, hc₁⟩ := hu₂
          refine ⟨v₁, hv₁, ?_⟩
          apply cramerNum_injective F (hMOf_det q₂)
          rw [hgM, cramerNum_gl_mul F g (hMOf_det q₁) v₁, ← hgM]
          exact hc₁
        · rintro ⟨v₁, hv₁, rfl⟩
          have hu₁ : ∃ v ∈ ((repOf q₁) a).verts,
              cramerNum F (MOf q₁) v = cramerNum F (MOf q₁) v₁ := ⟨v₁, hv₁, rfl⟩
          rw [hset_eq q₁ a, hlist, hmask, ← hset_eq q₂ a] at hu₁
          obtain ⟨v₂, hv₂, hc₂⟩ := hu₁
          have heq_v : v₂ = g.val *ᵥ v₁ := by
            apply cramerNum_injective F (hMOf_det q₂)
            rw [hc₂, hgM, cramerNum_gl_mul F g (hMOf_det q₁) v₁]
          rwa [← heq_v]
      have hrep_eq : repOf q₂ = g • repOf q₁ :=
        StrictChain.ext (funext fun a ↦ MinCell.ext (hverts_eq a))
      have hrel : MulAction.orbitRel (GL (Fin N) (𝓞 F)) (NerveSimplex F N k)
          (repOf q₂) (repOf q₁) := ⟨g, hrep_eq.symm⟩
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact (Quotient.sound hrel).symm
    have hfin_orb : Finite (OrbitSimplex F N k) := Finite.of_injective encode hinj
    refine ⟨hfin_orb, ?_⟩
    have h6K_le : 6 * K ≤ T ^ (5 * m ^ 2) := six_frameDetCap_le_pow F hN
    have hK_le_6K : K ≤ 6 * K := by omega
    have hB_card : BFinset.card ≤ (6 * K) ^ (3 * d ^ 2) := by
      have hnc : BFinset.card = (normBddInts F (K : ℝ)).ncard := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      exact hnc.trans_le hB_ncard
    have hB_pos : 1 ≤ BFinset.card := by
      refine Finset.card_pos.mpr ⟨0, ?_⟩
      rw [Set.Finite.mem_toFinset]
      exact zero_mem_normBddInts F (by positivity)
    have hd_sq : d ≤ d ^ 2 := by rw [sq]; exact Nat.le_mul_self d
    have hN_sq : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_self N
    have hm_sq : m ≤ m ^ 2 := by rw [sq]; exact Nat.le_mul_self m
    have hdN2_m2 : d * N ^ 2 ≤ m ^ 2 := by
      calc d * N ^ 2 ≤ d ^ 2 * N ^ 2 := Nat.mul_le_mul_right _ hd_sq
        _ = m ^ 2 := by dsimp [m]; ring
    have hS_card : Fintype.card SType ≤ T ^ (15 * m ^ 4) := by
      have hd2N : d ^ 2 * N ≤ m ^ 2 := by
        calc d ^ 2 * N ≤ d ^ 2 * N ^ 2 := Nat.mul_le_mul_left _ hN_sq
          _ = m ^ 2 := by dsimp [m]; ring
      calc Fintype.card SType
          = BFinset.card ^ N := by simp [SType]
        _ ≤ ((6 * K) ^ (3 * d ^ 2)) ^ N := Nat.pow_le_pow_left hB_card N
        _ = (6 * K) ^ (3 * (d ^ 2 * N)) := by
            rw [← pow_mul]
            ring_nf
        _ ≤ (6 * K) ^ (3 * m ^ 2) :=
            Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 3 hd2N)
        _ ≤ (T ^ (5 * m ^ 2)) ^ (3 * m ^ 2) := Nat.pow_le_pow_left h6K_le _
        _ = T ^ (15 * m ^ 4) := by
            rw [← pow_mul]
            ring_nf
    have hS_pos : 1 ≤ Fintype.card SType := by
      rw [show Fintype.card SType = BFinset.card ^ N by simp [SType]]
      exact Nat.one_le_pow N _ hB_pos
    have hm4_pos : 1 ≤ m ^ 4 := Nat.one_le_pow 4 m hm
    have hOpt_card : Fintype.card (Option SType) ≤ T ^ (16 * m ^ 4) := by
      have h1 : Fintype.card (Option SType) = Fintype.card SType + 1 := Fintype.card_option
      have h2 : Fintype.card SType + 1 ≤ 2 * Fintype.card SType := by omega
      calc Fintype.card (Option SType)
          ≤ 2 * Fintype.card SType := h1.trans_le h2
        _ ≤ T * T ^ (15 * m ^ 4) := Nat.mul_le_mul hT hS_card
        _ = T ^ (1 + 15 * m ^ 4) := by rw [pow_add, pow_one]
        _ ≤ T ^ (16 * m ^ 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have hL_le : L ≤ 2 * m ^ 2 := by
      have hN_m2 : N ≤ m ^ 2 := (Nat.le_mul_of_pos_left N hd).trans hm_sq
      change N + d * N ^ 2 ≤ 2 * m ^ 2
      omega
    have hList_card : Fintype.card (Fin L → Option SType) ≤ T ^ (32 * m ^ 6) := by
      calc Fintype.card (Fin L → Option SType)
          = (Fintype.card (Option SType)) ^ L := by simp
        _ ≤ (T ^ (16 * m ^ 4)) ^ L := Nat.pow_le_pow_left hOpt_card L
        _ ≤ (T ^ (16 * m ^ 4)) ^ (2 * m ^ 2) :=
            Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hL_le
        _ = T ^ (32 * m ^ 6) := by
            rw [← pow_mul]
            ring_nf
    have hMask_card : Fintype.card (Fin (k + 1) → Fin L → Bool) ≤ T ^ (4 * m ^ 4) := by
      have hk_m2 : k ≤ m ^ 2 := hk_le.trans hdN2_m2
      have hm2_pos : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
      have hprod_exp : (k + 1) * L ≤ 4 * m ^ 4 := by
        calc (k + 1) * L ≤ (2 * m ^ 2) * (2 * m ^ 2) := Nat.mul_le_mul (by omega) hL_le
          _ = 4 * m ^ 4 := by ring
      calc Fintype.card (Fin (k + 1) → Fin L → Bool)
          = (2 ^ L) ^ (k + 1) := by simp
        _ = 2 ^ (L * (k + 1)) := (pow_mul 2 L (k + 1)).symm
        _ = 2 ^ ((k + 1) * L) := by rw [mul_comm]
        _ ≤ 2 ^ (4 * m ^ 4) := Nat.pow_le_pow_right (by norm_num) hprod_exp
        _ ≤ T ^ (4 * m ^ 4) := Nat.pow_le_pow_left hT _
    have hFrame_card : Fintype.card FrameCode ≤ T ^ (10 * m ^ 4) := by
      have h1 : Fintype.card FrameCode = K * K ^ (d * N ^ 2) := by
        simp only [FrameCode, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, prod_const,
          card_univ]
        rw [← pow_mul, ← pow_mul]
        congr 2
        ring
      have hm2_pos : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
      have hexp : 1 + d * N ^ 2 ≤ 2 * m ^ 2 := by omega
      calc Fintype.card FrameCode
          = K ^ (1 + d * N ^ 2) := by rw [h1, pow_add, pow_one]
        _ ≤ (6 * K) ^ (1 + d * N ^ 2) := Nat.pow_le_pow_left hK_le_6K _
        _ ≤ (6 * K) ^ (2 * m ^ 2) := Nat.pow_le_pow_right (by omega) hexp
        _ ≤ (T ^ (5 * m ^ 2)) ^ (2 * m ^ 2) := Nat.pow_le_pow_left h6K_le _
        _ = T ^ (10 * m ^ 4) := by
            rw [← pow_mul]
            ring_nf
    calc Nat.card (OrbitSimplex F N k)
        ≤ Nat.card FullCode := Nat.card_le_card_of_injective encode hinj
      _ = Fintype.card FrameCode *
            (Fintype.card (Fin L → Option SType) *
              Fintype.card (Fin (k + 1) → Fin L → Bool)) := by
          simp only [Nat.card_eq_fintype_card, FullCode, Fintype.card_prod]
      _ ≤ T ^ (10 * m ^ 4) * (T ^ (32 * m ^ 6) * T ^ (4 * m ^ 4)) :=
          Nat.mul_le_mul hFrame_card (Nat.mul_le_mul hList_card hMask_card)
      _ = T ^ (10 * m ^ 4 + 32 * m ^ 6 + 4 * m ^ 4) := by
          rw [← pow_add, ← pow_add, add_assoc]
      _ ≤ T ^ (46 * m ^ 6) := by
          have hm4_le_m6 : m ^ 4 ≤ m ^ 6 := Nat.pow_le_pow_right hm (by omega)
          exact Nat.pow_le_pow_right (by omega) (by omega)

private theorem nat_pow_twoDiscr_le_nfCellBound (F : Type u) [Field F] [NumberField F]
    (C B N : ℕ) {n : ℕ}
    (hn : n ≤ (2 * (NumberField.discr F).natAbs) ^ (C * (Module.finrank ℚ F * N) ^ B)) :
    (n : ℝ) ≤ nfCellBound F (C : ℝ) B N := by
  let T : ℕ := 2 * (NumberField.discr F).natAbs
  have hD : 1 ≤ (NumberField.discr F).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    change (0 : ℝ) < ((2 * (NumberField.discr F).natAbs : ℕ) : ℝ)
    exact_mod_cast (by omega : 0 < 2 * (NumberField.discr F).natAbs)
  have hle_R : (n : ℝ) ≤ (T : ℝ) ^ (C * (Module.finrank ℚ F * N) ^ B) := by exact_mod_cast hn
  refine hle_R.trans_eq ?_
  rw [nfCellBound_eq, ← Real.exp_log hT_pos, ← Real.exp_nat_mul]
  congr 1
  dsimp only [T]
  push_cast
  ring

/-- Singly-exponential `nfCellBound F 46 6 N` envelope bound on `Nat.card (OrbitSimplex F N k)` for
every $1 \le N$ and $k \in \mathbb{N}$. -/
theorem natCard_orbitSimplex_le_nf (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) (k : ℕ) :
    (Nat.card (OrbitSimplex F N k) : ℝ) ≤ nfCellBound F 46 6 N :=
  nat_pow_twoDiscr_le_nfCellBound F 46 6 N (finite_and_card_orbitSimplex F hN k).2

/-- **Hermite–Minkowski–Voronoï Level-$3$ Congruence Orbit Bound**: for every $1 \le N$ and every
$k \in \mathbb{N}$, `CongSimplex F N k` is finite and satisfies
`Nat.card (CongSimplex F N k) ≤ (2 * |D_F|) ^ (48 * ([F : ℚ] * N) ^ 6)`. -/
theorem finite_and_card_congSimplex (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) (k : ℕ) :
    Finite (CongSimplex F N k) ∧
      Nat.card (CongSimplex F N k) ≤
        (2 * (NumberField.discr F).natAbs) ^ (48 * (Module.finrank ℚ F * N) ^ 6) := by
  classical
  obtain ⟨hfin_orb, hcard_orb⟩ := finite_and_card_orbitSimplex F hN k
  let _ : Fintype (OrbitSimplex F N k) := Fintype.ofFinite (OrbitSimplex F N k)
  let d : ℕ := Module.finrank ℚ F
  let m : ℕ := d * N
  let T : ℕ := 2 * (NumberField.discr F).natAbs
  have hd : 1 ≤ d := Module.finrank_pos
  have hm : 1 ≤ m := Nat.mul_pos hd hN
  have hD : 1 ≤ (NumberField.discr F).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  have hT : 2 ≤ T := by omega
  let projOrb : CongSimplex F N k → OrbitSimplex F N k :=
    Quotient.map' id fun _ _ ⟨γ, hγ⟩ ↦ ⟨γ.1, hγ⟩
  have hex_g : ∀ c : CongSimplex F N k,
      ∃ g : GL (Fin N) (𝓞 F), g • Quotient.out (projOrb c) = Quotient.out c := by
    intro c
    have hq : Quotient.mk'' (Quotient.out c) = projOrb c := by
      conv_rhs => rw [← Quotient.out_eq c]
      rfl
    have hrel : MulAction.orbitRel (GL (Fin N) (𝓞 F)) (NerveSimplex F N k)
        (Quotient.out c) (Quotient.out (projOrb c)) :=
      Quotient.exact (hq.trans (Quotient.out_eq (projOrb c)).symm)
    exact hrel
  choose gOf hgOf using hex_g
  let ModThree := Fin N → Fin N → Fin d → ZMod 3
  let modThreeOf : GL (Fin N) (𝓞 F) → ModThree := fun g i j l ↦
    ((intBasis F).repr (g.val i j) l : ZMod 3)
  let encodeCong : CongSimplex F N k → OrbitSimplex F N k × ModThree :=
    fun c ↦ (projOrb c, modThreeOf (gOf c))
  have hinj : Function.Injective encodeCong := by
    intro c₁ c₂ henc
    have hproj : projOrb c₁ = projOrb c₂ := congrArg Prod.fst henc
    have hmod : modThreeOf (gOf c₁) = modThreeOf (gOf c₂) := congrArg Prod.snd henc
    let g₁ := gOf c₁
    let g₂ := gOf c₂
    have hentry_mem : ∀ i j : Fin N, (g₂.val - g₁.val) i j ∈ natScaleIdeal F 3 := by
      intro i j
      have hl_dvd : ∀ l : Fin d,
          (3 : ℤ) ∣ ((intBasis F).repr ((g₂.val - g₁.val) i j) l) := by
        intro l
        change (3 : ℤ) ∣ (intBasis F).repr (g₂.val i j - g₁.val i j) l
        rw [map_sub, Finsupp.sub_apply]
        have hz : (((intBasis F).repr (g₂.val i j) l -
            (intBasis F).repr (g₁.val i j) l : ℤ) : ZMod 3) = 0 := by
          rw [Int.cast_sub, sub_eq_zero]
          exact (congrFun (congrFun (congrFun hmod i) j) l).symm
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hz
      choose ql hql using hl_dvd
      rw [natScaleIdeal_def, Ideal.mem_span_singleton]
      refine ⟨∑ l : Fin d, ql l • intBasis F l, ?_⟩
      refine ((intBasis F).sum_repr ((g₂.val - g₁.val) i j)).symm.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hql l, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul]
      simp [mul_assoc]
    have hmem_ker : g₂ * g₁⁻¹ ∈ congThreeKer F N := by
      change g₂ * g₁⁻¹ ∈ congruenceKer F N (natScaleIdeal F 3)
      rw [mem_congruenceKer_iff]
      intro i j
      have hmul_sub : ((g₂ * g₁⁻¹).val - 1) i j =
          ∑ s : Fin N, (g₂.val - g₁.val) i s * g₁⁻¹.val s j := by
        have hm : (g₂ * g₁⁻¹).val - 1 = (g₂.val - g₁.val) * g₁⁻¹.val := by
          rw [sub_mul, Units.val_mul, Units.mul_inv]
        rw [hm, Matrix.mul_apply]
      rw [hmul_sub]
      exact (natScaleIdeal F 3).sum_mem fun s _ ↦
        (natScaleIdeal F 3).mul_mem_right _ (hentry_mem i s)
    let γ : congThreeKer F N := ⟨g₂ * g₁⁻¹, hmem_ker⟩
    have hact : γ • Quotient.out c₁ = Quotient.out c₂ := by
      change (g₂ * g₁⁻¹) • Quotient.out c₁ = Quotient.out c₂
      rw [← hgOf c₁, ← hgOf c₂, hproj, mul_smul, inv_smul_smul]
    have hrel : MulAction.orbitRel (congThreeKer F N) (NerveSimplex F N k)
        (Quotient.out c₂) (Quotient.out c₁) := ⟨γ, hact⟩
    rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
    exact (Quotient.sound hrel).symm
  have hfin_cong : Finite (CongSimplex F N k) := Finite.of_injective encodeCong hinj
  refine ⟨hfin_cong, ?_⟩
  have hmod_card : Nat.card ModThree ≤ T ^ (2 * m ^ 2) := by
    have hcard3 : Nat.card ModThree = 3 ^ (d * N ^ 2) := by
      rw [Nat.card_eq_fintype_card]
      simp only [ModThree, Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin]
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    have hd_sq : d ≤ d ^ 2 := by rw [sq]; exact Nat.le_mul_self d
    have hdN2 : d * N ^ 2 ≤ m ^ 2 := by
      calc d * N ^ 2 ≤ d ^ 2 * N ^ 2 := Nat.mul_le_mul_right _ hd_sq
        _ = m ^ 2 := by dsimp [m]; ring
    calc Nat.card ModThree
        = 3 ^ (d * N ^ 2) := hcard3
      _ ≤ 4 ^ (d * N ^ 2) := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 4 ^ (m ^ 2) := Nat.pow_le_pow_right (by norm_num) hdN2
      _ = 2 ^ (2 * m ^ 2) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ ≤ T ^ (2 * m ^ 2) := Nat.pow_le_pow_left hT _
  calc Nat.card (CongSimplex F N k)
      ≤ Nat.card (OrbitSimplex F N k × ModThree) :=
        Nat.card_le_card_of_injective encodeCong hinj
    _ = Nat.card (OrbitSimplex F N k) * Nat.card ModThree := Nat.card_prod _ _
    _ ≤ T ^ (46 * m ^ 6) * T ^ (2 * m ^ 2) := Nat.mul_le_mul hcard_orb hmod_card
    _ = T ^ (46 * m ^ 6 + 2 * m ^ 2) := (pow_add T _ _).symm
    _ ≤ T ^ (48 * m ^ 6) := by
        have hm2_le_m6 : m ^ 2 ≤ m ^ 6 := Nat.pow_le_pow_right hm (by omega)
        exact Nat.pow_le_pow_right (by omega) (by omega)

/-- Singly-exponential `nfCellBound F 48 6 N` envelope bound on `Nat.card (CongSimplex F N k)` for
every $1 \le N$ and $k \in \mathbb{N}$. -/
theorem natCard_congSimplex_le_nf (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) (k : ℕ) :
    (Nat.card (CongSimplex F N k) : ℝ) ≤ nfCellBound F 48 6 N :=
  nat_pow_twoDiscr_le_nfCellBound F 48 6 N (finite_and_card_congSimplex F hN k).2

/-- Soulé weight-$i$ specialization ($1 \le i$, $N = 2 i + 1$, $k \le 2 i$): both
`OrbitSimplex F (2 * i + 1) k` and `CongSimplex F (2 * i + 1) k` are bounded by
`nfCellBound F (48 * 3 ^ 6) 6 i`. -/
theorem natCard_nerve_soule_le (F : Type u) [Field F] [NumberField F] {i k : ℕ}
    (hi : 1 ≤ i) (_hk : k ≤ 2 * i) :
    (Nat.card (OrbitSimplex F (2 * i + 1) k) : ℝ) ≤ nfCellBound F (48 * 3 ^ 6) 6 i ∧
      (Nat.card (CongSimplex F (2 * i + 1) k) : ℝ) ≤ nfCellBound F (48 * 3 ^ 6) 6 i := by
  have h2i1_le_3i : 2 * i + 1 ≤ 3 * i := by omega
  have hscale : nfCellBound F 48 6 (2 * i + 1) ≤ nfCellBound F (48 * 3 ^ 6) 6 i := by
    have hmono := nfCellBound_mono F (B₁ := 6) (B₂ := 6) (by norm_num : (0 : ℝ) ≤ 48)
      le_rfl le_rfl (by omega : 1 ≤ 2 * i + 1) h2i1_le_3i
    refine hmono.trans_eq ?_
    rw [nfCellBound_eq, nfCellBound_eq]
    congr 1
    push_cast
    ring
  have horb := (natCard_orbitSimplex_le_nf F (by omega : 1 ≤ 2 * i + 1) k).trans
    (nfCellBound_mono F (B₁ := 6) (B₂ := 6) (by norm_num) (by norm_num : (46 : ℝ) ≤ 48)
      le_rfl (by omega) le_rfl)
  have hcong := natCard_congSimplex_le_nf F (by omega : 1 ≤ 2 * i + 1) k
  exact ⟨horb.trans hscale, hcong.trans hscale⟩

/-! ### 3. Equivariant Nerve Chain Complex and Homology Torsion Caps over $\mathbb{Z}$ and
$\mathbb{Z}_\ell$ -/

private theorem val_succAbove_eq {n : ℕ} (p : Fin (n + 1)) (y : Fin n) :
    (p.succAbove y).val = if y.val < p.val then y.val else y.val + 1 := by
  rcases lt_or_ge y.castSucc p with h | h
  · rw [Fin.succAbove_of_castSucc_lt p y h, Fin.val_castSucc,
      ite_eq_left (show y.val < p.val from h)]
  · rw [Fin.succAbove_of_le_castSucc p y h, Fin.val_succ,
      ite_eq_right (not_lt_of_ge (show p.val ≤ y.val from h))]

private theorem val_predAbove_eq {n : ℕ} (p : Fin n) (x : Fin (n + 1)) :
    (p.predAbove x).val = if x.val ≤ p.val then x.val else x.val - 1 := by
  rcases le_or_gt x p.castSucc with h | h
  · rw [Fin.predAbove_of_le_castSucc p x h, Fin.coe_castPred,
      ite_eq_left (show x.val ≤ p.val from h)]
  · have hx0 : x ≠ 0 := Fin.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le p.val) h)
    rw [Fin.predAbove_of_castSucc_lt p x h, Fin.val_pred x hx0,
      ite_eq_right (not_le_of_gt (show p.val < x.val from h))]

private def swapFaces (p : ℕ) : Fin (p + 2) × Fin (p + 1) ≃ Fin (p + 2) × Fin (p + 1) where
  toFun q := (q.1.succAbove q.2, q.2.predAbove q.1)
  invFun q := (q.1.succAbove q.2, q.2.predAbove q.1)
  left_inv q := Prod.ext (Fin.succAbove_succAbove_predAbove q.1 q.2)
    (Fin.predAbove_predAbove_succAbove q.1 q.2)
  right_inv q := Prod.ext (Fin.succAbove_succAbove_predAbove q.1 q.2)
    (Fin.predAbove_predAbove_succAbove q.1 q.2)

private theorem sign_swapFaces (p : ℕ) (q : Fin (p + 2) × Fin (p + 1)) :
    ((-1 : ℤ) ^ (q.1.succAbove q.2 : ℕ) * (-1 : ℤ) ^ (q.2.predAbove q.1 : ℕ)) =
      -((-1 : ℤ) ^ (q.1 : ℕ) * (-1 : ℤ) ^ (q.2 : ℕ)) := by
  rw [val_succAbove_eq, val_predAbove_eq, ← pow_add, ← pow_add]
  split_ifs with h1 h2 h2
  · omega
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q.1.val ≠ 0)
    rw [hm, show q.2.val + (m + 1 - 1) = q.2.val + m by omega,
      show m + 1 + q.2.val = (q.2.val + m) + 1 by omega, pow_succ]
    ring
  · rw [show q.2.val + 1 + q.1.val = (q.1.val + q.2.val) + 1 by omega, pow_succ]
    ring
  · omega

private noncomputable def finEquivOfCard {α : Type*} [Finite α] : α ≃ Fin (Nat.card α) :=
  let _ : Fintype α := Fintype.ofFinite α
  (Fintype.equivFin α).trans (finCongr Nat.card_eq_fintype_card.symm)

private noncomputable def faceBdryMat (X : ℕ → Type u)
    (face : ∀ k : ℕ, Fin (k + 2) → X (k + 1) → X k) (k : ℕ) :
    Matrix (Fin (Nat.card (X k))) (Fin (Nat.card (X (k + 1)))) ℤ :=
  @dite _ (Finite (X k) ∧ Finite (X (k + 1))) (Classical.propDecidable _)
    (fun h ↦
      let e₀ : X k ≃ Fin (Nat.card (X k)) := @finEquivOfCard (X k) h.1
      let e₁ : X (k + 1) ≃ Fin (Nat.card (X (k + 1))) := @finEquivOfCard (X (k + 1)) h.2
      Matrix.of fun row col ↦
        ∑ j : Fin (k + 2), if e₀ (face k j (e₁.symm col)) = row then (-1 : ℤ) ^ (j : ℕ) else 0)
    (fun _ ↦ 0)

private theorem faceBdryMat_mul_eq_zero (X : ℕ → Type u)
    (face : ∀ k : ℕ, Fin (k + 2) → X (k + 1) → X k)
    (hfin : ∀ k : ℕ, Finite (X k))
    (hswap : ∀ (k : ℕ) (q : Fin (k + 3) × Fin (k + 2)) (x : X (k + 2)),
      face k (q.2.predAbove q.1) (face (k + 1) (q.1.succAbove q.2) x) =
        face k q.2 (face (k + 1) q.1 x))
    (k : ℕ) :
    faceBdryMat X face k * faceBdryMat X face (k + 1) = 0 := by
  classical
  have hf₀ : Finite (X k) ∧ Finite (X (k + 1)) := ⟨hfin k, hfin (k + 1)⟩
  have hf₁ : Finite (X (k + 1)) ∧ Finite (X (k + 2)) := ⟨hfin (k + 1), hfin (k + 2)⟩
  unfold faceBdryMat
  split_ifs
  let e₀ : X k ≃ Fin (Nat.card (X k)) := @finEquivOfCard (X k) (hfin k)
  let e₁ : X (k + 1) ≃ Fin (Nat.card (X (k + 1))) := @finEquivOfCard (X (k + 1)) (hfin (k + 1))
  let e₂ : X (k + 2) ≃ Fin (Nat.card (X (k + 2))) := @finEquivOfCard (X (k + 2)) (hfin (k + 2))
  ext row col
  dsimp only
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, Finset.sum_mul, Finset.mul_sum]
  have hcollapse :
      (∑ mid : Fin (Nat.card (X (k + 1))), ∑ b : Fin (k + 3), ∑ a : Fin (k + 2),
        (if e₀ (face k a (e₁.symm mid)) = row then (-1 : ℤ) ^ (a : ℕ) else 0) *
          (if e₁ (face (k + 1) b (e₂.symm col)) = mid then (-1 : ℤ) ^ (b : ℕ) else 0)) =
      ∑ b : Fin (k + 3), ∑ a : Fin (k + 2),
        if e₀ (face k a (face (k + 1) b (e₂.symm col))) = row then
          (-1 : ℤ) ^ (a : ℕ) * (-1 : ℤ) ^ (b : ℕ)
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single (e₁ (face (k + 1) b (e₂.symm col)))]
    · simp only [ite_true, Equiv.symm_apply_apply]
      split_ifs <;> ring
    · intro mid _ hne
      simp [hne.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  change (∑ mid : Fin (Nat.card (X (k + 1))), ∑ b : Fin (k + 3), ∑ a : Fin (k + 2),
      (if e₀ (face k a (e₁.symm mid)) = row then (-1 : ℤ) ^ (a : ℕ) else 0) *
        (if e₁ (face (k + 1) b (e₂.symm col)) = mid then (-1 : ℤ) ^ (b : ℕ) else 0)) = 0
  rw [hcollapse]
  let term : Fin (k + 3) × Fin (k + 2) → ℤ := fun q ↦
    if e₀ (face k q.2 (face (k + 1) q.1 (e₂.symm col))) = row then
      (-1 : ℤ) ^ (q.2 : ℕ) * (-1 : ℤ) ^ (q.1 : ℕ)
    else 0
  change (∑ b : Fin (k + 3), ∑ a : Fin (k + 2), term (b, a)) = 0
  rw [← Fintype.sum_prod_type]
  have hanti : (∑ q : Fin (k + 3) × Fin (k + 2), term q) =
      -(∑ q : Fin (k + 3) × Fin (k + 2), term q) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (swapFaces (k + 1)) _ _ fun q ↦ ?_
    dsimp only [term, swapFaces, Equiv.coe_fn_mk]
    rw [hswap k q (e₂.symm col)]
    have hsign := sign_swapFaces (k + 1) q
    split_ifs
    · linear_combination hsign
    · ring
  omega

private theorem isColBounded_faceBdryMat (X : ℕ → Type u)
    (face : ∀ k : ℕ, Fin (k + 2) → X (k + 1) → X k) (k : ℕ) :
    IsColBounded (faceBdryMat X face k) ((k + 2 : ℕ) : ℝ) := by
  classical
  rw [isColBounded_iff]
  refine ⟨by positivity, fun col ↦ ?_⟩
  unfold faceBdryMat
  split_ifs with hf
  · let e₀ : X k ≃ Fin (Nat.card (X k)) := @finEquivOfCard (X k) hf.1
    let e₁ : X (k + 1) ≃ Fin (Nat.card (X (k + 1))) := @finEquivOfCard (X (k + 1)) hf.2
    let unitTerm : Fin (k + 2) → EuclideanSpace ℝ (Fin (Nat.card (X k))) := fun j ↦
      ((-1 : ℝ) ^ (j : ℕ)) •
        WithLp.toLp 2 (Pi.single (e₀ (face k j (e₁.symm col))) (1 : ℝ) :
          Fin (Nat.card (X k)) → ℝ)
    have hcol_eq : colVec (Matrix.of fun row c ↦
        ∑ j : Fin (k + 2),
          if e₀ (face k j (e₁.symm c)) = row then (-1 : ℤ) ^ (j : ℕ) else 0) col =
        ∑ j : Fin (k + 2), unitTerm j := by
      apply WithLp.ofLp_injective
      ext row
      change ((∑ j : Fin (k + 2),
          if e₀ (face k j (e₁.symm col)) = row then (-1 : ℤ) ^ (j : ℕ) else 0 : ℤ) : ℝ) =
        (WithLp.ofLp (∑ j : Fin (k + 2), unitTerm j)) row
      rw [WithLp.ofLp_sum, Finset.sum_apply, Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [unitTerm]
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Pi.single_apply]
      by_cases hrow : e₀ (face k j (e₁.symm col)) = row
      · rw [hrow]
        simp
      · have hne : row ≠ e₀ (face k j (e₁.symm col)) := Ne.symm hrow
        simp [hrow, hne]
    change ‖colVec (Matrix.of fun row c ↦
        ∑ j : Fin (k + 2),
          if e₀ (face k j (e₁.symm c)) = row then (-1 : ℤ) ^ (j : ℕ) else 0) col‖ ≤
        ((k + 2 : ℕ) : ℝ)
    rw [hcol_eq]
    calc ‖∑ j : Fin (k + 2), unitTerm j‖
        ≤ ∑ j : Fin (k + 2), ‖unitTerm j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin (k + 2), (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          dsimp only [unitTerm]
          rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, EuclideanSpace.norm_eq]
          have hsum1 : (∑ i : Fin (Nat.card (X k)),
              ‖(WithLp.toLp 2 (Pi.single (e₀ (face k j (e₁.symm col))) (1 : ℝ) :
                Fin (Nat.card (X k)) → ℝ)) i‖ ^ 2) = 1 := by
            rw [Finset.sum_eq_single (e₀ (face k j (e₁.symm col)))]
            · simp
            · intro i _ hne
              simp [Pi.single_eq_of_ne hne]
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
          rw [hsum1, Real.sqrt_one]
      _ = ((k + 2 : ℕ) : ℝ) := by simp
  · exact (isColBounded_zero (by positivity)).2 col

private noncomputable def orbitFace (F : Type u) [Field F] [NumberField F] (N k : ℕ)
    (j : Fin (k + 2)) :
    OrbitSimplex F N (k + 1) → OrbitSimplex F N k :=
  Quotient.map' (fun σ ↦ nerveFace j σ) fun _ _ ⟨g, hg⟩ ↦
    ⟨g, by dsimp only at hg ⊢; rw [← face_smul_nerve, hg]⟩

private noncomputable def congFace (F : Type u) [Field F] [NumberField F] (N k : ℕ)
    (j : Fin (k + 2)) :
    CongSimplex F N (k + 1) → CongSimplex F N k :=
  Quotient.map' (fun σ ↦ nerveFace j σ) fun σ₂ σ₁ ⟨γ, hγ⟩ ↦
    ⟨γ, by
      change γ.1 • nerveFace j σ₁ = nerveFace j σ₂
      rw [← face_smul_nerve]
      exact congrArg (fun τ ↦ nerveFace j τ) hγ⟩

/-- Alternating integer simplicial boundary matrix on `OrbitSimplex F N` in degree $k + 1 \to k$. -/
@[expose]
noncomputable def orbitBdryMat (F : Type u) [Field F] [NumberField F] (N k : ℕ) :
    Matrix (Fin (Nat.card (OrbitSimplex F N k))) (Fin (Nat.card (OrbitSimplex F N (k + 1)))) ℤ :=
  @dite _ (Finite (OrbitSimplex F N k) ∧ Finite (OrbitSimplex F N (k + 1)))
    (Classical.propDecidable _)
    (fun h ↦
      let e₀ := (@Fintype.equivFin (OrbitSimplex F N k) (@Fintype.ofFinite _ h.1)).trans
        (finCongr (@Nat.card_eq_fintype_card _ (@Fintype.ofFinite _ h.1)).symm)
      let e₁ := (@Fintype.equivFin (OrbitSimplex F N (k + 1)) (@Fintype.ofFinite _ h.2)).trans
        (finCongr (@Nat.card_eq_fintype_card _ (@Fintype.ofFinite _ h.2)).symm)
      let fc : Fin (k + 2) → OrbitSimplex F N (k + 1) → OrbitSimplex F N k := fun j ↦
        Quotient.map' (fun σ ↦ nerveFace j σ) fun _ _ ⟨g, hg⟩ ↦
          ⟨g, by dsimp only at hg ⊢; rw [← face_smul_nerve, hg]⟩
      Matrix.of fun row col ↦
        ∑ j : Fin (k + 2), if e₀ (fc j (e₁.symm col)) = row then (-1 : ℤ) ^ (j : ℕ) else 0)
    (fun _ ↦ 0)

/-- Alternating integer simplicial boundary matrix on `CongSimplex F N` in degree $k + 1 \to k$. -/
@[expose]
noncomputable def congBdryMat (F : Type u) [Field F] [NumberField F] (N k : ℕ) :
    Matrix (Fin (Nat.card (CongSimplex F N k))) (Fin (Nat.card (CongSimplex F N (k + 1)))) ℤ :=
  @dite _ (Finite (CongSimplex F N k) ∧ Finite (CongSimplex F N (k + 1)))
    (Classical.propDecidable _)
    (fun h ↦
      let e₀ := (@Fintype.equivFin (CongSimplex F N k) (@Fintype.ofFinite _ h.1)).trans
        (finCongr (@Nat.card_eq_fintype_card _ (@Fintype.ofFinite _ h.1)).symm)
      let e₁ := (@Fintype.equivFin (CongSimplex F N (k + 1)) (@Fintype.ofFinite _ h.2)).trans
        (finCongr (@Nat.card_eq_fintype_card _ (@Fintype.ofFinite _ h.2)).symm)
      let fc : Fin (k + 2) → CongSimplex F N (k + 1) → CongSimplex F N k := fun j ↦
        Quotient.map' (fun σ ↦ nerveFace j σ) fun σ₂ σ₁ ⟨γ, hγ⟩ ↦
          ⟨γ, by
            change γ.1 • nerveFace j σ₁ = nerveFace j σ₂
            rw [← face_smul_nerve]
            exact congrArg _ hγ⟩
      Matrix.of fun row col ↦
        ∑ j : Fin (k + 2), if e₀ (fc j (e₁.symm col)) = row then (-1 : ℤ) ^ (j : ℕ) else 0)
    (fun _ ↦ 0)

/-- Chain-complex identity `orbitBdryMat F N k * orbitBdryMat F N (k + 1) = 0` ($1 \le N$). -/
theorem orbitBdryMat_mul_eq_zero (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) (k : ℕ) :
    orbitBdryMat F N k * orbitBdryMat F N (k + 1) = 0 := by
  change faceBdryMat (OrbitSimplex F N) (orbitFace F N) k *
    faceBdryMat (OrbitSimplex F N) (orbitFace F N) (k + 1) = 0
  refine faceBdryMat_mul_eq_zero (OrbitSimplex F N) (orbitFace F N)
    (fun m ↦ (finite_and_card_orbitSimplex F hN m).1) (fun m q x ↦ ?_) k
  refine Quotient.inductionOn x fun σ ↦ Quotient.sound ⟨1, ?_⟩
  dsimp only
  rw [one_smul]
  exact StrictChain.ext (funext fun idx ↦
    (congrArg σ (Fin.succAbove_succAbove_succAbove_predAbove q.1 q.2 idx)).symm)

/-- Chain-complex identity `congBdryMat F N k * congBdryMat F N (k + 1) = 0` ($1 \le N$). -/
theorem congBdryMat_mul_eq_zero (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) (k : ℕ) :
    congBdryMat F N k * congBdryMat F N (k + 1) = 0 := by
  change faceBdryMat (CongSimplex F N) (congFace F N) k *
    faceBdryMat (CongSimplex F N) (congFace F N) (k + 1) = 0
  refine faceBdryMat_mul_eq_zero (CongSimplex F N) (congFace F N)
    (fun m ↦ (finite_and_card_congSimplex F hN m).1) (fun m q x ↦ ?_) k
  refine Quotient.inductionOn x fun σ ↦ Quotient.sound ⟨1, ?_⟩
  dsimp only
  rw [one_smul]
  exact StrictChain.ext (funext fun idx ↦
    (congrArg σ (Fin.succAbove_succAbove_succAbove_predAbove q.1 q.2 idx)).symm)

/-- Column $\ell^2$-norm bound `IsColBounded (orbitBdryMat F N k) (k + 2)` and
`IsColBounded (congBdryMat F N k) (k + 2)` for all $N, k \in \mathbb{N}$. -/
theorem isColBounded_orbit_and_cong (F : Type u) [Field F] [NumberField F] (N k : ℕ) :
    IsColBounded (orbitBdryMat F N k) ((k + 2 : ℕ) : ℝ) ∧
      IsColBounded (congBdryMat F N k) ((k + 2 : ℕ) : ℝ) := by
  exact ⟨isColBounded_faceBdryMat (OrbitSimplex F N) (orbitFace F N) k,
    isColBounded_faceBdryMat (CongSimplex F N) (congFace F N) k⟩

/-- Outgoing chain dimension for `orbitChainStep F N q` (`1` at $q = 0$, `Nat.card` at
$q = r + 1$). -/
@[expose]
noncomputable def orbitOutDim (F : Type u) [Field F] [NumberField F] (N : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => Nat.card (OrbitSimplex F N r)

/-- Outgoing chain dimension for `congChainStep F N q` (`1` at $q = 0$, `Nat.card` at
$q = r + 1$). -/
@[expose]
noncomputable def congOutDim (F : Type u) [Field F] [NumberField F] (N : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => Nat.card (CongSimplex F N r)

/-- Degree-$q$ integer cellular `ChainStep` on `OrbitSimplex F N` for every $q \in \mathbb{N}$. -/
@[expose]
noncomputable def orbitChainStep (F : Type u) [Field F] [NumberField F] (N q : ℕ) :
    ChainStep (Nat.card (OrbitSimplex F N (q + 1))) (Nat.card (OrbitSimplex F N q))
      (orbitOutDim F N q) where
  inBdry := orbitBdryMat F N q
  outBdry := match q with | 0 => 0 | r + 1 => orbitBdryMat F N r

/-- Degree-$q$ integer cellular `ChainStep` on `CongSimplex F N` for every $q \in \mathbb{N}$. -/
@[expose]
noncomputable def congChainStep (F : Type u) [Field F] [NumberField F] (N q : ℕ) :
    ChainStep (Nat.card (CongSimplex F N (q + 1))) (Nat.card (CongSimplex F N q))
      (congOutDim F N q) where
  inBdry := congBdryMat F N q
  outBdry := match q with | 0 => 0 | r + 1 => congBdryMat F N r

/-- Both `orbitChainStep F N q` and `congChainStep F N q` satisfy `IsChainStep` ($1 \le N$). -/
theorem isChainStep_orbit_and_cong (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) (q : ℕ) :
    IsChainStep (orbitChainStep F N q) ∧ IsChainStep (congChainStep F N q) := by
  rw [isChainStep_iff, isChainStep_iff]
  cases q with
  | zero =>
      exact ⟨by dsimp [orbitChainStep]; exact Matrix.zero_mul _,
        by dsimp [congChainStep]; exact Matrix.zero_mul _⟩
  | succ r =>
      exact ⟨orbitBdryMat_mul_eq_zero F hN r, congBdryMat_mul_eq_zero F hN r⟩

private theorem logTorsion_nerve_le_nf (F : Type u) [Field F] [NumberField F] {N B A : ℕ}
    (hN : 1 ≤ N) {D : Matrix (Fin B) (Fin A) ℤ} {q : ℕ}
    (hcol : IsColBounded D ((q + 2 : ℕ) : ℝ))
    (hB_empty : Module.finrank ℚ F * N ^ 2 < q → B = 0)
    (hB_le : (B : ℝ) ≤ nfCellBound F 48 6 N) :
    logTorsion D ≤ nfCellBound F 54 6 N := by
  by_cases hgt : Module.finrank ℚ F * N ^ 2 < q
  · have hB0 : B = 0 := hB_empty hgt
    subst hB0
    have h0 := logTorsion_le_rows hcol (by exact_mod_cast (by omega : 1 ≤ q + 2))
    rw [Nat.cast_zero, zero_mul] at h0
    exact h0.trans (nfCellBound_pos F 54 6 N).le
  · have hq_le : q ≤ Module.finrank ℚ F * N ^ 2 := le_of_not_gt hgt
    let m : ℕ := Module.finrank ℚ F * N
    have hqm2 : q + 2 ≤ (2 * (NumberField.discr F).natAbs) ^ (3 * m ^ 2) := by
      have hd_sq : Module.finrank ℚ F ≤ (Module.finrank ℚ F) ^ 2 := by
        rw [sq]
        exact Nat.le_mul_self _
      have hdN2 : Module.finrank ℚ F * N ^ 2 ≤ m ^ 2 := by
        calc Module.finrank ℚ F * N ^ 2
            ≤ (Module.finrank ℚ F) ^ 2 * N ^ 2 := Nat.mul_le_mul_right _ hd_sq
          _ = m ^ 2 := by dsimp [m]; ring
      have hm2_pos : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.mul_pos Module.finrank_pos hN)
      have h3m2 : q + 2 ≤ 3 * m ^ 2 := by omega
      have h2pow : 3 * m ^ 2 ≤ 2 ^ (3 * m ^ 2) := (3 * m ^ 2).lt_two_pow_self.le
      have hD : 1 ≤ (NumberField.discr F).natAbs :=
        Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
      exact h3m2.trans (h2pow.trans (Nat.pow_le_pow_left (by omega) _))
    have hcap_nf : ((q + 2 : ℕ) : ℝ) ≤ nfCellBound F 3 2 N :=
      nat_pow_twoDiscr_le_nfCellBound F 3 2 N hqm2
    let cell : VoronoiCell N A B := ⟨1, D, ((q + 2 : ℕ) : ℝ)⟩
    have hadm : IsAdmissibleCell cell := by
      rw [isAdmissible_iff]
      exact ⟨Matrix.PosDef.one, by dsimp [cell]; exact_mod_cast (by omega : 1 ≤ q + 2), hcol⟩
    have hcell_le := cellTorsBound_le_nf F hN hadm (by norm_num : (0 : ℝ) ≤ 48)
      (by norm_num : (0 : ℝ) ≤ 3) hB_le hcap_nf
    have hstab_nn : 0 ≤ Real.log (stabCard cell : ℝ) :=
      Real.log_nonneg (by exact_mod_cast stabCard_pos hadm)
    have hle_cell : logTorsion D ≤ cellTorsBound cell := by
      change logTorsion D ≤ Real.log (stabCard cell : ℝ) + logTorsion D
      linarith
    refine hle_cell.trans (hcell_le.trans_eq ?_)
    congr 1
    norm_num

/-- **Unconditional Integral Homology Torsion Cap on the Voronoï Nerve**: for every $1 \le N$ and
$q \in \mathbb{N}$, both `homLogTors (orbitChainStep F N q)` and `homLogTors (congChainStep F N q)`
are bounded by `nfCellBound F 54 6 N`. -/
theorem homLogTors_nerve_le_nf (F : Type u) [Field F] [NumberField F] {N : ℕ} (hN : 1 ≤ N)
    (q : ℕ) :
    homLogTors (orbitChainStep F N q) ≤ nfCellBound F 54 6 N ∧
      homLogTors (congChainStep F N q) ≤ nfCellBound F 54 6 N := by
  obtain ⟨hcs_orb, hcs_cong⟩ := isChainStep_orbit_and_cong F hN q
  obtain ⟨hcol_orb, hcol_cong⟩ := isColBounded_orbit_and_cong F N q
  constructor
  · rw [homLogTors_eq hcs_orb]
    refine logTorsion_nerve_le_nf F hN hcol_orb (fun hgt ↦ ?_)
      ((natCard_orbitSimplex_le_nf F hN q).trans
        (nfCellBound_mono F (B₁ := 6) (B₂ := 6) (by norm_num)
          (by norm_num : (46 : ℝ) ≤ 48) le_rfl hN le_rfl))
    have hemp_nerve : IsEmpty (NerveSimplex F N q) := isEmpty_nerveSimplex_of_gt F hgt
    have _ : IsEmpty (OrbitSimplex F N q) :=
      ⟨fun x ↦ Quotient.inductionOn x fun σ ↦ hemp_nerve.false σ⟩
    let _ : Fintype (OrbitSimplex F N q) := Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card]
    rfl
  · rw [homLogTors_eq hcs_cong]
    refine logTorsion_nerve_le_nf F hN hcol_cong (fun hgt ↦ ?_)
      (natCard_congSimplex_le_nf F hN q)
    have hemp_nerve : IsEmpty (NerveSimplex F N q) := isEmpty_nerveSimplex_of_gt F hgt
    have _ : IsEmpty (CongSimplex F N q) :=
      ⟨fun x ↦ Quotient.inductionOn x fun σ ↦ hemp_nerve.false σ⟩
    let _ : Fintype (CongSimplex F N q) := Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card]
    rfl

/-- **Convergent Multi-Prime Primary Homology Torsion Cap**: for every $1 \le N$,
$q \in \mathbb{N}$, and finite prime set `L : Finset Nat.Primes`, the sum of logarithmic
$r$-primary torsion orders on degree-$q$ level-$3$ congruence nerve homology is bounded by
`nfCellBound F 54 6 N`. -/
theorem sum_log_primeTors_cong_le_nf (F : Type u) [Field F] [NumberField F] {N : ℕ}
    (hN : 1 ≤ N) (q : ℕ) (L : Finset Nat.Primes) :
    (∑ r ∈ L, Real.log (Nat.card (primeTors
      (cycleSubmod (congChainStep F N q) ⧸
        (bdryRange (congChainStep F N q).inBdry).comap
          (cycleSubmod (congChainStep F N q)).subtype) r.1) : ℝ)) ≤
      nfCellBound F 54 6 N := by
  have hcs := (isChainStep_orbit_and_cong F hN q).2
  have _ : Finite (Submodule.torsion ℤ (cycleSubmod (congChainStep F N q) ⧸
      (bdryRange (congChainStep F N q).inBdry).comap
        (cycleSubmod (congChainStep F N q)).subtype)) :=
    finite_homTorsion hcs
  exact (sum_log_primeTors_le _ L).trans (homLogTors_nerve_le_nf F hN q).2

/-- **$\ell$-Adic Orbit Nerve Homology Cap under Rational Vanishing**: whenever `IsRatExact` holds
for `orbitChainStep F N q` ($1 \le N$), `padicHomology ℓ (orbitChainStep F N q)` is finite and
satisfies `log |padicHomology ℓ (orbitChainStep F N q)| ≤ nfCellBound F 54 6 N`. -/
theorem padicHomology_orbit_le_nf (F : Type u) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime]
    {N : ℕ} (hN : 1 ≤ N) {q : ℕ} (hrat : IsRatExact (orbitChainStep F N q)) :
    Finite (padicHomology ℓ (orbitChainStep F N q)) ∧
      Real.log (Nat.card (padicHomology ℓ (orbitChainStep F N q)) : ℝ) ≤
        nfCellBound F 54 6 N := by
  have hcs := (isChainStep_orbit_and_cong F hN q).1
  refine ⟨(finite_and_card_padicHomology ℓ hcs hrat).1, ?_⟩
  have hlog := log_padicHomology_le_logTorsion ℓ hcs hrat
  rw [← homLogTors_eq hcs] at hlog
  exact hlog.trans (homLogTors_nerve_le_nf F hN q).1

/-- **$\ell$-Adic Level-$3$ Congruence Nerve Homology Cap under Rational Vanishing**: whenever
`IsRatExact` holds for `congChainStep F N q` ($1 \le N$), `padicHomology ℓ (congChainStep F N q)`
is finite and satisfies `log |padicHomology ℓ (congChainStep F N q)| ≤ nfCellBound F 54 6 N`. -/
theorem padicHomology_cong_le_nf (F : Type u) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime]
    {N : ℕ} (hN : 1 ≤ N) {q : ℕ} (hrat : IsRatExact (congChainStep F N q)) :
    Finite (padicHomology ℓ (congChainStep F N q)) ∧
      Real.log (Nat.card (padicHomology ℓ (congChainStep F N q)) : ℝ) ≤
        nfCellBound F 54 6 N := by
  have hcs := (isChainStep_orbit_and_cong F hN q).2
  refine ⟨(finite_and_card_padicHomology ℓ hcs hrat).1, ?_⟩
  have hlog := log_padicHomology_le_logTorsion ℓ hcs hrat
  rw [← homLogTors_eq hcs] at hlog
  exact hlog.trans (homLogTors_nerve_le_nf F hN q).2

/-- **Soulé Weight-$i$ Voronoï Nerve $\ell$-Adic Homology Torsion Cap**: for $1 \le i$,
$q \le 2 i$, rank $N = 2 i + 1$, and any prime $\ell$, rational vanishing on
`congChainStep F (2 * i + 1) q` yields finiteness and the explicit discriminant envelope
`log |padicHomology ℓ (congChainStep F (2 * i + 1) q)| ≤ nfCellBound F (54 * 3 ^ 6) 6 i`. -/
theorem padicHomology_cong_soule_le (F : Type u) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime]
    {i q : ℕ} (hi : 1 ≤ i) (_hq : q ≤ 2 * i)
    (hrat : IsRatExact (congChainStep F (2 * i + 1) q)) :
    Finite (padicHomology ℓ (congChainStep F (2 * i + 1) q)) ∧
      Real.log (Nat.card (padicHomology ℓ (congChainStep F (2 * i + 1) q)) : ℝ) ≤
        nfCellBound F (54 * 3 ^ 6) 6 i := by
  obtain ⟨hfin, hlog⟩ := padicHomology_cong_le_nf F ℓ (by omega : 1 ≤ 2 * i + 1) hrat
  have hscale : nfCellBound F 54 6 (2 * i + 1) ≤ nfCellBound F (54 * 3 ^ 6) 6 i := by
    have hmono := nfCellBound_mono F (B₁ := 6) (B₂ := 6) (by norm_num : (0 : ℝ) ≤ 54)
      le_rfl le_rfl (by omega : 1 ≤ 2 * i + 1) (by omega : 2 * i + 1 ≤ 3 * i)
    refine hmono.trans_eq ?_
    rw [nfCellBound_eq, nfCellBound_eq]
    congr 1
    push_cast
    ring
  exact ⟨hfin, hlog.trans hscale⟩

end PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.HermiteOrbitBound
