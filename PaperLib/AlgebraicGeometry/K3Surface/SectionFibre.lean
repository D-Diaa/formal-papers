module

public import PaperLib.AlgebraicGeometry.K3Surface.Lattice
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Plus

/-!
# Section-Fibre Hyperbolic Planes, Unimodular Splittings, and K3 Frame Lattices

This file develops level-$m$ section-fibre pairs in symmetric bilinear modules, unimodular
orthogonal frame projections, integral-lattice section-fibre splittings, K3 frame and
Néron–Severi lattice models, and the non-isometry of $E_8(-1)^{\oplus 2}$ and $D_{16}^+(-1)$.

## Main definitions

* `PaperLib.LinearMap.BilinForm.IsSectionFibrePair`,
  `PaperLib.LinearMap.BilinForm.IsK3SectionFibrePair`: level-$m$ and level-$2$ (K3) section-fibre
  pairs in a symmetric bilinear module.
* `PaperLib.LinearMap.BilinForm.sectionFibreSubmodule`,
  `PaperLib.LinearMap.BilinForm.frameSubmodule`,
  `PaperLib.LinearMap.BilinForm.sectionFibreProj`,
  `PaperLib.LinearMap.BilinForm.frameProj`,
  `PaperLib.LinearMap.BilinForm.sectionFibreCoordEquiv`,
  `PaperLib.LinearMap.BilinForm.sectionFibreFrameEquiv`: complementary section-fibre and frame
  submodules, idempotent projections, and coordinate/splitting linear equivalences.
* `PaperLib.IntegralLattice.sectionFibreLattice`,
  `PaperLib.IntegralLattice.k3SectionFibreLattice`: model rank-$2$ section-fibre lattices
  $U_{[m]}$ and $U_{[2]}$.
* `PaperLib.IntegralLattice.sectionFibreEvenIsometry`,
  `PaperLib.IntegralLattice.k3SectionFibreIsometry`,
  `PaperLib.IntegralLattice.sectionFibreSplittingIsometry`,
  `PaperLib.IntegralLattice.sectionFibreDiscriminantQuadraticIsometry`: integral-lattice isometries
  $U_{[2k]} \cong U$, $L \cong U_{[m]} \oplus L|_{W_{f, o}}$, and $A_L \cong A_W$.
* `PaperLib.AlgebraicGeometry.k3TranscendentalFrameLattice`,
  `PaperLib.AlgebraicGeometry.k3LatticeIsoSectionFibre`,
  `PaperLib.AlgebraicGeometry.k3Picard19Lattice`,
  `PaperLib.AlgebraicGeometry.k3Picard20Lattice`,
  `PaperLib.AlgebraicGeometry.negativeTypeD₁₆PlusLattice`: K3 frame, $E_8(-1)^{\oplus 2}$-framed
  Picard-rank-$19$/$20$ Néron–Severi models (Morrison's $M_k$ family and its diagonal rank-$20$
  extension), and the negative-definite spinor-glued lattice $D_{16}^+(-1)$.

## Main results

* `PaperLib.LinearMap.BilinForm.isCompl_sectionFibreSubmodule_frameSubmodule` and
  `PaperLib.LinearMap.BilinForm.norm_frameProj_section`: orthogonal direct-sum splitting and
  translated section norm formula.
* `PaperLib.IntegralLattice.isEven_sectionFibreLattice_iff`,
  `PaperLib.IntegralLattice.signature_eq_hyperbolic_iff_of_sectionFibrePair`: evenness dichotomy
  for $U_{[m]}$ and hyperbolic frame signature criterion.
* `PaperLib.AlgebraicGeometry.isEmpty_isometry_negativeE₈Pair_negativeTypeD₁₆Plus`:
  non-isometry of the rank-$16$ even unimodular frames $E_8(-1)^{\oplus 2}$ and $D_{16}^+(-1)$.

## References

* Daniel Huybrechts, *Lectures on K3 Surfaces*, Cambridge University Press, 2016,
  DOI:10.1017/cbo9781316594193.
* Wolf P. Barth, Klaus Hulek, Chris A. M. Peters, and Antonius Van de Ven,
  *Compact Complex Surfaces*, Springer-Verlag, Berlin, 2004, DOI:10.1007/978-3-642-57739-0.
* Tetsuji Shioda, *On the Mordell-Weil Lattices*, Commentarii Mathematici Universitatis Sancti
  Pauli (1990).
* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, Mathematics
  of the USSR-Izvestiya (1980), DOI:10.1070/im1980v014n01abeh001060.

## Tags

K3 surface, elliptic surface, section-fibre pair, hyperbolic plane, integral lattice,
Mordell–Weil lattice
-/

public section

open Module TauCeti TauCeti.IntegralLattice

namespace PaperLib.LinearMap.BilinForm

open _root_.LinearMap (BilinForm)
open _root_.LinearMap.BilinForm (mem_orthogonal_iff)

section SectionFibreDefs

variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]

/-- Ordered pair `(f, o)` with `B f f = 0`, `B f o = 1`, and `B o o = -m`. -/
@[expose] def IsSectionFibrePair (B : BilinForm R N) (f o : N) (m : R) : Prop :=
  B f f = 0 ∧ B f o = 1 ∧ B o o = -m

/-- Definitional equality for `IsSectionFibrePair B f o m`. -/
theorem isSectionFibrePair_def (B : BilinForm R N) (f o : N) (m : R) :
    IsSectionFibrePair B f o m = (B f f = 0 ∧ B f o = 1 ∧ B o o = -m) := rfl

/-- Characterization of `IsSectionFibrePair B f o m` as
`B f f = 0 ∧ B f o = 1 ∧ B o o = -m`. -/
@[grind =] theorem isSectionFibrePair_iff {B : BilinForm R N} {f o : N} {m : R} :
    IsSectionFibrePair B f o m ↔ B f f = 0 ∧ B f o = 1 ∧ B o o = -m := Iff.rfl

/-- Level-`2` K3 section-fibre pair (`B f f = 0`, `B f o = 1`, `B o o = -2`). -/
@[expose] def IsK3SectionFibrePair (B : BilinForm R N) (f o : N) : Prop :=
  IsSectionFibrePair B f o 2

/-- Definitional equality for `IsK3SectionFibrePair B f o`. -/
theorem isK3SectionFibrePair_def (B : BilinForm R N) (f o : N) :
    IsK3SectionFibrePair B f o = IsSectionFibrePair B f o 2 := rfl

/-- Characterization of `IsK3SectionFibrePair B f o` as
`B f f = 0 ∧ B f o = 1 ∧ B o o = -2`. -/
@[grind =] theorem isK3SectionFibrePair_iff {B : BilinForm R N} {f o : N} :
    IsK3SectionFibrePair B f o ↔ B f f = 0 ∧ B f o = 1 ∧ B o o = -2 := Iff.rfl

/-- Negating both `f` and `o` preserves a level-`m` section-fibre pair. -/
theorem IsSectionFibrePair.neg {B : BilinForm R N} {f o : N} {m : R}
    (h : IsSectionFibrePair B f o m) : IsSectionFibrePair B (-f) (-o) m :=
  ⟨by simpa using h.1, by simpa using h.2.1, by simpa using h.2.2⟩

/-- Linear equivalences transport level-`m` section-fibre pairs via `B.congr e`. -/
theorem isSectionFibrePair_congr {N' : Type*} [AddCommGroup N'] [Module R N']
    (e : N ≃ₗ[R] N') (B : BilinForm R N) (f o : N) (m : R) :
    IsSectionFibrePair (B.congr e) (e f) (e o) m ↔ IsSectionFibrePair B f o m := by
  simp [isSectionFibrePair_iff]

/-- Linear equivalences transport K3 section-fibre pairs via `B.congr e`. -/
theorem isK3SectionFibrePair_congr {N' : Type*} [AddCommGroup N'] [Module R N']
    (e : N ≃ₗ[R] N') (B : BilinForm R N) (f o : N) :
    IsK3SectionFibrePair (B.congr e) (e f) (e o) ↔ IsK3SectionFibrePair B f o :=
  isSectionFibrePair_congr e B f o 2

/-- Bilinear isometries preserve level-`m` section-fibre pairs. -/
theorem isSectionFibrePair_of_isometryEquiv {N' : Type*} [AddCommGroup N'] [Module R N']
    {B : BilinForm R N} {B' : BilinForm R N'} (e : B.IsometryEquiv B')
    (f o : N) (m : R) :
    IsSectionFibrePair B' (e f) (e o) m ↔ IsSectionFibrePair B f o m := by
  simp [isSectionFibrePair_iff, e.map_app]

/-- Over a nontrivial commutative ring, both `f` and `o` in a section-fibre pair are nonzero. -/
theorem IsSectionFibrePair.ne_zero [Nontrivial R] {B : BilinForm R N} {f o : N} {m : R}
    (h : IsSectionFibrePair B f o m) : f ≠ 0 ∧ o ≠ 0 :=
  ⟨fun hf ↦ (zero_ne_one' R) (by simpa [hf] using h.2.1),
    fun ho ↦ (zero_ne_one' R) (by simpa [ho] using h.2.1)⟩

/-- Over a nontrivial ring, `0` cannot be the fibre class of a section-fibre pair. -/
theorem not_isSectionFibrePair_zero_left [Nontrivial R] (B : BilinForm R N)
    (o : N) (m : R) : ¬ IsSectionFibrePair B 0 o m := fun h ↦ h.ne_zero.1 rfl

/-- Over a nontrivial ring, `0` cannot be the section class of a section-fibre pair. -/
theorem not_isSectionFibrePair_zero_right [Nontrivial R] (B : BilinForm R N)
    (f : N) (m : R) : ¬ IsSectionFibrePair B f 0 m := fun h ↦ h.ne_zero.2 rfl

/-- The **section-fibre submodule** $U_{f, o} := R f + R o \subseteq N$ spanned by `f` and `o`. -/
@[expose] def sectionFibreSubmodule (f o : N) : Submodule R N :=
  Submodule.span R {f} ⊔ Submodule.span R {o}

/-- Definitional equality for `sectionFibreSubmodule f o`. -/
theorem sectionFibreSubmodule_def (f o : N) :
    sectionFibreSubmodule (R := R) f o = Submodule.span R {f} ⊔ Submodule.span R {o} := rfl

/-- Membership characterization of `sectionFibreSubmodule f o` as linear combinations of `f` and
`o`. -/
theorem mem_sectionFibreSubmodule_iff {f o x : N} :
    x ∈ sectionFibreSubmodule (R := R) f o ↔ ∃ a b : R, a • f + b • o = x := by
  rw [sectionFibreSubmodule_def, Submodule.mem_sup]
  refine ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv; exact ⟨a, b, huv⟩
  · exact ⟨a • f, Submodule.smul_mem _ a (Submodule.mem_span_singleton_self f),
      b • o, Submodule.smul_mem _ b (Submodule.mem_span_singleton_self o), hab⟩

/-- The **frame submodule** $W_{f, o} := \{x \in N \mid B(x, f) = 0 \text{ and } B(x, o) = 0\}$. -/
@[expose] def frameSubmodule (B : BilinForm R N) (f o : N) : Submodule R N :=
  _root_.LinearMap.ker (B.flip f) ⊓ _root_.LinearMap.ker (B.flip o)

/-- Definitional equality for `frameSubmodule B f o`. -/
theorem frameSubmodule_def (B : BilinForm R N) (f o : N) :
    frameSubmodule B f o =
      _root_.LinearMap.ker (B.flip f) ⊓ _root_.LinearMap.ker (B.flip o) := rfl

/-- Membership characterization of `frameSubmodule B f o` via vanishing pairings with `f` and
`o`. -/
@[simp, grind =] theorem mem_frameSubmodule_iff {B : BilinForm R N} {f o x : N} :
    x ∈ frameSubmodule B f o ↔ B x f = 0 ∧ B x o = 0 := Iff.rfl

/-- For symmetric `B`, `frameSubmodule B f o` equals
`B.orthogonal (sectionFibreSubmodule f o)`. -/
theorem frameSubmodule_eq_orthogonal_sectionFibreSubmodule {B : BilinForm R N}
    (hB : B.IsSymm) (f o : N) :
    frameSubmodule B f o = B.orthogonal (sectionFibreSubmodule (R := R) f o) := by
  ext x; rw [mem_frameSubmodule_iff, mem_orthogonal_iff]
  refine ⟨fun ⟨hxf, hxo⟩ y hy ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨a, b, rfl⟩ := mem_sectionFibreSubmodule_iff.mp hy
    rw [hB.eq _ x, map_add, map_smul, map_smul, hxf, hxo, smul_zero, smul_zero, add_zero]
  · exact ⟨(hB.eq x f).trans (hx f (mem_sectionFibreSubmodule_iff.mpr ⟨1, 0, by simp⟩)),
      (hB.eq x o).trans (hx o (mem_sectionFibreSubmodule_iff.mpr ⟨0, 1, by simp⟩))⟩

/-- The **section-fibre projection** $(B(x, o) + m B(x, f)) f + B(x, f) o$. -/
@[expose] def sectionFibreProj (B : BilinForm R N) (f o : N) (m : R) : Module.End R N :=
  (B.flip o + m • B.flip f).smulRight f + (B.flip f).smulRight o

/-- Definitional equality for `sectionFibreProj B f o m`. -/
theorem sectionFibreProj_def (B : BilinForm R N) (f o : N) (m : R) :
    sectionFibreProj B f o m =
      (B.flip o + m • B.flip f).smulRight f + (B.flip f).smulRight o := rfl

/-- Evaluation formula for `sectionFibreProj B f o m x`. -/
@[simp, grind =] theorem sectionFibreProj_apply (B : BilinForm R N) (f o : N) (m : R)
    (x : N) : sectionFibreProj B f o m x = (B x o + m * B x f) • f + B x f • o := rfl

/-- The **frame projection** $x - \pi_{f, o, m}^{\mathrm{sec}}(x)$. -/
@[expose] def frameProj (B : BilinForm R N) (f o : N) (m : R) : Module.End R N :=
  _root_.LinearMap.id - sectionFibreProj B f o m

/-- Definitional equality for `frameProj B f o m`. -/
theorem frameProj_def (B : BilinForm R N) (f o : N) (m : R) :
    frameProj B f o m = _root_.LinearMap.id - sectionFibreProj B f o m := rfl

/-- Evaluation formula for `frameProj B f o m x`. -/
@[simp, grind =] theorem frameProj_apply (B : BilinForm R N) (f o : N) (m : R) (x : N) :
    frameProj B f o m x = x - ((B x o + m * B x f) • f + B x f • o) := rfl

/-- Sum identity `sectionFibreProj + frameProj = LinearMap.id`. -/
@[simp, grind =] theorem sectionFibreProj_add_frameProj (B : BilinForm R N) (f o : N)
    (m : R) : sectionFibreProj B f o m + frameProj B f o m = _root_.LinearMap.id :=
  add_sub_cancel _ _

/-- Every image `sectionFibreProj B f o m x` lies in `sectionFibreSubmodule f o`. -/
theorem sectionFibreProj_mem_sectionFibreSubmodule (B : BilinForm R N) (f o : N) (m : R)
    (x : N) : sectionFibreProj B f o m x ∈ sectionFibreSubmodule (R := R) f o :=
  mem_sectionFibreSubmodule_iff.mpr ⟨B x o + m * B x f, B x f, rfl⟩

/-- `frameProj` acts as the identity on `frameSubmodule B f o`. -/
theorem frameProj_eq_self_of_mem_frameSubmodule {B : BilinForm R N} {f o : N} (m : R)
    {w : N} (hw : w ∈ frameSubmodule B f o) : frameProj B f o m w = w := by
  obtain ⟨hwf, hwo⟩ := mem_frameSubmodule_iff.mp hw; simp [hwf, hwo]

/-- Pairing `a • f + b • o` against `f` yields `b`. -/
theorem IsSectionFibrePair.apply_combination_fibre {B : BilinForm R N} (hB : B.IsSymm)
    {f o : N} {m : R} (h : IsSectionFibrePair B f o m) (a b : R) : B (a • f + b • o) f = b := by
  rw [map_add, map_smul, map_smul, _root_.LinearMap.add_apply, _root_.LinearMap.smul_apply,
    _root_.LinearMap.smul_apply, h.1, hB.eq o f, h.2.1, smul_eq_mul, smul_eq_mul]; ring

/-- Pairing `a • f + b • o` against `o` yields `a - m * b`. -/
theorem IsSectionFibrePair.apply_combination_section {B : BilinForm R N} {f o : N}
    {m : R} (h : IsSectionFibrePair B f o m) (a b : R) : B (a • f + b • o) o = a - m * b := by
  rw [map_add, map_smul, map_smul, _root_.LinearMap.add_apply, _root_.LinearMap.smul_apply,
    _root_.LinearMap.smul_apply, h.2.1, h.2.2, smul_eq_mul, smul_eq_mul]; ring

/-- Bilinear pairing of two combinations `a₁ • f + b₁ • o` and `a₂ • f + b₂ • o`. -/
theorem IsSectionFibrePair.apply_combination {B : BilinForm R N} (hB : B.IsSymm)
    {f o : N} {m : R} (h : IsSectionFibrePair B f o m) (a₁ b₁ a₂ b₂ : R) :
    B (a₁ • f + b₁ • o) (a₂ • f + b₂ • o) = a₁ * b₂ + b₁ * a₂ - m * b₁ * b₂ := by
  rw [map_add, map_smul, map_smul, h.apply_combination_fibre hB a₁ b₁,
    h.apply_combination_section a₁ b₁, smul_eq_mul, smul_eq_mul]; ring

/-- Quadratic norm $B(a f + b o, a f + b o) = 2 a b - m b^2$ on `sectionFibreSubmodule`. -/
theorem IsSectionFibrePair.norm_combination {B : BilinForm R N} (hB : B.IsSymm)
    {f o : N} {m : R} (h : IsSectionFibrePair B f o m) (a b : R) :
    B (a • f + b • o) (a • f + b • o) = 2 * a * b - m * b ^ 2 := by
  rw [h.apply_combination hB a b a b]; ring

/-- `R`-linear independence of `(f, o)`: `a • f + b • o = 0 ↔ a = 0 ∧ b = 0`. -/
theorem IsSectionFibrePair.smul_add_smul_eq_zero_iff {B : BilinForm R N} (hB : B.IsSymm)
    {f o : N} {m : R} (h : IsSectionFibrePair B f o m) (a b : R) :
    a • f + b • o = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun hab ↦ ?_, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩
  have hb : b = 0 := by
    have h1 := congrArg (fun z ↦ B z f) hab
    rwa [h.apply_combination_fibre hB a b, map_zero, _root_.LinearMap.zero_apply] at h1
  refine ⟨?_, hb⟩; have h2 := congrArg (fun z ↦ B z o) hab
  rwa [h.apply_combination_section a b, hb, mul_zero, sub_zero, map_zero,
    _root_.LinearMap.zero_apply] at h2

/-- `sectionFibreProj` acts as the identity on `sectionFibreSubmodule f o`. -/
theorem IsSectionFibrePair.sectionFibreProj_eq_self_of_mem {B : BilinForm R N}
    (hB : B.IsSymm) {f o : N} {m : R} (h : IsSectionFibrePair B f o m) {u : N}
    (hu : u ∈ sectionFibreSubmodule (R := R) f o) : sectionFibreProj B f o m u = u := by
  obtain ⟨a, b, rfl⟩ := mem_sectionFibreSubmodule_iff.mp hu
  rw [sectionFibreProj_apply, h.apply_combination_fibre hB a b, h.apply_combination_section a b]
  congr 1; congr 1; ring

/-- Coordinate `R`-linear isomorphism `(R × R) ≃ₗ[R] sectionFibreSubmodule f o`. -/
def sectionFibreCoordEquiv (B : BilinForm R N) (hB : B.IsSymm) (f o : N) (m : R)
    (h : IsSectionFibrePair B f o m) : (R × R) ≃ₗ[R] sectionFibreSubmodule (R := R) f o where
  toFun p := ⟨p.1 • f + p.2 • o, mem_sectionFibreSubmodule_iff.mpr ⟨p.1, p.2, rfl⟩⟩
  invFun u := (B u.1 o + m * B u.1 f, B u.1 f)
  left_inv p := Prod.ext
    (by dsimp only; rw [h.apply_combination_section p.1 p.2, h.apply_combination_fibre hB p.1 p.2]
        ring) (h.apply_combination_fibre hB p.1 p.2)
  right_inv u := Subtype.ext (h.sectionFibreProj_eq_self_of_mem hB u.2)
  map_add' p q := Subtype.ext (by
    simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, add_smul]; abel)
  map_smul' c p := Subtype.ext (by
    simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add,
      mul_smul, smul_eq_mul])

/-- Underlying `N`-vector of `sectionFibreCoordEquiv B hB f o m h p`. -/
@[simp, grind =] theorem coe_sectionFibreCoordEquiv_apply (B : BilinForm R N)
    (hB : B.IsSymm) (f o : N) (m : R) (h : IsSectionFibrePair B f o m) (p : R × R) :
    (sectionFibreCoordEquiv B hB f o m h p : N) = p.1 • f + p.2 • o := by rfl

/-- Inverse coordinate map `(sectionFibreCoordEquiv B hB f o m h).symm`. -/
@[simp, grind =] theorem sectionFibreCoordEquiv_symm_apply (B : BilinForm R N)
    (hB : B.IsSymm) (f o : N) (m : R) (h : IsSectionFibrePair B f o m)
    (u : sectionFibreSubmodule (R := R) f o) :
    (sectionFibreCoordEquiv B hB f o m h).symm u = (B u.1 o + m * B u.1 f, B u.1 f) := by rfl

/-- Every image `frameProj B f o m x` lies in `frameSubmodule B f o`. -/
theorem IsSectionFibrePair.frameProj_mem_frameSubmodule {B : BilinForm R N}
    (hB : B.IsSymm) {f o : N} {m : R} (h : IsSectionFibrePair B f o m) (x : N) :
    frameProj B f o m x ∈ frameSubmodule B f o := by
  have hf := h.apply_combination_fibre hB (B x o + m * B x f) (B x f)
  have ho : B ((B x o + m * B x f) • f + B x f • o) o = B x o := by
    rw [h.apply_combination_section]; ring
  rw [mem_frameSubmodule_iff, frameProj_def, _root_.LinearMap.sub_apply, _root_.LinearMap.id_apply]
  simp only [map_sub, _root_.LinearMap.sub_apply, sectionFibreProj_apply, hf, ho, sub_self,
    and_self]

/-- Idempotence of `sectionFibreProj`. -/
theorem IsSectionFibrePair.sectionFibreProj_comp_self {B : BilinForm R N}
    (hB : B.IsSymm) {f o : N} {m : R} (h : IsSectionFibrePair B f o m) :
    (sectionFibreProj B f o m).comp (sectionFibreProj B f o m) = sectionFibreProj B f o m :=
  _root_.LinearMap.ext fun x ↦
    h.sectionFibreProj_eq_self_of_mem hB (sectionFibreProj_mem_sectionFibreSubmodule B f o m x)

/-- Orthogonality $\pi^{\mathrm{sec}} \circ \pi^{\mathrm{fr}} = 0$. -/
theorem IsSectionFibrePair.sectionFibreProj_comp_frameProj {B : BilinForm R N}
    (hB : B.IsSymm) {f o : N} {m : R} (h : IsSectionFibrePair B f o m) :
    (sectionFibreProj B f o m).comp (frameProj B f o m) = 0 :=
  _root_.LinearMap.ext fun x ↦ by
    obtain ⟨hf, ho⟩ := mem_frameSubmodule_iff.mp (h.frameProj_mem_frameSubmodule hB x)
    simp only [_root_.LinearMap.comp_apply, sectionFibreProj_apply, hf, ho, mul_zero, add_zero,
      zero_smul, _root_.LinearMap.zero_apply]

/-- Orthogonality $\pi^{\mathrm{fr}} \circ \pi^{\mathrm{sec}} = 0$. -/
theorem IsSectionFibrePair.frameProj_comp_sectionFibreProj {B : BilinForm R N}
    (hB : B.IsSymm) {f o : N} {m : R} (h : IsSectionFibrePair B f o m) :
    (frameProj B f o m).comp (sectionFibreProj B f o m) = 0 :=
  _root_.LinearMap.ext fun x ↦ by
    rw [_root_.LinearMap.comp_apply, frameProj_def, _root_.LinearMap.sub_apply,
      _root_.LinearMap.id_apply,
      h.sectionFibreProj_eq_self_of_mem hB (sectionFibreProj_mem_sectionFibreSubmodule B f o m x),
      sub_self, _root_.LinearMap.zero_apply]

/-- Idempotence of `frameProj`. -/
theorem IsSectionFibrePair.frameProj_comp_self {B : BilinForm R N} (hB : B.IsSymm)
    {f o : N} {m : R} (h : IsSectionFibrePair B f o m) :
    (frameProj B f o m).comp (frameProj B f o m) = frameProj B f o m :=
  _root_.LinearMap.ext fun x ↦
    frameProj_eq_self_of_mem_frameSubmodule m (h.frameProj_mem_frameSubmodule hB x)

/-- Image of `sectionFibreProj` equals `sectionFibreSubmodule f o`. -/
theorem IsSectionFibrePair.range_sectionFibreProj {B : BilinForm R N} (hB : B.IsSymm)
    {f o : N} {m : R} (h : IsSectionFibrePair B f o m) :
    _root_.LinearMap.range (sectionFibreProj B f o m) = sectionFibreSubmodule (R := R) f o :=
  le_antisymm (by rintro _ ⟨x, rfl⟩; exact sectionFibreProj_mem_sectionFibreSubmodule B f o m x)
    (fun u hu ↦ ⟨u, h.sectionFibreProj_eq_self_of_mem hB hu⟩)

/-- Image of `frameProj` equals `frameSubmodule B f o`. -/
theorem IsSectionFibrePair.range_frameProj {B : BilinForm R N} (hB : B.IsSymm)
    {f o : N} {m : R} (h : IsSectionFibrePair B f o m) :
    _root_.LinearMap.range (frameProj B f o m) = frameSubmodule B f o :=
  le_antisymm (by rintro _ ⟨x, rfl⟩; exact h.frameProj_mem_frameSubmodule hB x)
    (fun w hw ↦ ⟨w, frameProj_eq_self_of_mem_frameSubmodule m hw⟩)

/-- `sectionFibreSubmodule f o` and `frameSubmodule B f o` are complementary submodules. -/
theorem isCompl_sectionFibreSubmodule_frameSubmodule {B : BilinForm R N} (hB : B.IsSymm)
    {f o : N} {m : R} (h : IsSectionFibrePair B f o m) :
    IsCompl (sectionFibreSubmodule (R := R) f o) (frameSubmodule B f o) := by
  refine ⟨Submodule.disjoint_def.mpr fun x hxu hxw ↦ ?_, codisjoint_iff.mpr ?_⟩
  · obtain ⟨hxf, hxo⟩ := mem_frameSubmodule_iff.mp hxw
    rw [← h.sectionFibreProj_eq_self_of_mem hB hxu]; simp [hxf, hxo]
  · refine eq_top_iff.mpr fun x _ ↦ Submodule.mem_sup.mpr
      ⟨sectionFibreProj B f o m x, sectionFibreProj_mem_sectionFibreSubmodule B f o m x,
        frameProj B f o m x, h.frameProj_mem_frameSubmodule hB x, ?_⟩
    rw [frameProj_def, _root_.LinearMap.sub_apply, _root_.LinearMap.id_apply, add_sub_cancel]

private lemma apply_eq_zero_of_mem_sec_of_mem_frame (B : BilinForm R N) (hB : B.IsSymm)
    {f o u w : N} (hu : u ∈ sectionFibreSubmodule (R := R) f o) (hw : w ∈ frameSubmodule B f o) :
    B u w = 0 := by
  rw [frameSubmodule_eq_orthogonal_sectionFibreSubmodule hB f o] at hw
  exact mem_orthogonal_iff.mp hw u hu

/-- **Orthogonal bilinear decomposition** across `sectionFibreProj` and `frameProj`. -/
theorem IsSectionFibrePair.apply_eq_add_proj {B : BilinForm R N} (hB : B.IsSymm)
    {f o : N} {m : R} (h : IsSectionFibrePair B f o m) (x y : N) :
    B x y = B (sectionFibreProj B f o m x) (sectionFibreProj B f o m y) +
      B (frameProj B f o m x) (frameProj B f o m y) := by
  have hx : x = sectionFibreProj B f o m x + frameProj B f o m x := by
    rw [frameProj_def, _root_.LinearMap.sub_apply, _root_.LinearMap.id_apply, add_sub_cancel]
  have hy : y = sectionFibreProj B f o m y + frameProj B f o m y := by
    rw [frameProj_def, _root_.LinearMap.sub_apply, _root_.LinearMap.id_apply, add_sub_cancel]
  have h1 := apply_eq_zero_of_mem_sec_of_mem_frame B hB
    (sectionFibreProj_mem_sectionFibreSubmodule B f o m x) (h.frameProj_mem_frameSubmodule hB y)
  have h2 := hB.isRefl.eq_zero (apply_eq_zero_of_mem_sec_of_mem_frame B hB
    (sectionFibreProj_mem_sectionFibreSubmodule B f o m y) (h.frameProj_mem_frameSubmodule hB x))
  conv_lhs => rw [hx, hy]
  simp only [map_add, _root_.LinearMap.add_apply, h1, h2, add_zero, zero_add]

/-- Explicit `R`-linear equivalence $N \xrightarrow{\sim} (R \times R) \times W_{f, o}$. -/
def sectionFibreFrameEquiv (B : BilinForm R N) (hB : B.IsSymm) (f o : N) (m : R)
    (h : IsSectionFibrePair B f o m) : N ≃ₗ[R] (R × R) × frameSubmodule B f o :=
  let φ : N →ₗ[R] (R × R) × frameSubmodule B f o :=
    ((B.flip o + m • B.flip f).prod (B.flip f)).prod
      ((frameProj B f o m).codRestrict _ (h.frameProj_mem_frameSubmodule hB))
  let ψ : (R × R) × frameSubmodule B f o →ₗ[R] N :=
    (((_root_.LinearMap.fst R R R).smulRight f + (_root_.LinearMap.snd R R R).smulRight o).comp
      (_root_.LinearMap.fst R (R × R) _)) +
      (frameSubmodule B f o).subtype.comp (_root_.LinearMap.snd R (R × R) _)
  LinearEquiv.ofLinearMap φ ψ
    (_root_.LinearMap.ext fun ⟨⟨a, b⟩, ⟨w, hw⟩⟩ ↦ by
      obtain ⟨hwf, hwo⟩ := mem_frameSubmodule_iff.mp hw
      have hbf : B (a • f + b • o + w) f = b := by
        rw [map_add, _root_.LinearMap.add_apply, h.apply_combination_fibre hB a b, hwf, add_zero]
      have hbo : B (a • f + b • o + w) o = a - m * b := by
        rw [map_add, _root_.LinearMap.add_apply, h.apply_combination_section a b, hwo, add_zero]
      refine Prod.ext (Prod.ext ?_ hbf) (Subtype.ext ?_)
      · change B (a • f + b • o + w) o + m * B (a • f + b • o + w) f = a; rw [hbo, hbf]; ring
      · change frameProj B f o m (a • f + b • o + w) = w
        rw [map_add, frameProj_eq_self_of_mem_frameSubmodule m hw, frameProj_def,
          _root_.LinearMap.sub_apply, _root_.LinearMap.id_apply,
          h.sectionFibreProj_eq_self_of_mem hB (mem_sectionFibreSubmodule_iff.mpr ⟨a, b, rfl⟩),
          sub_self, zero_add])
    (_root_.LinearMap.ext fun x ↦ by
      change sectionFibreProj B f o m x + frameProj B f o m x = x
      rw [frameProj_def, _root_.LinearMap.sub_apply, _root_.LinearMap.id_apply, add_sub_cancel])

/-- First coordinate component of `sectionFibreFrameEquiv B hB f o m h x`. -/
@[simp, grind =] theorem sectionFibreFrameEquiv_apply_fst (B : BilinForm R N)
    (hB : B.IsSymm) (f o : N) (m : R) (h : IsSectionFibrePair B f o m) (x : N) :
    (sectionFibreFrameEquiv B hB f o m h x).1 = (B x o + m * B x f, B x f) := by rfl

/-- Underlying `N`-vector of the frame component `(sectionFibreFrameEquiv B hB f o m h x).2`. -/
@[simp, grind =] theorem coe_sectionFibreFrameEquiv_apply_snd (B : BilinForm R N)
    (hB : B.IsSymm) (f o : N) (m : R) (h : IsSectionFibrePair B f o m) (x : N) :
    ((sectionFibreFrameEquiv B hB f o m h x).2 : N) = frameProj B f o m x := by rfl

/-- Inverse map `(sectionFibreFrameEquiv B hB f o m h).symm`. -/
@[simp, grind =] theorem sectionFibreFrameEquiv_symm_apply (B : BilinForm R N)
    (hB : B.IsSymm) (f o : N) (m : R) (h : IsSectionFibrePair B f o m)
    (q : (R × R) × frameSubmodule B f o) :
    (sectionFibreFrameEquiv B hB f o m h).symm q = q.1.1 • f + q.1.2 • o + q.2.1 := by rfl

/-- Bilinear evaluation under `sectionFibreFrameEquiv.symm`. -/
theorem apply_sectionFibreFrameEquiv_symm {B : BilinForm R N} (hB : B.IsSymm)
    {f o : N} {m : R} (h : IsSectionFibrePair B f o m) (p q : (R × R) × frameSubmodule B f o) :
    B ((sectionFibreFrameEquiv B hB f o m h).symm p)
        ((sectionFibreFrameEquiv B hB f o m h).symm q) =
      (p.1.1 * q.1.2 + p.1.2 * q.1.1 - m * p.1.2 * q.1.2) + B p.2.1 q.2.1 := by
  set u₁ : N := p.1.1 • f + p.1.2 • o; set u₂ : N := q.1.1 • f + q.1.2 • o
  have huw : B u₁ q.2.1 = 0 := apply_eq_zero_of_mem_sec_of_mem_frame B hB
    (mem_sectionFibreSubmodule_iff.mpr ⟨p.1.1, p.1.2, rfl⟩) q.2.2
  have hwu : B p.2.1 u₂ = 0 := hB.isRefl.eq_zero (apply_eq_zero_of_mem_sec_of_mem_frame B hB
    (mem_sectionFibreSubmodule_iff.mpr ⟨q.1.1, q.1.2, rfl⟩) p.2.2)
  change B (u₁ + p.2.1) (u₂ + q.2.1) = _
  simp only [map_add, _root_.LinearMap.add_apply, huw, hwu, add_zero, zero_add]
  dsimp only [u₁, u₂]; rw [h.apply_combination hB p.1.1 p.1.2 q.1.1 q.1.2]

/-- For `s : N` with `B s f = 1`, `frameProj B f o m s = s - o - (B s o + m) • f`. -/
theorem frameProj_eq_of_apply_fibre_eq_one (B : BilinForm R N) (f o : N) (m : R) {s : N}
    (hsf : B s f = 1) : frameProj B f o m s = s - o - (B s o + m) • f := by
  rw [frameProj_apply, hsf, mul_one, one_smul]; abel

/-- Translated section norm: $B(\pi^{\mathrm{fr}}(s), \pi^{\mathrm{fr}}(s)) = -2m - 2B(s, o)$. -/
theorem norm_frameProj_section (B : BilinForm R N) (hB : B.IsSymm) {f o : N} {m : R}
    (h : IsSectionFibrePair B f o m) {s : N} (hsf : B s f = 1) (hss : B s s = -m) :
    B (frameProj B f o m s) (frameProj B f o m s) = -2 * m - 2 * B s o := by
  have hsec : B (sectionFibreProj B f o m s) (sectionFibreProj B f o m s) = 2 * B s o + m := by
    rw [sectionFibreProj_apply, hsf, mul_one, h.norm_combination hB (B s o + m) 1]; ring
  have hdecomp := h.apply_eq_add_proj hB s s
  rw [hss, hsec] at hdecomp; linear_combination -hdecomp

/-- **K3 translated section norm formula** and disjoint specialization (`B s o = 0`). -/
theorem norm_frameProj_k3Section (B : BilinForm R N) (hB : B.IsSymm) {f o : N}
    (h : IsK3SectionFibrePair B f o) {s : N} (hsf : B s f = 1) (hss : B s s = -2) :
    B (frameProj B f o 2 s) (frameProj B f o 2 s) = -4 - 2 * B s o ∧
      (B s o = 0 → B (frameProj B f o 2 s) (frameProj B f o 2 s) = -4) := by
  have hnorm : B (frameProj B f o 2 s) (frameProj B f o 2 s) = -4 - 2 * B s o := by
    linear_combination norm_frameProj_section B hB h hsf hss
  exact ⟨hnorm, fun hso ↦ by rw [hnorm, hso, mul_zero, sub_zero]⟩

end SectionFibreDefs

section SectionFibreModel

variable {R : Type*} [CommRing R]

/-- Model bilinear form on `R × R` of level `m`. -/
def sectionFibreModelForm (m : R) : BilinForm R (R × R) :=
  _root_.LinearMap.mk₂ R (fun x y ↦ x.1 * y.2 + x.2 * y.1 - m * x.2 * y.2)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- Evaluation formula for `sectionFibreModelForm m x y`. -/
@[simp, grind =] theorem sectionFibreModelForm_apply (m : R) (x y : R × R) :
    sectionFibreModelForm m x y = x.1 * y.2 + x.2 * y.1 - m * x.2 * y.2 := by rfl

end SectionFibreModel

end PaperLib.LinearMap.BilinForm

namespace PaperLib.IntegralLattice

open PaperLib.LinearMap.BilinForm

/-- Symmetric `2 × 2` Gram matrix of $U_{[m]}$. -/
def sectionFibreMatrix (m : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j ↦ if i = 0 ∧ j = 0 then 0 else if i = 1 ∧ j = 1 then -m else 1

/-- Symmetry of `sectionFibreMatrix m`. -/
theorem isSymm_sectionFibreMatrix (m : ℤ) : (sectionFibreMatrix m).IsSymm := by
  apply Matrix.IsSymm.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl

/-- The **model level-`m` section-fibre lattice** $U_{[m]}$ on `Fin 2 → ℚ`. -/
noncomputable def sectionFibreLattice (m : ℤ) : TauCeti.IntegralLattice (Fin 2 → ℚ) :=
  ofGramMatrix (Pi.basisFun ℚ (Fin 2)) (sectionFibreMatrix m) (isSymm_sectionFibreMatrix m)

/-- The **K3 section-fibre hyperbolic lattice** $U_{[2]} := U_{[m]}$ at $m = 2$. -/
@[expose] noncomputable def k3SectionFibreLattice : TauCeti.IntegralLattice (Fin 2 → ℚ) :=
  sectionFibreLattice 2

/-- Definitional equality `k3SectionFibreLattice = sectionFibreLattice 2`. -/
theorem k3SectionFibreLattice_def : k3SectionFibreLattice = sectionFibreLattice 2 := rfl

/-- Membership characterization for `(sectionFibreLattice m).carrier` as integer-coordinate
vectors in `Fin 2 → ℚ`. -/
theorem mem_sectionFibreLattice_carrier_iff (m : ℤ) (x : Fin 2 → ℚ) :
    x ∈ (sectionFibreLattice m).carrier ↔ ∀ i, ∃ z : ℤ, (z : ℚ) = x i :=
  mem_ofGramMatrix_basisFun_carrier_iff _ _ x

/-- Bilinear pairing formula `(sectionFibreLattice m).form x y`. -/
@[simp, grind =] theorem sectionFibreLattice_form_apply (m : ℤ) (x y : Fin 2 → ℚ) :
    (sectionFibreLattice m).form x y = x 0 * y 1 + x 1 * y 0 - m * x 1 * y 1 := by
  rw [sectionFibreLattice, form_ofGramMatrix_basisFun_apply]
  simp only [Fin.sum_univ_two, sectionFibreMatrix]; norm_num; ring

/-- Quadratic norm formula `(sectionFibreLattice m).norm x`. -/
@[simp, grind =] theorem sectionFibreLattice_norm_apply (m : ℤ) (x : Fin 2 → ℚ) :
    (sectionFibreLattice m).norm x = 2 * x 0 * x 1 - m * x 1 ^ 2 := by
  rw [norm_apply, sectionFibreLattice_form_apply]; ring

/-- Every model section-fibre lattice $U_{[m]}$ has `ℤ`-rank `2`. -/
theorem finrank_sectionFibreLattice (m : ℤ) : Module.finrank ℤ (sectionFibreLattice m) = 2 := by
  rw [(sectionFibreLattice m).finrank_carrier, Module.finrank_fin_fun]

/-- Every model section-fibre lattice $U_{[m]}$ has signed determinant `-1`. -/
@[simp, grind =] theorem determinant_sectionFibreLattice (m : ℤ) :
    (sectionFibreLattice m).determinant = -1 := by
  rw [sectionFibreLattice, determinant_ofGramMatrix]; simp [Matrix.det_fin_two, sectionFibreMatrix]

/-- Every model section-fibre lattice $U_{[m]}$ has discriminant `1`. -/
@[simp, grind =] theorem discriminant_sectionFibreLattice (m : ℤ) :
    (sectionFibreLattice m).discriminant = 1 := by
  rw [discriminant_def, determinant_sectionFibreLattice]; rfl

/-- Every model section-fibre lattice $U_{[m]}$ is unimodular. -/
theorem isUnimodular_sectionFibreLattice (m : ℤ) : IsUnimodular (sectionFibreLattice m) :=
  (isUnimodular_iff_discriminant_eq_one _).mpr (discriminant_sectionFibreLattice m)

/-- Every model section-fibre lattice $U_{[m]}$ is nondegenerate. -/
instance instIsNondegenerateSectionFibreLattice (m : ℤ) :
    (sectionFibreLattice m).IsNondegenerate := ⟨(isUnimodular_sectionFibreLattice m).nondegenerate⟩

/-- Every model section-fibre lattice $U_{[m]}$ is indefinite. -/
theorem isIndefinite_sectionFibreLattice (m : ℤ) : (sectionFibreLattice m).IsIndefinite := by
  rw [(sectionFibreLattice m).isIndefinite_iff_exists_pos_and_exists_neg]
  refine ⟨⟨![(m : ℚ) + 1, 2], ?_⟩, ⟨![(m : ℚ) - 1, 2], ?_⟩⟩ <;>
    simp only [sectionFibreLattice_form_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    linarith

/-- Every model section-fibre lattice $U_{[m]}$ has signature `(1, 0, 1)`. -/
@[simp, grind =] theorem signature_sectionFibreLattice (m : ℤ) :
    (sectionFibreLattice m).signature = (1, 0, 1) := by
  have hnull : (sectionFibreLattice m).sigNull = 0 := by
    by_contra h
    exact (sectionFibreLattice m).isDegenerate_iff_not_nondegenerate.mp
      ((sectionFibreLattice m).isDegenerate_iff_sigNull_pos.mpr (Nat.pos_of_ne_zero h))
      (isUnimodular_sectionFibreLattice m).nondegenerate
  have hnot := (sectionFibreLattice m).isIndefinite_iff_not_semidef.mp
    (isIndefinite_sectionFibreLattice m)
  have hpos : (sectionFibreLattice m).sigPos ≠ 0 := fun h ↦
    hnot.2 ((sectionFibreLattice m).isNegSemidef_iff_sigPos_eq_zero.mpr h)
  have hneg : (sectionFibreLattice m).sigNeg ≠ 0 := fun h ↦
    hnot.1 ((sectionFibreLattice m).isPosSemidef_iff_sigNeg_eq_zero.mpr h)
  have hsum := (sectionFibreLattice m).signature_sum_eq_finrank
  rw [Module.finrank_fin_fun] at hsum; simp only [signature, Prod.mk.injEq]; omega

/-- **Evenness dichotomy**: $U_{[m]}$ is an even integral lattice if and only if $m$ is even. -/
@[simp, grind =] theorem isEven_sectionFibreLattice_iff (m : ℤ) :
    (sectionFibreLattice m).IsEven ↔ Even m := by
  rw [sectionFibreLattice, isEven_ofGramMatrix_iff, Fin.forall_fin_two]; simp [sectionFibreMatrix]

/-- Explicit integral-lattice isometry $U_{[2k]} \xrightarrow{\sim} U$. -/
noncomputable def sectionFibreEvenIsometry (k : ℤ) :
    Isometry (sectionFibreLattice (2 * k)) hyperbolicPlane where
  toIsometryEquiv :=
    { toLinearEquiv :=
        { toFun := fun x ↦ ![x 0 - k * x 1, x 1], invFun := fun y ↦ ![y 0 + k * y 1, y 1],
          left_inv := fun x ↦ by ext i; fin_cases i <;> simp,
          right_inv := fun y ↦ by ext i; fin_cases i <;> simp,
          map_add' := fun _ _ ↦ by
            ext i; fin_cases i
            · simp only [Pi.add_apply, Fin.zero_eta, Matrix.cons_val_zero]; ring
            · simp only [Pi.add_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero],
          map_smul' := fun _ _ ↦ by
            ext i; fin_cases i
            · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.zero_eta,
                Matrix.cons_val_zero]; ring
            · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.mk_one,
                Matrix.cons_val_one, Matrix.cons_val_zero] }
      map_app' := fun x y ↦ by
        simp only [hyperbolicPlane_form_apply, sectionFibreLattice_form_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_mul, Int.cast_ofNat]; ring }
  map_carrier := by
    ext y; rw [Submodule.mem_map]; refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ?_⟩
    · subst hxy; obtain ⟨z₀, hz₀⟩ := (mem_sectionFibreLattice_carrier_iff _ _).mp hx 0
      obtain ⟨z₁, hz₁⟩ := (mem_sectionFibreLattice_carrier_iff _ _).mp hx 1
      rw [mem_hyperbolicPlane_carrier_iff, Fin.forall_fin_two]
      exact ⟨⟨z₀ - k * z₁, by change _ = x 0 - k * x 1; push_cast; rw [hz₀, hz₁]⟩, ⟨z₁, hz₁⟩⟩
    · obtain ⟨z₀, hz₀⟩ := (mem_hyperbolicPlane_carrier_iff _).mp hy 0
      obtain ⟨z₁, hz₁⟩ := (mem_hyperbolicPlane_carrier_iff _).mp hy 1
      refine ⟨![y 0 + k * y 1, y 1], ?_, by ext i; fin_cases i <;> simp⟩
      rw [mem_sectionFibreLattice_carrier_iff, Fin.forall_fin_two]
      exact ⟨⟨z₀ + k * z₁, by change _ = y 0 + k * y 1; push_cast; rw [hz₀, hz₁]⟩, ⟨z₁, hz₁⟩⟩

/-- Evaluation formula for `sectionFibreEvenIsometry k x`. -/
@[simp, grind =] theorem sectionFibreEvenIsometry_apply (k : ℤ) (x : Fin 2 → ℚ) :
    sectionFibreEvenIsometry k x = ![x 0 - k * x 1, x 1] := by rfl

/-- Inverse evaluation formula for `(sectionFibreEvenIsometry k).symm y`. -/
@[simp, grind =] theorem sectionFibreEvenIsometry_symm_apply (k : ℤ) (y : Fin 2 → ℚ) :
    (sectionFibreEvenIsometry k).symm y = ![y 0 + k * y 1, y 1] :=
  (sectionFibreEvenIsometry k).injective (by ext i; fin_cases i <;> simp)

/-- Explicit K3 section-fibre isometry $U_{[2]} \xrightarrow{\sim} U$. -/
noncomputable def k3SectionFibreIsometry : Isometry k3SectionFibreLattice hyperbolicPlane :=
  (Isometry.ofEq (show k3SectionFibreLattice = sectionFibreLattice (2 * 1) by
    rw [k3SectionFibreLattice_def, mul_one])).trans (sectionFibreEvenIsometry 1)

/-- Evaluation formula for `k3SectionFibreIsometry x`. -/
@[simp, grind =] theorem k3SectionFibreIsometry_apply (x : Fin 2 → ℚ) :
    k3SectionFibreIsometry x = ![x 0 - x 1, x 1] := by
  rw [k3SectionFibreIsometry, Isometry.trans_apply, Isometry.ofEq_apply,
    sectionFibreEvenIsometry_apply, Int.cast_one, one_mul]

/-- Inverse evaluation formula for `k3SectionFibreIsometry.symm y`. -/
@[simp, grind =] theorem k3SectionFibreIsometry_symm_apply (y : Fin 2 → ℚ) :
    k3SectionFibreIsometry.symm y = ![y 0 + y 1, y 1] :=
  k3SectionFibreIsometry.injective (by ext i; fin_cases i <;> simp)

/-- In $U_{[2]}$, `![1, 1]` has norm `0` and `![2, 1]` has norm `+2`. -/
theorem k3SectionFibreLattice_norm_one_one_and_two_one :
    k3SectionFibreLattice.norm ![1, 1] = 0 ∧ k3SectionFibreLattice.norm ![2, 1] = 2 := by
  rw [k3SectionFibreLattice_def, sectionFibreLattice_norm_apply, sectionFibreLattice_norm_apply]
  norm_num

/-- Coordinate `ℤ`-linear equivalence `(ℤ × ℤ) ≃ₗ[ℤ] sectionFibreLattice m`. -/
noncomputable def sectionFibreCarrierEquiv (m : ℤ) : (ℤ × ℤ) ≃ₗ[ℤ] sectionFibreLattice m :=
  ({ toFun := fun p ↦ ![p.1, p.2], invFun := fun v ↦ (v 0, v 1), left_inv := fun p ↦ by simp,
     right_inv := fun v ↦ by ext i; fin_cases i <;> rfl,
     map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl,
     map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl } : (ℤ × ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)).trans
    (ofGramMatrixBasisFunEquiv (sectionFibreMatrix m) (isSymm_sectionFibreMatrix m))

/-- Underlying `Fin 2 → ℚ` vector of `sectionFibreCarrierEquiv m p`. -/
@[simp, grind =] theorem coe_sectionFibreCarrierEquiv_apply (m : ℤ) (p : ℤ × ℤ) :
    (sectionFibreCarrierEquiv m p : Fin 2 → ℚ) = ![(p.1 : ℚ), (p.2 : ℚ)] := by
  change (ofGramMatrixBasisFunEquiv (sectionFibreMatrix m) (isSymm_sectionFibreMatrix m)
    ![p.1, p.2] : Fin 2 → ℚ) = ![(p.1 : ℚ), (p.2 : ℚ)]
  rw [coe_ofGramMatrixBasisFunEquiv_apply]; ext i; fin_cases i <;> rfl

section SplittingInvariants

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- **Integral-lattice section-fibre splitting**: $L \cong U_{[m]} \oplus L|_{W_{f, o}}$. -/
noncomputable def sectionFibreSplittingIsometry (L : TauCeti.IntegralLattice V) {f o : L} {m : ℤ}
    (h : IsSectionFibrePair L.integralForm f o m) : Isometry L
      ((sectionFibreLattice m).orthogonalSum (L.restrict (frameSubmodule L.integralForm f o))) :=
  let W := L.restrict (frameSubmodule L.integralForm f o)
  let e₁ := sectionFibreFrameEquiv L.integralForm L.isSymm_integralForm f o m h
  let e₂ := (sectionFibreCarrierEquiv m).prodCongr
    (L.restrictCarrierEquiv (frameSubmodule L.integralForm f o))
  let e₃ := (orthogonalSumCarrierEquiv (sectionFibreLattice m) W).symm
  Isometry.ofCarrierEquiv (e₁.trans (e₂.trans e₃)) fun x y ↦ by
    obtain ⟨p, rfl⟩ := e₁.symm.surjective x; obtain ⟨q, rfl⟩ := e₁.symm.surjective y
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [apply_sectionFibreFrameEquiv_symm L.isSymm_integralForm h p q,
      integralForm_orthogonalSum]
    have hfst (r : (ℤ × ℤ) × frameSubmodule L.integralForm f o) :
        orthogonalSumFst (sectionFibreLattice m) W (e₃ (e₂ r)) =
          sectionFibreCarrierEquiv m r.1 := by
      rw [orthogonalSumFst_apply]; dsimp only [e₃, e₂]
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.prodCongr_apply]
    have hsnd (r : (ℤ × ℤ) × frameSubmodule L.integralForm f o) :
        orthogonalSumSnd (sectionFibreLattice m) W (e₃ (e₂ r)) =
          L.restrictCarrierEquiv (frameSubmodule L.integralForm f o) r.2 := by
      rw [orthogonalSumSnd_apply]; dsimp only [e₃, e₂]
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.prodCongr_apply]
    rw [hfst p, hfst q, hsnd p, hsnd q, L.integralForm_restrictCarrierEquiv]; congr 1
    apply Int.cast_injective (α := ℚ)
    rw [integralForm_cast, coe_sectionFibreCarrierEquiv_apply, coe_sectionFibreCarrierEquiv_apply,
      sectionFibreLattice_form_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring

/-- Rank decomposition $\mathrm{rank}_{\mathbb{Z}}(L) = 2 + \mathrm{rank}_{\mathbb{Z}}(W)$. -/
theorem finrank_eq_two_add_finrank_frameSubmodule (L : TauCeti.IntegralLattice V) {f o : L} {m : ℤ}
    (h : IsSectionFibrePair L.integralForm f o m) :
    Module.finrank ℤ L = 2 + Module.finrank ℤ (L.restrict (frameSubmodule L.integralForm f o)) := by
  rw [(sectionFibreSplittingIsometry L h).finrank_carrier_eq, finrank_orthogonalSum,
    finrank_sectionFibreLattice]

/-- Signed determinant relation $\det(L) = -\det(W)$. -/
theorem determinant_eq_neg_determinant_frameSubmodule (L : TauCeti.IntegralLattice V) {f o : L}
    {m : ℤ} (h : IsSectionFibrePair L.integralForm f o m) :
    L.determinant = -(L.restrict (frameSubmodule L.integralForm f o)).determinant := by
  rw [(sectionFibreSplittingIsometry L h).determinant_eq, determinant_orthogonalSum,
    determinant_sectionFibreLattice, neg_one_mul]

/-- Discriminant equality $\mathrm{disc}(L) = \mathrm{disc}(W)$. -/
theorem discriminant_eq_discriminant_frameSubmodule (L : TauCeti.IntegralLattice V) {f o : L}
    {m : ℤ} (h : IsSectionFibrePair L.integralForm f o m) :
    L.discriminant = (L.restrict (frameSubmodule L.integralForm f o)).discriminant := by
  rw [(sectionFibreSplittingIsometry L h).discriminant_eq, discriminant_orthogonalSum,
    discriminant_sectionFibreLattice, one_mul]

/-- Signature shift $(n_+(L), n_0(L), n_-(L)) = (1 + n_+(W), n_0(W), 1 + n_-(W))$. -/
theorem signature_eq_of_sectionFibrePair (L : TauCeti.IntegralLattice V) {f o : L} {m : ℤ}
    (h : IsSectionFibrePair L.integralForm f o m) :
    L.signature =
      (1 + (L.restrict (frameSubmodule L.integralForm f o)).sigPos,
        (L.restrict (frameSubmodule L.integralForm f o)).sigNull,
        1 + (L.restrict (frameSubmodule L.integralForm f o)).sigNeg) := by
  have hsig := signature_sectionFibreLattice m
  rw [(sectionFibreSplittingIsometry L h).signature_eq, signature_orthogonalSum,
    (show (sectionFibreLattice m).sigPos = 1 from congrArg Prod.fst hsig),
    (show (sectionFibreLattice m).sigNull = 0 from congrArg (Prod.fst ∘ Prod.snd) hsig),
    (show (sectionFibreLattice m).sigNeg = 1 from congrArg (Prod.snd ∘ Prod.snd) hsig), zero_add]

/-- **Hyperbolic frame criterion**: for `W := L.restrict (frameSubmodule L.integralForm f o)`,
`L` has signature `(1, 0, ρ - 1)` iff `W` is negative-definite of rank `ρ - 2` (`2 ≤ ρ`). -/
theorem signature_eq_hyperbolic_iff_of_sectionFibrePair (L : TauCeti.IntegralLattice V) {f o : L}
    {m : ℤ} (h : IsSectionFibrePair L.integralForm f o m) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    L.signature = (1, 0, ρ - 1) ↔
      (L.restrict (frameSubmodule L.integralForm f o)).IsNegDef ∧
        Module.finrank ℤ (L.restrict (frameSubmodule L.integralForm f o)) = ρ - 2 := by
  have hsum : (L.restrict (frameSubmodule L.integralForm f o)).sigPos +
      (L.restrict (frameSubmodule L.integralForm f o)).sigNull +
      (L.restrict (frameSubmodule L.integralForm f o)).sigNeg =
      Module.finrank ℤ (L.restrict (frameSubmodule L.integralForm f o)) := by
    rw [(L.restrict (frameSubmodule L.integralForm f o)).finrank_carrier]
    exact (L.restrict (frameSubmodule L.integralForm f o)).signature_sum_eq_finrank
  have hneg :=
    (L.restrict (frameSubmodule L.integralForm f o)).isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero
  rw [signature_eq_of_sectionFibrePair L h, hneg]; simp only [Prod.mk.injEq]
  refine ⟨fun ⟨_, _, _⟩ ↦ ?_, fun ⟨⟨_, _⟩, _⟩ ↦ ?_⟩ <;> omega

/-- Restricting an even lattice `L` to any frame submodule yields an even lattice. -/
theorem isEven_restrict_frameSubmodule {L : TauCeti.IntegralLattice V} (hL : L.IsEven) (f o : L) :
    (L.restrict (frameSubmodule L.integralForm f o)).IsEven := by
  rw [L.isEven_restrict_iff]; intro s
  rw [L.even_integralNorm_iff]; exact hL.exists_norm_eq_two_mul s.1

/-- Restricting a nondegenerate `L` to the frame of a section-fibre pair is nondegenerate. -/
theorem isNondegenerate_restrict_frameSubmodule (L : TauCeti.IntegralLattice V) [L.IsNondegenerate]
    {f o : L} {m : ℤ} (h : IsSectionFibrePair L.integralForm f o m) :
    (L.restrict (frameSubmodule L.integralForm f o)).IsNondegenerate :=
  have hnd : ((sectionFibreLattice m).orthogonalSum
      (L.restrict (frameSubmodule L.integralForm f o))).form.Nondegenerate :=
    (sectionFibreSplittingIsometry L h).form_nondegenerate_iff.mp L.form_nondegenerate
  ⟨((sectionFibreLattice m).nondegenerate_orthogonalSum_iff _).mp hnd |>.2⟩

/-- **Discriminant quadratic module preservation**: $A_L \cong A_W$ when `m = 2 * k` is even. -/
noncomputable def sectionFibreDiscriminantQuadraticIsometry (L : TauCeti.IntegralLattice V)
    [L.IsNondegenerate] {f o : L} {k : ℤ}
    (h : IsSectionFibrePair L.integralForm f o (2 * k)) (hL : L.IsEven) :
    let _ : (L.restrict (frameSubmodule L.integralForm f o)).IsNondegenerate :=
      isNondegenerate_restrict_frameSubmodule L h
    FiniteQuadraticModule.Isometry
      (L.discriminantQuadraticModule hL)
      ((L.restrict (frameSubmodule L.integralForm f o)).discriminantQuadraticModule
        (isEven_restrict_frameSubmodule hL f o)) :=
  let W := L.restrict (frameSubmodule L.integralForm f o)
  let _ : W.IsNondegenerate := isNondegenerate_restrict_frameSubmodule L h
  have hU := (isEven_sectionFibreLattice_iff (2 * k)).mpr (even_two_mul k)
  have hW := isEven_restrict_frameSubmodule hL f o
  have hsub : Subsingleton ((sectionFibreLattice (2 * k)).discriminantQuadraticModule hU) :=
    (isUnimodular_iff_subsingleton_discriminantGroup _).mp
      (isUnimodular_sectionFibreLattice (2 * k))
  (((sectionFibreSplittingIsometry L h).discriminantQuadraticIsometry hL).trans
    (discriminantQuadraticIsometryOrthogonalSum (sectionFibreLattice (2 * k)) W hU hW)).trans
    { toLinearEquiv := LinearEquiv.ofLinearMap (LinearMap.snd _ _ _) (LinearMap.inr _ _ _)
        (LinearMap.ext fun _ ↦ rfl) (LinearMap.ext fun p ↦ Prod.ext (hsub.elim 0 p.1) rfl)
      map_app' := fun p ↦ by
        change (W.discriminantQuadraticModule hW).quadratic p.2 =
          ((sectionFibreLattice (2 * k)).discriminantQuadraticModule hU).quadratic p.1 +
            (W.discriminantQuadraticModule hW).quadratic p.2
        rw [hsub.elim p.1 0, map_zero, zero_add] }

end SplittingInvariants

end PaperLib.IntegralLattice

namespace PaperLib.AlgebraicGeometry

open _root_.AlgebraicGeometry

private lemma signature_orthogonalSum_of_eq {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] {L : IntegralLattice V} {M : IntegralLattice W}
    {p₁ n₁ m₁ p₂ n₂ m₂ : ℕ} (hL : L.signature = (p₁, n₁, m₁)) (hM : M.signature = (p₂, n₂, m₂)) :
    (L.orthogonalSum M).signature = (p₁ + p₂, n₁ + n₂, m₁ + m₂) := by
  rw [signature_orthogonalSum, (show L.sigPos = p₁ from congrArg Prod.fst hL),
    (show L.sigNull = n₁ from congrArg (Prod.fst ∘ Prod.snd) hL),
    (show L.sigNeg = m₁ from congrArg (Prod.snd ∘ Prod.snd) hL),
    (show M.sigPos = p₂ from congrArg Prod.fst hM),
    (show M.sigNull = n₂ from congrArg (Prod.fst ∘ Prod.snd) hM),
    (show M.sigNeg = m₂ from congrArg (Prod.snd ∘ Prod.snd) hM)]

private lemma isIndefinite_of_signature_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L : IntegralLattice V} {p n m : ℕ} (hsig : L.signature = (p, n, m)) (hp : 0 < p)
    (hm : 0 < m) : L.IsIndefinite := by
  have hp' : L.sigPos = p := congrArg Prod.fst hsig
  have hm' : L.sigNeg = m := congrArg (Prod.snd ∘ Prod.snd) hsig
  exact L.isIndefinite_iff_not_semidef.mpr
    ⟨fun h ↦ (hm' ▸ hm).ne' (L.isPosSemidef_iff_sigNeg_eq_zero.mp h),
      fun h ↦ (hp' ▸ hp).ne' (L.isNegSemidef_iff_sigPos_eq_zero.mp h)⟩

/-- Transcendental-plus-frame K3 lattice $U^{\oplus 2} \oplus E_8(-1)^{\oplus 2}$. -/
@[expose] noncomputable def k3TranscendentalFrameLattice :=
  hyperbolicPlaneTwo.orthogonalSum negativeE₈PairLattice

/-- `k3TranscendentalFrameLattice` is nondegenerate. -/
instance instIsNondegenerateK3TranscendentalFrameLattice :
    k3TranscendentalFrameLattice.IsNondegenerate :=
  instIsNondegenerateOrthogonalSum hyperbolicPlaneTwo negativeE₈PairLattice

/-- `k3TranscendentalFrameLattice` has `ℤ`-rank `20`. -/
@[simp, grind =] theorem finrank_k3TranscendentalFrameLattice :
    Module.finrank ℤ k3TranscendentalFrameLattice = 20 := by
  rw [k3TranscendentalFrameLattice, finrank_orthogonalSum, finrank_hyperbolicPlaneTwo,
    finrank_negativeE₈PairLattice]

/-- `k3TranscendentalFrameLattice` has discriminant `1`. -/
@[simp, grind =] theorem discriminant_k3TranscendentalFrameLattice :
    k3TranscendentalFrameLattice.discriminant = 1 := by simp [k3TranscendentalFrameLattice]

/-- `k3TranscendentalFrameLattice` has signed determinant `1`. -/
@[simp, grind =] theorem determinant_k3TranscendentalFrameLattice :
    k3TranscendentalFrameLattice.determinant = 1 := by simp [k3TranscendentalFrameLattice]

/-- Signature of `k3TranscendentalFrameLattice` is `(2, 0, 18)`. -/
@[grind =] theorem signature_k3TranscendentalFrameLattice :
    k3TranscendentalFrameLattice.signature = (2, 0, 18) :=
  signature_orthogonalSum_of_eq signature_hyperbolicPlaneTwo signature_negativeE₈PairLattice

/-- `k3TranscendentalFrameLattice` is even, unimodular, and indefinite. -/
theorem isEven_and_isUnimodular_k3TranscendentalFrameLattice :
    k3TranscendentalFrameLattice.IsEven ∧ k3TranscendentalFrameLattice.IsUnimodular ∧
      k3TranscendentalFrameLattice.IsIndefinite :=
  ⟨(isEven_orthogonalSum_iff _ _).mpr ⟨isEven_hyperbolicPlaneTwo, isEven_negativeE₈PairLattice⟩,
    isUnimodular_orthogonalSum_of_isUnimodular isUnimodular_hyperbolicPlaneTwo
      isUnimodular_negativeE₈PairLattice,
    isIndefinite_of_signature_eq signature_k3TranscendentalFrameLattice (by decide) (by decide)⟩

/-- Canonical K3 splitting `k3Lattice ≅ U ⊕ k3TranscendentalFrameLattice`. -/
noncomputable def k3LatticeIsoSectionFibre :
    Isometry k3Lattice (hyperbolicPlane.orthogonalSum k3TranscendentalFrameLattice) :=
  Isometry.orthogonalSumAssoc hyperbolicPlane hyperbolicPlaneTwo negativeE₈PairLattice

/-- Forward evaluation formula for `k3LatticeIsoSectionFibre`. -/
@[simp, grind =] theorem k3LatticeIsoSectionFibre_apply
    (p : ((Fin 2 → ℚ) × (Fin 2 → ℚ) × (Fin 2 → ℚ)) × (Fin 8 → ℚ) × (Fin 8 → ℚ)) :
    k3LatticeIsoSectionFibre p = (p.1.1, (p.1.2, p.2)) :=
  Isometry.orthogonalSumAssoc_apply hyperbolicPlane hyperbolicPlaneTwo negativeE₈PairLattice p

/-- Inverse evaluation formula for `k3LatticeIsoSectionFibre.symm`. -/
@[simp, grind =] theorem k3LatticeIsoSectionFibre_symm_apply
    (q : (Fin 2 → ℚ) × ((Fin 2 → ℚ) × (Fin 2 → ℚ)) × (Fin 8 → ℚ) × (Fin 8 → ℚ)) :
    k3LatticeIsoSectionFibre.symm q = ((q.1, q.2.1), q.2.2) :=
  Isometry.orthogonalSumAssoc_symm_apply hyperbolicPlane hyperbolicPlaneTwo negativeE₈PairLattice q

private lemma neg_two_mul_natCast_lt_zero (k : ℕ) [NeZero k] : -2 * (k : ℤ) < 0 := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k); omega

-- Synthesized by typeclass search for `rankOne (-2 * (k : ℤ))` nondegeneracy in
-- `instIsNondegenerateK3Picard19FrameLattice` and `instIsNondegenerateK3Picard20FrameLattice`.
private instance instNeZeroNegTwoMulNatCast (k : ℕ) [NeZero k] : NeZero (-2 * (k : ℤ)) :=
  ⟨(neg_two_mul_natCast_lt_zero k).ne⟩

/-- Negative-definite rank-`17` frame $E_8(-1)^{\oplus 2} \oplus \langle -2 k \rangle$. -/
@[expose] noncomputable def k3Picard19FrameLattice (k : ℕ) :=
  negativeE₈PairLattice.orthogonalSum (rankOne (-2 * (k : ℤ)))

/-- Morrison's $E_8(-1)^{\oplus 2}$-framed Picard-rank-`19` K3 model
$M_k = U \oplus E_8(-1)^{\oplus 2} \oplus \langle -2 k \rangle$. -/
@[expose] noncomputable def k3Picard19Lattice (k : ℕ) :=
  hyperbolicPlane.orthogonalSum (k3Picard19FrameLattice k)

/-- `k3Picard19FrameLattice k` is nondegenerate for `k ≠ 0`. -/
instance instIsNondegenerateK3Picard19FrameLattice (k : ℕ) [NeZero k] :
    (k3Picard19FrameLattice k).IsNondegenerate :=
  instIsNondegenerateOrthogonalSum negativeE₈PairLattice (rankOne (-2 * (k : ℤ)))

/-- `k3Picard19Lattice k` is nondegenerate for `k ≠ 0`. -/
instance instIsNondegenerateK3Picard19Lattice (k : ℕ) [NeZero k] :
    (k3Picard19Lattice k).IsNondegenerate :=
  instIsNondegenerateOrthogonalSum hyperbolicPlane (k3Picard19FrameLattice k)

/-- `k3Picard19FrameLattice k` is even and negative definite of rank `17` and signature
`(0, 0, 17)`. -/
theorem isNegDef_k3Picard19FrameLattice (k : ℕ) [NeZero k] :
    (k3Picard19FrameLattice k).IsEven ∧ (k3Picard19FrameLattice k).IsNegDef ∧
      Module.finrank ℤ (k3Picard19FrameLattice k) = 17 ∧
      (k3Picard19FrameLattice k).signature = (0, 0, 17) := by
  refine ⟨(isEven_orthogonalSum_iff _ _).mpr
      ⟨isEven_negativeE₈PairLattice, (isEven_rankOne_iff _).mpr ⟨-(k : ℤ), by ring⟩⟩,
    isNegDef_orthogonalSum_of_isNegDef isNegDef_negativeE₈PairLattice
      (isNegDef_rankOne (neg_two_mul_natCast_lt_zero k)), ?_,
    signature_orthogonalSum_of_eq signature_negativeE₈PairLattice
      (rankOne_signature_of_neg (neg_two_mul_natCast_lt_zero k))⟩
  rw [k3Picard19FrameLattice, finrank_orthogonalSum, finrank_negativeE₈PairLattice, finrank_rankOne]

/-- Discriminant of `k3Picard19Lattice k` equals `2 * k`. -/
@[simp, grind =] theorem discriminant_k3Picard19Lattice (k : ℕ) :
    (k3Picard19Lattice k).discriminant = 2 * k := by
  rw [k3Picard19Lattice, k3Picard19FrameLattice, discriminant_orthogonalSum,
    discriminant_orthogonalSum, hyperbolicPlane_discriminant, discriminant_negativeE₈PairLattice,
    rankOne_discriminant]; omega

/-- Invariants of `k3Picard19Lattice k`: even, rank `19`, signature `(1, 0, 18)`, `IsIndefinite`. -/
theorem signature_k3Picard19Lattice (k : ℕ) [NeZero k] :
    (k3Picard19Lattice k).IsEven ∧ Module.finrank ℤ (k3Picard19Lattice k) = 19 ∧
      (k3Picard19Lattice k).signature = (1, 0, 18) ∧ (k3Picard19Lattice k).IsIndefinite := by
  have h19 := isNegDef_k3Picard19FrameLattice k
  have hsig : (k3Picard19Lattice k).signature = (1, 0, 18) :=
    signature_orthogonalSum_of_eq hyperbolicPlane_signature h19.2.2.2
  refine ⟨(isEven_orthogonalSum_iff _ _).mpr ⟨isEven_hyperbolicPlane, h19.1⟩, ?_, hsig,
    isIndefinite_of_signature_eq hsig (by decide) (by decide)⟩
  rw [k3Picard19Lattice, finrank_orthogonalSum, hyperbolicPlane.finrank_carrier,
    Module.finrank_fin_fun, h19.2.2.1]

/-- Negative-definite rank-`18` frame
$E_8(-1)^{\oplus 2} \oplus \langle -2 d_1 \rangle \oplus \langle -2 d_2 \rangle$. -/
@[expose] noncomputable def k3Picard20FrameLattice (d₁ d₂ : ℕ) :=
  (k3Picard19FrameLattice d₁).orthogonalSum (rankOne (-2 * (d₂ : ℤ)))

/-- Picard-rank-`20` singular K3 model
$U \oplus E_8(-1)^{\oplus 2} \oplus \langle -2 d_1 \rangle \oplus \langle -2 d_2 \rangle$. -/
@[expose] noncomputable def k3Picard20Lattice (d₁ d₂ : ℕ) :=
  hyperbolicPlane.orthogonalSum (k3Picard20FrameLattice d₁ d₂)

/-- `k3Picard20FrameLattice d₁ d₂` is nondegenerate for `d₁, d₂ ≠ 0`. -/
instance instIsNondegenerateK3Picard20FrameLattice (d₁ d₂ : ℕ) [NeZero d₁] [NeZero d₂] :
    (k3Picard20FrameLattice d₁ d₂).IsNondegenerate :=
  instIsNondegenerateOrthogonalSum (k3Picard19FrameLattice d₁) (rankOne (-2 * (d₂ : ℤ)))

/-- `k3Picard20Lattice d₁ d₂` is nondegenerate for `d₁, d₂ ≠ 0`. -/
instance instIsNondegenerateK3Picard20Lattice (d₁ d₂ : ℕ) [NeZero d₁] [NeZero d₂] :
    (k3Picard20Lattice d₁ d₂).IsNondegenerate :=
  instIsNondegenerateOrthogonalSum hyperbolicPlane (k3Picard20FrameLattice d₁ d₂)

/-- `k3Picard20FrameLattice d₁ d₂` is even and negative definite of rank `18` and signature
`(0, 0, 18)`. -/
theorem isNegDef_k3Picard20FrameLattice (d₁ d₂ : ℕ) [NeZero d₁] [NeZero d₂] :
    (k3Picard20FrameLattice d₁ d₂).IsEven ∧ (k3Picard20FrameLattice d₁ d₂).IsNegDef ∧
      Module.finrank ℤ (k3Picard20FrameLattice d₁ d₂) = 18 ∧
      (k3Picard20FrameLattice d₁ d₂).signature = (0, 0, 18) := by
  have h19 := isNegDef_k3Picard19FrameLattice d₁
  refine ⟨(isEven_orthogonalSum_iff _ _).mpr
      ⟨h19.1, (isEven_rankOne_iff _).mpr ⟨-(d₂ : ℤ), by ring⟩⟩,
    isNegDef_orthogonalSum_of_isNegDef h19.2.1
      (isNegDef_rankOne (neg_two_mul_natCast_lt_zero d₂)), ?_,
    signature_orthogonalSum_of_eq h19.2.2.2
      (rankOne_signature_of_neg (neg_two_mul_natCast_lt_zero d₂))⟩
  rw [k3Picard20FrameLattice, finrank_orthogonalSum, h19.2.2.1, finrank_rankOne]

/-- Discriminant of `k3Picard20Lattice d₁ d₂` equals `4 * d₁ * d₂`. -/
@[simp, grind =] theorem discriminant_k3Picard20Lattice (d₁ d₂ : ℕ) :
    (k3Picard20Lattice d₁ d₂).discriminant = 4 * d₁ * d₂ := by
  have h1 : (-2 * (d₁ : ℤ)).natAbs = 2 * d₁ := by omega
  have h2 : (-2 * (d₂ : ℤ)).natAbs = 2 * d₂ := by omega
  rw [k3Picard20Lattice, k3Picard20FrameLattice, k3Picard19FrameLattice,
    discriminant_orthogonalSum, discriminant_orthogonalSum, discriminant_orthogonalSum,
    hyperbolicPlane_discriminant, discriminant_negativeE₈PairLattice, rankOne_discriminant,
    rankOne_discriminant, h1, h2]; ring

/-- Invariants of `k3Picard20Lattice d₁ d₂`: even, rank `20`, signature `(1, 0, 19)`,
`IsIndefinite`. -/
theorem signature_k3Picard20Lattice (d₁ d₂ : ℕ) [NeZero d₁] [NeZero d₂] :
    (k3Picard20Lattice d₁ d₂).IsEven ∧ Module.finrank ℤ (k3Picard20Lattice d₁ d₂) = 20 ∧
      (k3Picard20Lattice d₁ d₂).signature = (1, 0, 19) ∧
      (k3Picard20Lattice d₁ d₂).IsIndefinite := by
  have h20 := isNegDef_k3Picard20FrameLattice d₁ d₂
  have hsig : (k3Picard20Lattice d₁ d₂).signature = (1, 0, 19) :=
    signature_orthogonalSum_of_eq hyperbolicPlane_signature h20.2.2.2
  refine ⟨(isEven_orthogonalSum_iff _ _).mpr ⟨isEven_hyperbolicPlane, h20.1⟩, ?_, hsig,
    isIndefinite_of_signature_eq hsig (by decide) (by decide)⟩
  rw [k3Picard20Lattice, finrank_orthogonalSum, hyperbolicPlane.finrank_carrier,
    Module.finrank_fin_fun, h20.2.2.1]

/-- The negative-definite rank-`16` spinor-glued lattice $D_{16}^+(-1) := -D_{16}^+$. -/
noncomputable def negativeTypeD₁₆PlusLattice : IntegralLattice (Fin 16 → ℚ) :=
  -checkerboardPlusLattice 16 (by decide)

/-- `negativeTypeD₁₆PlusLattice` is nondegenerate. -/
instance instIsNondegenerateNegativeTypeD₁₆PlusLattice :
    negativeTypeD₁₆PlusLattice.IsNondegenerate :=
  instIsNondegenerateNeg (checkerboardPlusLattice 16 (by decide))

/-- `negativeTypeD₁₆PlusLattice` has `ℤ`-rank `16`. -/
@[simp, grind =] theorem finrank_negativeTypeD₁₆PlusLattice :
    Module.finrank ℤ negativeTypeD₁₆PlusLattice = 16 := by
  rw [negativeTypeD₁₆PlusLattice, finrank_neg, finrank_checkerboardPlusLattice]

/-- `negativeTypeD₁₆PlusLattice` has discriminant `1`. -/
@[simp, grind =] theorem discriminant_negativeTypeD₁₆PlusLattice :
    negativeTypeD₁₆PlusLattice.discriminant = 1 := by
  rw [negativeTypeD₁₆PlusLattice, discriminant_neg, discriminant_checkerboardPlusLattice]

/-- `negativeTypeD₁₆PlusLattice` has signature `(0, 0, 16)`. -/
@[simp, grind =] theorem signature_negativeTypeD₁₆PlusLattice :
    negativeTypeD₁₆PlusLattice.signature = (0, 0, 16) := by
  have hsig := (isPosDef_checkerboardPlusLattice 16 (by decide)).signature_eq
  rw [finrank_checkerboardPlusLattice 16 (by decide)] at hsig
  rw [negativeTypeD₁₆PlusLattice, signature_neg,
    (show (checkerboardPlusLattice 16 (by decide)).sigNeg = 0 from
      congrArg (Prod.snd ∘ Prod.snd) hsig),
    (show (checkerboardPlusLattice 16 (by decide)).sigNull = 0 from
      congrArg (Prod.fst ∘ Prod.snd) hsig),
    (show (checkerboardPlusLattice 16 (by decide)).sigPos = 16 from congrArg Prod.fst hsig)]

/-- `negativeTypeD₁₆PlusLattice` has signed determinant `1`. -/
@[simp, grind =] theorem determinant_negativeTypeD₁₆PlusLattice :
    negativeTypeD₁₆PlusLattice.determinant = 1 := by
  have hn : negativeTypeD₁₆PlusLattice.sigNeg = 16 :=
    congrArg (Prod.snd ∘ Prod.snd) signature_negativeTypeD₁₆PlusLattice
  rw [negativeTypeD₁₆PlusLattice.determinant_eq_neg_one_pow_sigNeg_mul_discriminant, hn,
    discriminant_negativeTypeD₁₆PlusLattice]; norm_num

/-- `negativeTypeD₁₆PlusLattice` is even, negative definite, and unimodular. -/
theorem isNegDef_negativeTypeD₁₆PlusLattice :
    negativeTypeD₁₆PlusLattice.IsEven ∧ negativeTypeD₁₆PlusLattice.IsNegDef ∧
      negativeTypeD₁₆PlusLattice.IsUnimodular :=
  ⟨(isEven_neg_iff _).mpr (isEven_checkerboardPlusLattice 16 (by decide)),
    (isNegDef_neg_iff _).mpr (isPosDef_checkerboardPlusLattice 16 (by decide)),
    negativeTypeD₁₆PlusLattice.isUnimodular_iff_discriminant_eq_one.mpr
      discriminant_negativeTypeD₁₆PlusLattice⟩

private lemma invariants_hyperbolicPlane_frame {V : Type*} [AddCommGroup V] [Module ℚ V]
    {W : IntegralLattice V} (hE : W.IsEven) (hU : W.IsUnimodular) (hr : Module.finrank ℤ W = 16)
    (hsig : W.signature = (0, 0, 16)) (hd : W.discriminant = 1) (hdet : W.determinant = 1) :
    (hyperbolicPlane.orthogonalSum W).IsEven ∧ (hyperbolicPlane.orthogonalSum W).IsUnimodular ∧
      (hyperbolicPlane.orthogonalSum W).IsIndefinite ∧
      Module.finrank ℤ (hyperbolicPlane.orthogonalSum W) = 18 ∧
      (hyperbolicPlane.orthogonalSum W).signature = (1, 0, 17) ∧
      (hyperbolicPlane.orthogonalSum W).discriminant = 1 ∧
      (hyperbolicPlane.orthogonalSum W).determinant = -1 := by
  have hs := signature_orthogonalSum_of_eq hyperbolicPlane_signature hsig
  refine ⟨(isEven_orthogonalSum_iff _ _).mpr ⟨isEven_hyperbolicPlane, hE⟩,
    isUnimodular_orthogonalSum_of_isUnimodular
      (hyperbolicPlane.isUnimodular_iff_discriminant_eq_one.mpr hyperbolicPlane_discriminant) hU,
    isIndefinite_of_signature_eq hs (by decide) (by decide), ?_, hs, by simp [hd], by simp [hdet]⟩
  rw [finrank_orthogonalSum, hyperbolicPlane.finrank_carrier, Module.finrank_fin_fun, hr]

/-- Invariants of the rank-`18` Jacobian K3 lattice $U \oplus E_8(-1)^{\oplus 2}$. -/
theorem invariants_hyperbolicPlane_negativeE₈Pair :
    (hyperbolicPlane.orthogonalSum negativeE₈PairLattice).IsEven ∧
      (hyperbolicPlane.orthogonalSum negativeE₈PairLattice).IsUnimodular ∧
      (hyperbolicPlane.orthogonalSum negativeE₈PairLattice).IsIndefinite ∧
      Module.finrank ℤ (hyperbolicPlane.orthogonalSum negativeE₈PairLattice) = 18 ∧
      (hyperbolicPlane.orthogonalSum negativeE₈PairLattice).signature = (1, 0, 17) ∧
      (hyperbolicPlane.orthogonalSum negativeE₈PairLattice).discriminant = 1 ∧
      (hyperbolicPlane.orthogonalSum negativeE₈PairLattice).determinant = -1 :=
  invariants_hyperbolicPlane_frame isEven_negativeE₈PairLattice isUnimodular_negativeE₈PairLattice
    finrank_negativeE₈PairLattice signature_negativeE₈PairLattice
    discriminant_negativeE₈PairLattice determinant_negativeE₈PairLattice

/-- Invariants of the rank-`18` Jacobian K3 lattice $U \oplus D_{16}^+(-1)$. -/
theorem invariants_hyperbolicPlane_negativeTypeD₁₆Plus :
    (hyperbolicPlane.orthogonalSum negativeTypeD₁₆PlusLattice).IsEven ∧
      (hyperbolicPlane.orthogonalSum negativeTypeD₁₆PlusLattice).IsUnimodular ∧
      (hyperbolicPlane.orthogonalSum negativeTypeD₁₆PlusLattice).IsIndefinite ∧
      Module.finrank ℤ (hyperbolicPlane.orthogonalSum negativeTypeD₁₆PlusLattice) = 18 ∧
      (hyperbolicPlane.orthogonalSum negativeTypeD₁₆PlusLattice).signature = (1, 0, 17) ∧
      (hyperbolicPlane.orthogonalSum negativeTypeD₁₆PlusLattice).discriminant = 1 ∧
      (hyperbolicPlane.orthogonalSum negativeTypeD₁₆PlusLattice).determinant = -1 :=
  invariants_hyperbolicPlane_frame isNegDef_negativeTypeD₁₆PlusLattice.1
    isNegDef_negativeTypeD₁₆PlusLattice.2.2 finrank_negativeTypeD₁₆PlusLattice
    signature_negativeTypeD₁₆PlusLattice discriminant_negativeTypeD₁₆PlusLattice
    determinant_negativeTypeD₁₆PlusLattice

private lemma span_vectorsOfNorm_neg_two_neg {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V) :
    Submodule.span ℤ ((-L).vectorsOfNorm (-2)) = ⊤ ↔ Submodule.span ℤ (L.vectorsOfNorm 2) = ⊤ := by
  have hset : (-L).vectorsOfNorm (-2) = L.vectorsOfNorm 2 := by
    ext x; rw [mem_vectorsOfNorm, mem_vectorsOfNorm, norm_apply, norm_apply, neg_form,
      LinearMap.neg_apply, LinearMap.neg_apply]; constructor <;> intro h <;> linarith
  change Submodule.span ℤ ((-L).vectorsOfNorm (-2)) = (⊤ : Submodule ℤ L) ↔ _; rw [hset]

/-- **Distinct Jacobian K3 fibration frames**: $E_8(-1)^{\oplus 2}$ and $D_{16}^+(-1)$ are
non-isometric negative-definite even unimodular lattices of rank `16`: in $E_8^{\oplus 2}$ the
norm-`2` roots span the lattice (`index = 1`), whereas in $D_{16}^+$ they span $D_{16}$
(`[D₁₆⁺ : D₁₆] = 2`). -/
theorem isEmpty_isometry_negativeE₈Pair_negativeTypeD₁₆Plus :
    IsEmpty (Isometry negativeE₈PairLattice negativeTypeD₁₆PlusLattice) :=
  ⟨fun e ↦ by
    have hdiag (i : Fin 8) : (CartanMatrix.E 8) i i = 2 := by revert i; decide
    have hE8 : Submodule.span ℤ (typeE₈RootLattice.vectorsOfNorm 2) = ⊤ := by
      have hle : Submodule.span ℤ (Set.range (Pi.basisFun ℚ (Fin 8))) ≤
          (Submodule.span ℤ (typeE₈RootLattice.vectorsOfNorm 2)).map
            typeE₈RootLattice.carrier.subtype := by
        refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩
        have hi : Pi.basisFun ℚ (Fin 8) i ∈ typeE₈RootLattice.carrier := by
          rw [typeE₈RootLattice_carrier]; exact Submodule.subset_span ⟨i, rfl⟩
        have hnorm : typeE₈RootLattice.norm (Pi.basisFun ℚ (Fin 8) i) = 2 := by
          rw [norm_apply, ← typeE₈SimpleRoot_eq_basisFun, form_typeE₈SimpleRoot_typeE₈SimpleRoot,
            hdiag i, Int.cast_ofNat]
        exact ⟨⟨_, hi⟩, Submodule.subset_span (mem_vectorsOfNorm.mpr hnorm), rfl⟩
      refine eq_top_iff.mpr fun x _ ↦ ?_
      have hx : (x : Fin 8 → ℚ) ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℚ (Fin 8))) := by
        rw [← typeE₈RootLattice_carrier]; exact x.2
      obtain ⟨y, hy, hyx⟩ := hle hx; rwa [← Subtype.ext hyx]
    have hnegE8 : Submodule.span ℤ (negativeTypeE₈RootLattice.vectorsOfNorm (-2)) = ⊤ :=
      negativeTypeE₈RootLattice_def ▸ (span_vectorsOfNorm_neg_two_neg _).mpr hE8
    have htop : Submodule.span ℤ (negativeE₈PairLattice.vectorsOfNorm (-2)) = ⊤ := by
      rw [negativeE₈PairLattice_def]
      have hinl : (⊤ : Submodule ℤ negativeTypeE₈RootLattice).map (orthogonalSumInl _ _) ≤
          Submodule.span ℤ ((negativeTypeE₈RootLattice.orthogonalSum
            negativeTypeE₈RootLattice).vectorsOfNorm (-2)) := by
        rw [← hnegE8, Submodule.map_span]; refine Submodule.span_mono ?_; rintro _ ⟨v, hv, rfl⟩
        rw [mem_vectorsOfNorm, norm_apply, orthogonalSum_form, orthogonalSumInl_apply,
          LinearMap.BilinForm.prod_apply]; simp only [map_zero, add_zero, ← norm_apply]
        exact mem_vectorsOfNorm.mp hv
      have hinr : (⊤ : Submodule ℤ negativeTypeE₈RootLattice).map (orthogonalSumInr _ _) ≤
          Submodule.span ℤ ((negativeTypeE₈RootLattice.orthogonalSum
            negativeTypeE₈RootLattice).vectorsOfNorm (-2)) := by
        rw [← hnegE8, Submodule.map_span]; refine Submodule.span_mono ?_; rintro _ ⟨v, hv, rfl⟩
        rw [mem_vectorsOfNorm, norm_apply, orthogonalSum_form, orthogonalSumInr_apply,
          LinearMap.BilinForm.prod_apply]; simp only [map_zero, zero_add, ← norm_apply]
        exact mem_vectorsOfNorm.mp hv
      refine eq_top_iff.mpr fun p _ ↦ ?_; rw [← orthogonalSumInl_fst_add_inr_snd_eq _ _ p]
      exact add_mem (hinl ⟨_, Submodule.mem_top, rfl⟩) (hinr ⟨_, Submodule.mem_top, rfl⟩)
    have hne : Submodule.span ℤ (negativeTypeD₁₆PlusLattice.vectorsOfNorm (-2)) ≠ ⊤ := by
      rw [negativeTypeD₁₆PlusLattice, Ne, span_vectorsOfNorm_neg_two_neg]
      exact span_vectorsOfNorm_two_checkerboardPlusLattice_ne_top 16 (by decide) (by decide)
    refine hne (eq_top_iff.mpr fun x _ ↦ ?_)
    have hmap : x ∈ (Submodule.span ℤ (negativeE₈PairLattice.vectorsOfNorm (-2))).map
        e.carrierEquiv.toLinearMap :=
      ⟨e.carrierEquiv.symm x, htop ▸ Submodule.mem_top, e.carrierEquiv.apply_symm_apply x⟩
    rw [Submodule.map_span] at hmap
    refine (Submodule.span_mono ?_) hmap; rintro _ ⟨y, hy, rfl⟩
    exact (e.carrierEquiv_mem_vectorsOfNorm_iff y (-2)).mpr hy⟩

end PaperLib.AlgebraicGeometry
