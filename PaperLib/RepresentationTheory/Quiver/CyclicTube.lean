module

public import PaperLib.RepresentationTheory.Quiver.PerpendicularCategory.Wide
public import PaperLib.RepresentationTheory.Quiver.StandardResolution
public import Mathlib.Data.ZMod.Basic
public import TauCeti.CategoryTheory.Linear.FullSubcategory
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.FullSubcategory
public import TauCeti.RepresentationTheory.Quiver.Representation.KrullSchmidt

import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Oriented Cyclic Quivers, Nilpotent Tube Categories, and Uniserial Hom/Ext¹ Formulas

This module constructs the rank-`r` tube category `TubeCat k r` ($r \ge 1$) of finite-dimensional
nilpotent representations of the cyclic quiver on $\mathbb{Z}/r\mathbb{Z}$ over an arbitrary
field $k$, together with its uniserial objects $M_a^b$, canonical inclusions/quotients, and exact
$\mathrm{Hom}$ and $\mathrm{Ext}^1$ dimension and Auslander--Reiten duality formulas:

1. **Oriented cyclic quiver (`CyclicQuiver r`)**: vertices $\mathbb{Z}/r\mathbb{Z}$ with arrows
   $u \to u - 1$, unique directed paths `cyclicPathOfLength` and `cyclicIntPath` determined by
   length, and path splitting `cyclicPath_split`.
2. **Tube category (`TubeCat k r`)**: the wide Serre subcategory `isTubeNilpotent k r` of
   finite-dimensional nilpotent representations of `CyclicQuiver r`, forming an essentially
   small, $\mathrm{Hom}$-finite, $k$-linear abelian Krull--Schmidt category (`instHasExtTubeCat`,
   `instFiniteDimensionalHomTubeCat`, `instIsKrullSchmidtTubeCat`).
3. **Uniserial objects (`tubeIndec k r a b`)**: explicit uniserial representations $M_a^b$ supported
   on integers $a \le m \le b$, shift periodicity $M_{a+qr}^{b+qr} \cong M_a^b$, canonical morphisms
   `tubeMono` ($M_a^c \hookrightarrow M_a^b$) and `tubeEpi` ($M_a^b \twoheadrightarrow M_c^b$),
   and short exact sequences `shortExact_tubeUniserial`.
4. **$\mathrm{Hom}$ and $\mathrm{Ext}^1$ formulas**: exact dimension formulas
   `finrank_hom_tubeIndec` and `finrank_extSpace_tubeIndec`, vanishing criterion
   `subsingleton_hom_tubeIndec_iff`, and Auslander--Reiten dimension duality
   `finrank_extSpace_eq_finrank_hom_tau`.

## Main declarations

* `RepresentationTheory.Quiver.CyclicQuiver`, `RepresentationTheory.Quiver.cyclicVertex`,
  `RepresentationTheory.Quiver.cyclicIntPath`, `RepresentationTheory.Quiver.cyclicPath_split`.
* `RepresentationTheory.Quiver.isTubeNilpotent`, `RepresentationTheory.Quiver.TubeCat`,
  `RepresentationTheory.Quiver.instIsWideIsTubeNilpotent`,
  `RepresentationTheory.Quiver.instIsKrullSchmidtTubeCat`.
* `RepresentationTheory.Quiver.tubeIndecRep`, `RepresentationTheory.Quiver.tubeIndec`,
  `RepresentationTheory.Quiver.tubeIndecIsoAddMul`, `RepresentationTheory.Quiver.tubeIndecIsoShift`,
  `RepresentationTheory.Quiver.tubeIndecHomLinearEquiv`, `RepresentationTheory.Quiver.tubeMono`,
  `RepresentationTheory.Quiver.tubeEpi`, `RepresentationTheory.Quiver.shortExact_tubeUniserial`.
* `RepresentationTheory.Quiver.finrank_hom_tubeIndec`,
  `RepresentationTheory.Quiver.subsingleton_hom_tubeIndec_iff`,
  `RepresentationTheory.Quiver.eulerForm_tubeIndec_left`,
  `RepresentationTheory.Quiver.finrank_extSpace_tubeIndec`,
  `RepresentationTheory.Quiver.finrank_extSpace_eq_finrank_hom_tau`.

## Source correspondence

* C. M. Ringel, *Tame Algebras and Integral Quadratic Forms*, Lecture Notes in Math. **1099**,
  Springer (1984), §3.1.
* D. Simson and A. Skowroński, *Elements of the Representation Theory of Associative Algebras*,
  Vol. 2: *Tubes and Concealed Algebras of Euclidean Type*, LMS Student Texts **71**,
  Cambridge Univ. Press (2007), Ch. X (§X.1–X.2).
-/

public section

namespace RepresentationTheory.Quiver

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.QuiverRep
open PaperLib.RepresentationTheory.Quiver
open scoped BigOperators ZeroObject ModuleCat

universe u

/-! ### 1. The Oriented Cyclic Quiver `CyclicQuiver r` -/

/-- The oriented cyclic quiver on $\mathbb{Z}/r\mathbb{Z}$ with arrows $u \to u - 1$. -/
@[ext] structure CyclicQuiver (r : ℕ) : Type where
  /-- Underlying residue class in `ZMod r`. -/
  val : ZMod r
  deriving DecidableEq

/-- Equivalence between vertices of `CyclicQuiver r` and `ZMod r`. -/
@[expose, simps] def CyclicQuiver.equivZMod (r : ℕ) : CyclicQuiver r ≃ ZMod r where
  toFun u := u.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite vertex type instance on `CyclicQuiver r` when `r ≠ 0`. -/
instance instFintypeCyclicQuiver (r : ℕ) [NeZero r] : Fintype (CyclicQuiver r) :=
  Fintype.ofEquiv (ZMod r) (CyclicQuiver.equivZMod r).symm

/-- `Finite` instance on `CyclicQuiver r` when `r ≠ 0`. -/
instance instFiniteCyclicQuiver (r : ℕ) [NeZero r] : Finite (CyclicQuiver r) := inferInstance

/-- `CyclicQuiver r` has `r` vertices when `r ≠ 0`. -/
@[simp, grind =] theorem card_cyclicQuiver (r : ℕ) [NeZero r] :
    Fintype.card (CyclicQuiver r) = r := by
  rw [Fintype.card_congr (CyclicQuiver.equivZMod r), ZMod.card]

/-- Quiver structure on `CyclicQuiver r` with a unique arrow $u \to v$ iff $v = u - 1$. -/
instance instQuiverCyclicQuiver (r : ℕ) : Quiver.{0} (CyclicQuiver r) where
  Hom u v := PLift (v.val = u.val - 1)

/-- At most one arrow connects any two vertices of `CyclicQuiver r`. -/
instance instSubsingletonCyclicQuiverHom {r : ℕ} (u v : CyclicQuiver r) : Subsingleton (u ⟶ v) :=
  inferInstanceAs (Subsingleton (PLift (v.val = u.val - 1)))

/-- Decidable equality on arrows of `CyclicQuiver r`. -/
instance instDecidableEqCyclicQuiverHom {r : ℕ} (u v : CyclicQuiver r) : DecidableEq (u ⟶ v) :=
  inferInstanceAs (DecidableEq (PLift (v.val = u.val - 1)))

/-- Finite arrow sets between vertices of `CyclicQuiver r`. -/
instance instFintypeCyclicQuiverHom {r : ℕ} (u v : CyclicQuiver r) : Fintype (u ⟶ v) :=
  inferInstanceAs (Fintype (PLift (v.val = u.val - 1)))

/-- `Finite` instance on arrow sets of `CyclicQuiver r`. -/
instance instFiniteCyclicQuiverHom {r : ℕ} (u v : CyclicQuiver r) : Finite (u ⟶ v) :=
  inferInstance

/-- Vertex of `CyclicQuiver r` corresponding to an integer index $m \in \mathbb{Z}$. -/
@[expose] def cyclicVertex (r : ℕ) (m : ℤ) : CyclicQuiver r := ⟨(m : ZMod r)⟩

/-- Definitional unfolding of `cyclicVertex`. -/
theorem cyclicVertex_def (r : ℕ) (m : ℤ) : cyclicVertex r m = ⟨(m : ZMod r)⟩ := rfl

/-- Underlying residue class of `cyclicVertex r m`. -/
@[simp, grind =] theorem cyclicVertex_val (r : ℕ) (m : ℤ) :
    (cyclicVertex r m).val = (m : ZMod r) :=
  rfl

/-- Equality of cyclic vertices is congruence modulo `r`. -/
theorem cyclicVertex_eq_iff {r : ℕ} (a b : ℤ) :
    cyclicVertex r a = cyclicVertex r b ↔ (r : ℤ) ∣ (b - a) := by
  rw [CyclicQuiver.ext_iff, cyclicVertex_val, cyclicVertex_val,
    ZMod.intCast_eq_intCast_iff_dvd_sub]

/-- Shifting a vertex index by a multiple of `r` preserves `cyclicVertex`. -/
@[simp] theorem cyclicVertex_add_mul_right (r : ℕ) (m q : ℤ) :
    cyclicVertex r (m + q * r) = cyclicVertex r m := by ext; simp

/-- Shifting a vertex index by `r` preserves `cyclicVertex`. -/
@[simp] theorem cyclicVertex_add_natCast (r : ℕ) (m : ℤ) :
    cyclicVertex r (m + r) = cyclicVertex r m := by
  simpa using cyclicVertex_add_mul_right r m 1

/-- The unique outgoing arrow $u \to u - 1$ from $u$ in `CyclicQuiver r`. -/
@[expose] def cyclicStepFrom {r : ℕ} (u : CyclicQuiver r) : u ⟶ ⟨u.val - 1⟩ := ⟨rfl⟩

/-- The unique step arrow from `cyclicVertex r m` to `cyclicVertex r (m - 1)`. -/
@[expose] def cyclicStep (r : ℕ) (m : ℤ) : cyclicVertex r m ⟶ cyclicVertex r (m - 1) :=
  ⟨by simp [cyclicVertex]⟩

/-- Target residue along any directed path in `CyclicQuiver r`. -/
theorem cyclicPath_target_val {r : ℕ} {u v : CyclicQuiver r} (p : Quiver.Path u v) :
    v.val = u.val - (p.length : ZMod r) := by
  induction p with
  | nil => simp
  | cons q e ih => rw [e.down, ih, Quiver.Path.length_cons]; push_cast; ring

/-- Two directed paths in `CyclicQuiver r` with the same endpoints and the same length are equal. -/
theorem cyclicPath_unique_of_length_eq {r : ℕ} {u v : CyclicQuiver r}
    (p q : Quiver.Path u v) (h : p.length = q.length) : p = q := by
  induction p with
  | nil => cases q with | nil => rfl | cons _ _ => simp at h
  | @cons b c p' e₁ ih =>
    cases q with
    | nil => simp at h
    | @cons b' _ q' e₂ =>
      simp only [Quiver.Path.length_cons, Nat.add_right_cancel_iff] at h
      have hb : b = b' := CyclicQuiver.ext (by
        calc b.val = c.val + 1 := by rw [e₁.down]; ring
          _ = b'.val := by rw [e₂.down]; ring)
      subst hb; rw [ih q' h, Subsingleton.elim e₁ e₂]

/-- The canonical directed path of length `n` from `u` to `v` whenever `v.val = u.val - n`. -/
@[expose] def cyclicPathOfLength {r : ℕ} (u : CyclicQuiver r) :
    ∀ (n : ℕ) (v : CyclicQuiver r), v.val = u.val - (n : ZMod r) → Quiver.Path u v
  | 0, v, hv => (CyclicQuiver.ext (by simpa using hv.symm) : u = v) ▸ Quiver.Path.nil
  | n + 1, v, hv =>
    (cyclicPathOfLength u n ⟨u.val - (n : ZMod r)⟩ rfl).cons ⟨by rw [hv]; push_cast; ring⟩

/-- Length of `cyclicPathOfLength`. -/
@[simp, grind =] theorem length_cyclicPathOfLength {r : ℕ} (u : CyclicQuiver r) (n : ℕ)
    (v : CyclicQuiver r) (hv : v.val = u.val - (n : ZMod r)) :
    (cyclicPathOfLength u n v hv).length = n := by
  induction n generalizing v with
  | zero =>
    have huv : u = v := CyclicQuiver.ext (by simpa using hv.symm)
    subst huv; rfl
  | succ n ih => simp [cyclicPathOfLength, ih]

/-- Every path `p : Path u v` in `CyclicQuiver r` equals `cyclicPathOfLength u p.length v _`. -/
theorem eq_cyclicPathOfLength {r : ℕ} {u v : CyclicQuiver r} (p : Quiver.Path u v) :
    p = cyclicPathOfLength u p.length v (cyclicPath_target_val p) :=
  cyclicPath_unique_of_length_eq _ _ (length_cyclicPathOfLength u p.length v _).symm

/-- Decomposition of any path of length `m + n` in `CyclicQuiver r` into a prefix of length `m`
followed by a suffix of length `n`. -/
theorem cyclicPath_split {r : ℕ} {u v : CyclicQuiver r} (p : Quiver.Path u v) {m n : ℕ}
    (hmn : p.length = m + n) :
    ∃ (w : CyclicQuiver r) (p₁ : Quiver.Path u w) (p₂ : Quiver.Path w v),
      p₁.length = m ∧ p₂.length = n ∧ p = p₁.comp p₂ := by
  let w : CyclicQuiver r := ⟨u.val - (m : ZMod r)⟩
  have hv : v.val = w.val - (n : ZMod r) := by rw [cyclicPath_target_val p, hmn]; push_cast; ring
  refine ⟨w, cyclicPathOfLength u m w rfl, cyclicPathOfLength w n v hv,
    length_cyclicPathOfLength u m w rfl, length_cyclicPathOfLength w n v hv, ?_⟩
  apply cyclicPath_unique_of_length_eq
  rw [Quiver.Path.length_comp, length_cyclicPathOfLength, length_cyclicPathOfLength, hmn]

/-- Canonical directed path from `cyclicVertex r b` to `cyclicVertex r a` for `a ≤ b`. -/
@[expose] def cyclicIntPath (r : ℕ) {a b : ℤ} (hab : a ≤ b) :
    Quiver.Path (cyclicVertex r b) (cyclicVertex r a) :=
  cyclicPathOfLength (cyclicVertex r b) (b - a).toNat (cyclicVertex r a) (by
    have hba : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
    calc (cyclicVertex r a).val = (a : ZMod r) := rfl
      _ = (b : ZMod r) - ((b - a : ℤ) : ZMod r) := by push_cast; ring
      _ = (cyclicVertex r b).val - ((b - a).toNat : ZMod r) := by rw [← hba]; simp [cyclicVertex])

/-- Definitional unfolding of `cyclicIntPath`. -/
theorem cyclicIntPath_def (r : ℕ) {a b : ℤ} (hab : a ≤ b) :
    cyclicIntPath r hab =
      cyclicPathOfLength (cyclicVertex r b) (b - a).toNat (cyclicVertex r a) (by
        have hba : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
        calc (cyclicVertex r a).val = (a : ZMod r) := rfl
          _ = (b : ZMod r) - ((b - a : ℤ) : ZMod r) := by push_cast; ring
          _ = (cyclicVertex r b).val - ((b - a).toNat : ZMod r) := by
            rw [← hba]; simp [cyclicVertex]) := rfl

/-- Length of `cyclicIntPath`. -/
@[simp, grind =] theorem length_cyclicIntPath (r : ℕ) {a b : ℤ} (hab : a ≤ b) :
    (cyclicIntPath r hab).length = (b - a).toNat := length_cyclicPathOfLength _ _ _ _

/-- The zero-length `cyclicIntPath` from `cyclicVertex r a` to itself is `Path.nil`. -/
@[simp] theorem cyclicIntPath_refl (r : ℕ) (a : ℤ) :
    cyclicIntPath r (le_refl a) = Quiver.Path.nil := by
  apply cyclicPath_unique_of_length_eq; simp

/-- Composition of consecutive `cyclicIntPath` paths. -/
theorem cyclicIntPath_comp (r : ℕ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    (cyclicIntPath r hbc).comp (cyclicIntPath r hab) = cyclicIntPath r (hab.trans hbc) := by
  apply cyclicPath_unique_of_length_eq
  rw [Quiver.Path.length_comp, length_cyclicIntPath, length_cyclicIntPath, length_cyclicIntPath]
  omega

/-! ### 2. Nilpotent Representations and the Abelian Category `TubeCat k r` -/

section TubeCategory

variable (k : Type u) [Field k] (r : ℕ)

/-- Object property of finite-dimensional nilpotent representations of `CyclicQuiver r`:
pointwise finite-dimensionality together with a uniform bound `N` killing all paths of length
at least `N`. -/
@[expose] def isTubeNilpotent : ObjectProperty (QuiverRep.{u, 0, 0, u} k (CyclicQuiver r)) :=
  fun M ↦ IsFinDim k (CyclicQuiver r) M ∧
    ∃ N : ℕ, ∀ {u v : CyclicQuiver r} (p : Quiver.Path u v), N ≤ p.length → M.map p = 0

/-- Definitional unfolding of `isTubeNilpotent`. -/
theorem isTubeNilpotent_def (M : QuiverRep.{u, 0, 0, u} k (CyclicQuiver r)) :
    isTubeNilpotent k r M = (IsFinDim k (CyclicQuiver r) M ∧
      ∃ N : ℕ, ∀ {u v : CyclicQuiver r} (p : Quiver.Path u v), N ≤ p.length → M.map p = 0) :=
  rfl

/-- Membership characterization for `isTubeNilpotent`. -/
@[simp, grind =] theorem mem_isTubeNilpotent_iff (M : QuiverRep.{u, 0, 0, u} k (CyclicQuiver r)) :
    isTubeNilpotent k r M ↔ IsFinDim k (CyclicQuiver r) M ∧
      ∃ N : ℕ, ∀ {u v : CyclicQuiver r} (p : Quiver.Path u v), N ≤ p.length → M.map p = 0 :=
  Iff.rfl

/-- Every nilpotent finite-dimensional representation lies in `fdRep`. -/
theorem isTubeNilpotent_le_fdRep :
    isTubeNilpotent k r ≤ fdRep.{u, 0, 0, u} k (CyclicQuiver r) :=
  fun _ hM ↦ (mem_fdRep_iff _).mpr hM.1

/-- The zero representation of `CyclicQuiver r` is finite-dimensional and nilpotent. -/
theorem isTubeNilpotent_zero :
    isTubeNilpotent k r (0 : QuiverRep.{u, 0, 0, u} k (CyclicQuiver r)) :=
  ⟨(mem_fdRep_iff _).mp (fdRep k (CyclicQuiver r)).prop_zero, 0,
    fun _ _ ↦ (Functor.zero_obj _).eq_of_src _ _⟩

/-- `isTubeNilpotent k r` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsTubeNilpotent :
    (isTubeNilpotent k r).IsClosedUnderIsomorphisms where
  of_iso {M _} e hM := by
    obtain ⟨hfd, N, hN⟩ := hM; refine ⟨hfd.of_iso e, N, fun {u v} p hp ↦ ?_⟩
    let u' : Paths (CyclicQuiver r) := u; let v' : Paths (CyclicQuiver r) := v
    let p' : u' ⟶ v' := p; have hcomm := e.inv.naturality p'
    have hNp : M.map p' = 0 := hN p hp; rw [hNp, Limits.comp_zero] at hcomm
    exact (cancel_mono (e.inv.app v')).mp (hcomm.trans Limits.zero_comp.symm)

/-- `isTubeNilpotent k r` is closed under subobjects. -/
instance instIsClosedUnderSubobjectsIsTubeNilpotent :
    (isTubeNilpotent k r).IsClosedUnderSubobjects where
  prop_of_mono {_ M} f _ hM := by
    obtain ⟨hfd, N, hN⟩ := hM; refine ⟨hfd.of_mono f, N, fun {u v} p hp ↦ ?_⟩
    let u' : Paths (CyclicQuiver r) := u; let v' : Paths (CyclicQuiver r) := v
    let p' : u' ⟶ v' := p; have hcomm := f.naturality p'
    have hNp : M.map p' = 0 := hN p hp; rw [hNp, Limits.comp_zero] at hcomm
    exact (cancel_mono (f.app v')).mp (hcomm.trans Limits.zero_comp.symm)

/-- `isTubeNilpotent k r` is closed under quotients. -/
instance instIsClosedUnderQuotientsIsTubeNilpotent :
    (isTubeNilpotent k r).IsClosedUnderQuotients where
  prop_of_epi {M _} g _ hM := by
    obtain ⟨hfd, N, hN⟩ := hM; refine ⟨hfd.of_epi g, N, fun {u v} p hp ↦ ?_⟩
    let u' : Paths (CyclicQuiver r) := u; let v' : Paths (CyclicQuiver r) := v
    let p' : u' ⟶ v' := p; have hcomm := (g.naturality p').symm
    have hNp : M.map p' = 0 := hN p hp; rw [hNp, Limits.zero_comp] at hcomm
    exact (cancel_epi (g.app u')).mp (hcomm.trans Limits.comp_zero.symm)

/-- `isTubeNilpotent k r` is closed under kernels. -/
instance instIsClosedUnderKernelsIsTubeNilpotent :
    (isTubeNilpotent k r).IsClosedUnderKernels := inferInstance

/-- `isTubeNilpotent k r` is closed under cokernels. -/
instance instIsClosedUnderCokernelsIsTubeNilpotent :
    (isTubeNilpotent k r).IsClosedUnderCokernels := inferInstance

/-- `isTubeNilpotent k r` is closed under extensions, hence forms a Serre subcategory. -/
instance instIsClosedUnderExtensionsIsTubeNilpotent :
    (isTubeNilpotent k r).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    obtain ⟨hfd₁, N₁, hN₁⟩ := h₁; obtain ⟨hfd₃, N₃, hN₃⟩ := h₃
    have hfd₂ : IsFinDim k (CyclicQuiver r) S.X₂ :=
      (mem_fdRep_iff _).mp ((fdRep k (CyclicQuiver r)).prop_X₂_of_shortExact hS
        ((mem_fdRep_iff _).mpr hfd₁) ((mem_fdRep_iff _).mpr hfd₃))
    refine ⟨hfd₂, N₃ + N₁, fun {u v} p hp ↦ ?_⟩
    obtain ⟨w, p₃, p₁, hp₃, hp₁, rfl⟩ :=
      cyclicPath_split p (m := N₃) (n := p.length - N₃) (by omega)
    apply ModuleCat.hom_ext; ext x
    let u' : Paths (CyclicQuiver r) := u; let w' : Paths (CyclicQuiver r) := w
    let v' : Paths (CyclicQuiver r) := v; let p₃' : u' ⟶ w' := p₃; let p₁' : w' ⟶ v' := p₁
    let E_w := (evaluation (Paths (CyclicQuiver r)) (ModuleCat k)).obj w'
    have hex : Function.Exact (S.f.app w').hom (S.g.app w').hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hS.map_of_exact E_w).exact
    have hg0 : (S.g.app w').hom ((S.X₂.map p₃').hom x) = 0 := by
      have hnat := ConcreteCategory.congr_hom (S.g.naturality p₃') x
      have hp₃' : S.X₃.map p₃' = 0 := hN₃ p₃ (by omega)
      change (S.X₂.map p₃' ≫ S.g.app w').hom x = (S.g.app u' ≫ S.X₃.map p₃').hom x at hnat
      rw [hp₃', Limits.comp_zero] at hnat; exact hnat
    obtain ⟨y, hy⟩ := (hex _).mp hg0
    have hcomp : (S.X₂.map (p₃.comp p₁)).hom x = (S.X₂.map p₁').hom ((S.X₂.map p₃').hom x) :=
      ConcreteCategory.congr_hom (S.X₂.map_comp p₃' p₁') x
    rw [hcomp, ← hy]
    have hnat₁ := ConcreteCategory.congr_hom (S.f.naturality p₁') y
    have hN₁' : S.X₁.map p₁' = 0 := hN₁ p₁ (by
      have hlen := Quiver.Path.length_comp p₃ p₁; omega)
    change (S.X₁.map p₁' ≫ S.f.app v').hom y = (S.f.app w' ≫ S.X₂.map p₁').hom y at hnat₁
    rw [hN₁', Limits.zero_comp] at hnat₁; exact hnat₁.symm

/-- `isTubeNilpotent k r` is a wide abelian subcategory of `QuiverRep k (CyclicQuiver r)`. -/
instance instIsWideIsTubeNilpotent : IsWide (isTubeNilpotent k r) :=
  IsWide.mk' (isTubeNilpotent k r) (isTubeNilpotent_zero k r)

/-- The **tube category** $\mathbb{T}_r$ of rank $r \ge 1$ over $k$, realized as the full
subcategory of finite-dimensional nilpotent representations of `CyclicQuiver r`. -/
abbrev TubeCat : Type (u + 1) := (isTubeNilpotent k r).FullSubcategory

/-- Canonical `HasExt.{u + 1}` instance on `TubeCat k r` via `HasExt.standard`. -/
instance instHasExtTubeCat : HasExt.{u + 1} (TubeCat k r) := HasExt.standard (TubeCat k r)

section NeZero

variable [NeZero r]

/-- `TubeCat k r` is essentially `u`-small. -/
instance instEssentiallySmallTubeCat : EssentiallySmall.{u} (TubeCat k r) :=
  essentiallySmall_of_fully_faithful
    (ObjectProperty.ιOfLE (P := isTubeNilpotent k r)
      (P' := IsFinDim.{u, 0, 0, u} k (CyclicQuiver r)) fun _ hM ↦ hM.1)

/-- `TubeCat k r` is Hom-finite over `k`. -/
instance instFiniteDimensionalHomTubeCat (X Y : TubeCat k r) :
    FiniteDimensional k (X ⟶ Y) := by
  have hfd := finiteDimensional_hom X.property.1 Y.property.1
  exact (InducedCategory.homLinearEquiv (R := k) (X := X) (Y := Y)).symm.finiteDimensional

/-- `TubeCat k r` is a Krull--Schmidt category: every object is a finite biproduct of
indecomposable objects with local endomorphism rings. -/
instance instIsKrullSchmidtTubeCat : IsKrullSchmidt (TubeCat k r) :=
  ObjectProperty.isKrullSchmidt_fullSubcategory_of_exists_iso_biproduct
    (isTubeNilpotent k r) fun M hM ↦ by
      obtain ⟨n, P, hP, _, ⟨e⟩⟩ := exists_indecomposable_iso_biproduct M hM.1
      have hbip : isTubeNilpotent k r (⨁ P) := (isTubeNilpotent k r).prop_of_iso e hM
      refine ⟨n, P, fun i ↦ ?_, ⟨e⟩⟩
      have hPi : isTubeNilpotent k r (P i) :=
        (isTubeNilpotent k r).prop_of_mono (biproduct.ι P i) hbip
      have hfd := finiteDimensional_hom hPi.1 hPi.1
      exact isLocalRing_end_of_indecomposable (R := k) (hP i)

end NeZero

end TubeCategory

/-! ### 3. Uniserial Representations `tubeIndec` and Hom/Ext¹ Dimension Formulas -/

section UniserialIndecomposables

/-- Integer indices in `[a, b]` lying over vertex `v : CyclicQuiver r`. -/
@[expose] def tubeSupport (r : ℕ) (a b : ℤ) (v : CyclicQuiver r) : Finset ℤ :=
  (Finset.Icc a b).filter (fun m ↦ cyclicVertex r m = v)

/-- Definitional unfolding of `tubeSupport`. -/
theorem tubeSupport_def (r : ℕ) (a b : ℤ) (v : CyclicQuiver r) :
    tubeSupport r a b v = (Finset.Icc a b).filter (fun m ↦ cyclicVertex r m = v) := rfl

/-- Membership characterization for `tubeSupport`. -/
@[simp, grind =] theorem mem_tubeSupport_iff {r : ℕ} {a b m : ℤ} {v : CyclicQuiver r} :
    m ∈ tubeSupport r a b v ↔ (a ≤ m ∧ m ≤ b) ∧ cyclicVertex r m = v := by
  rw [tubeSupport, Finset.mem_filter, Finset.mem_Icc]

/-- Vertex vector space of $M_a^b$ at $v$, realized as functions on `tubeSupport r a b v`. -/
abbrev tubeSpace (k : Type u) (r : ℕ) (a b : ℤ) (v : CyclicQuiver r) : Type u :=
  ↥(tubeSupport r a b v) → k

/-- Transition map of $M_a^b$ along an arrow $e : u \to v$ ($v = u - 1$): shifts $m + 1 \mapsto m$
inside $[a, b]$ and kills $m = a$. -/
@[expose] def tubeArrowMap (k : Type u) [Field k] (r : ℕ) (a b : ℤ) {u v : CyclicQuiver r}
    (e : u ⟶ v) : tubeSpace k r a b u →ₗ[k] tubeSpace k r a b v where
  toFun x m :=
    if hmb : m.1 + 1 ≤ b then
      x ⟨m.1 + 1, mem_tubeSupport_iff.mpr ⟨⟨by
        have hma := (mem_tubeSupport_iff.mp m.2).1.1; omega, hmb⟩, by
        have hmv : (m.1 : ZMod r) = v.val :=
          congrArg CyclicQuiver.val (mem_tubeSupport_iff.mp m.2).2
        ext; simp only [cyclicVertex_val]; push_cast; rw [hmv, e.down]; ring⟩⟩
    else 0
  map_add' x y := by ext m; dsimp; split_ifs <;> simp
  map_smul' c x := by ext m; dsimp; split_ifs <;> simp

/-- Pointwise evaluation of `tubeArrowMap`. -/
@[simp] theorem tubeArrowMap_apply (k : Type u) [Field k] (r : ℕ) (a b : ℤ)
    {u v : CyclicQuiver r} (e : u ⟶ v) (x : tubeSpace k r a b u)
    (m : ↥(tubeSupport r a b v)) :
    tubeArrowMap k r a b e x m =
      if hmb : m.1 + 1 ≤ b then
        x ⟨m.1 + 1, mem_tubeSupport_iff.mpr ⟨⟨by
          have hma := (mem_tubeSupport_iff.mp m.2).1.1; omega, hmb⟩, by
          have hmv : (m.1 : ZMod r) = v.val :=
            congrArg CyclicQuiver.val (mem_tubeSupport_iff.mp m.2).2
          ext; simp only [cyclicVertex_val]; push_cast; rw [hmv, e.down]; ring⟩⟩
      else 0 := rfl

/-- Ambient quiver representation $M_a^b$ (`tubeIndecRep k r a b`) of `CyclicQuiver r`. -/
@[expose] noncomputable def tubeIndecRep (k : Type u) [Field k] (r : ℕ) (a b : ℤ) :
    QuiverRep.{u, 0, 0, u} k (CyclicQuiver r) :=
  Paths.lift
    { obj := fun v ↦ ModuleCat.of k (tubeSpace k r a b v)
      map := fun e ↦ ModuleCat.ofHom (tubeArrowMap k r a b e) }

/-- Vertex space of `tubeIndecRep k r a b` at `v`. -/
@[simp] theorem tubeIndecRep_obj (k : Type u) [Field k] (r : ℕ) (a b : ℤ)
    (v : Paths (CyclicQuiver r)) :
    ((tubeIndecRep k r a b).obj v : Type u) = tubeSpace k r a b v :=
  rfl

/-- Closed-form action of any directed path `p : Path u v` on `tubeIndecRep k r a b`. -/
theorem tubeIndecRep_map_apply {k : Type u} [Field k] {r : ℕ} {a b : ℤ}
    {u v : CyclicQuiver r} (p : Quiver.Path u v) (x : tubeSpace k r a b u)
    (m : ↥(tubeSupport r a b v)) :
    (((tubeIndecRep k r a b).map p).hom x) m =
      if h : m.1 + (p.length : ℤ) ≤ b then
        x ⟨m.1 + p.length, mem_tubeSupport_iff.mpr ⟨⟨by
          have hma := (mem_tubeSupport_iff.mp m.2).1.1; omega, h⟩, by
          have hmv : (m.1 : ZMod r) = v.val :=
            congrArg CyclicQuiver.val (mem_tubeSupport_iff.mp m.2).2
          ext; simp only [cyclicVertex_val]; push_cast
          rw [hmv, cyclicPath_target_val p]; ring⟩⟩
      else 0 := by
  induction p with
  | nil =>
    have hm := (mem_tubeSupport_iff.mp m.2).1.2
    have hlen : (Quiver.Path.nil : Quiver.Path u u).length = 0 := rfl
    change x m = _; split_ifs with h
    · congr 1; ext; simp [hlen]
    · exact absurd (by simpa [hlen] using hm) h
  | @cons w z q e ih =>
    have hcomp : ((tubeIndecRep k r a b).map (q.cons e)).hom x =
        tubeArrowMap k r a b e (((tubeIndecRep k r a b).map q).hom x) := rfl
    rw [hcomp]; dsimp only [tubeArrowMap, LinearMap.coe_mk, AddHom.coe_mk]
    have hlen : (q.cons e).length = q.length + 1 := rfl
    split_ifs with h1 h2
    · rw [ih]; split_ifs with h3
      · congr 1; ext; dsimp; omega
      · dsimp at h3; omega
    · rw [ih]; split_ifs with h3
      · dsimp at h3; omega
      · rfl
    · omega
    · rfl

/-- `tubeIndecRep k r a b` is finite-dimensional and nilpotent. -/
theorem isTubeNilpotent_tubeIndecRep (k : Type u) [Field k] (r : ℕ) (a b : ℤ) :
    isTubeNilpotent k r (tubeIndecRep k r a b) := by
  refine ⟨isFinDim_iff.mpr fun v ↦ ?_, (b - a + 1).toNat, fun {u v} p hp ↦ ?_⟩
  · change FiniteDimensional k (tubeSpace k r a b v); infer_instance
  · apply ModuleCat.hom_ext; ext (x : tubeSpace k r a b u); funext m
    change (((tubeIndecRep k r a b).map p).hom x) m = 0
    have hma := (mem_tubeSupport_iff.mp m.2).1.1
    rw [tubeIndecRep_map_apply p x m]; split_ifs with h
    · exfalso; omega
    · rfl

/-- The uniserial representation $M_a^b$ (`tubeIndec k r a b`) inside `TubeCat k r` (zero when
`b < a`). -/
@[expose] noncomputable def tubeIndec (k : Type u) [Field k] (r : ℕ) (a b : ℤ) : TubeCat k r :=
  ⟨tubeIndecRep k r a b, isTubeNilpotent_tubeIndecRep k r a b⟩

/-- Definitional unfolding of `tubeIndec`. -/
theorem tubeIndec_def (k : Type u) [Field k] (r : ℕ) (a b : ℤ) :
    tubeIndec k r a b = ⟨tubeIndecRep k r a b, isTubeNilpotent_tubeIndecRep k r a b⟩ := rfl

/-- Underlying representation of `tubeIndec k r a b`. -/
@[simp] theorem tubeIndec_obj (k : Type u) [Field k] (r : ℕ) (a b : ℤ) :
    (tubeIndec k r a b).obj = tubeIndecRep k r a b := rfl

/-- Coordinate basis vector $e_m \in (M_a^b)_{m \bmod r}$ for $a \le m \le b$. -/
@[expose] noncomputable def tubeBasis (k : Type u) [Field k] (r : ℕ) (a b : ℤ) {m : ℤ}
    (hm : a ≤ m ∧ m ≤ b) : tubeSpace k r a b (cyclicVertex r m) :=
  let : DecidableEq ↥(tubeSupport r a b (cyclicVertex r m)) := inferInstance
  Pi.single ⟨m, mem_tubeSupport_iff.mpr ⟨hm, rfl⟩⟩ (1 : k)

/-- Pointwise value of the coordinate basis vector `tubeBasis`. -/
theorem tubeBasis_apply {k : Type u} [Field k] {r : ℕ} {a b m : ℤ} (hm : a ≤ m ∧ m ≤ b)
    (n : ↥(tubeSupport r a b (cyclicVertex r m))) :
    tubeBasis k r a b hm n = if n.1 = m then 1 else 0 := by
  classical
  dsimp [tubeBasis]
  by_cases h : n = ⟨m, mem_tubeSupport_iff.mpr ⟨hm, rfl⟩⟩
  · subst h; simp
  · rw [Pi.single_eq_of_ne h]; symm; rw [ite_eq_right_iff]
    exact fun hm' ↦ absurd (Subtype.ext hm') h

/-- `cyclicIntPath r hnm` maps the basis vector $e_m$ to $e_n$ for $a \le n \le m \le b$. -/
theorem tubeIndecRep_map_cyclicIntPath_basis {k : Type u} [Field k] {r : ℕ} {a b n m : ℤ}
    (hn : a ≤ n) (hnm : n ≤ m) (hmb : m ≤ b) :
    ((tubeIndecRep k r a b).map (cyclicIntPath r hnm)).hom
        (tubeBasis k r a b ⟨hn.trans hnm, hmb⟩) =
      tubeBasis k r a b ⟨hn, hnm.trans hmb⟩ := by
  funext q
  have happ := tubeIndecRep_map_apply (cyclicIntPath r hnm)
    (tubeBasis k r a b ⟨hn.trans hnm, hmb⟩) q (k := k) (r := r) (a := a) (b := b)
  change (((tubeIndecRep k r a b).map (cyclicIntPath r hnm)).hom _) q = _; rw [happ]
  have hlen := length_cyclicIntPath r hnm
  have hmn : ((m - n).toNat : ℤ) = m - n := Int.toNat_of_nonneg (sub_nonneg.mpr hnm)
  split_ifs with hqb
  · rw [tubeBasis_apply, tubeBasis_apply]; dsimp
    by_cases hqn : q.1 = n
    · rw [ite_eq_left_iff.mpr (by intro h; omega),
        ite_eq_left_iff.mpr (by intro h; exact absurd hqn h)]
    · rw [ite_eq_right_iff.mpr (by intro h; omega),
        ite_eq_right_iff.mpr (by intro h; exact absurd h hqn)]
  · rw [tubeBasis_apply, ite_eq_right_iff.mpr (by intro h; omega)]

/-- Total `k`-dimension of `tubeIndec k r a b` is `(b - a + 1).toNat`. -/
theorem sum_finrank_tubeIndec {k : Type u} [Field k] {r : ℕ} [NeZero r] (a b : ℤ) :
    (∑ v : CyclicQuiver r, Module.finrank k ((tubeIndec k r a b).obj.obj v)) =
      (b - a + 1).toNat := by
  have hv : ∀ v : CyclicQuiver r,
      Module.finrank k ((tubeIndec k r a b).obj.obj v) = (tubeSupport r a b v).card :=
    fun v ↦ by
      change Module.finrank k (tubeSpace k r a b v) = _; simp [tubeSpace]
  simp_rw [hv]
  have hpart : (∑ v : CyclicQuiver r, (tubeSupport r a b v).card) = (Finset.Icc a b).card := by
    simpa [tubeSupport] using (Finset.card_eq_sum_card_fiberwise
      (f := fun m : ℤ ↦ cyclicVertex r m) (s := Finset.Icc a b) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [hpart, Int.card_Icc]; omega

/-- `tubeIndec k r a b` is a zero object if and only if `b < a`. -/
@[simp, grind =] theorem isZero_tubeIndec_iff {k : Type u} [Field k] {r : ℕ} [NeZero r]
    (a b : ℤ) :
    IsZero (tubeIndec k r a b) ↔ b < a := by
  constructor
  · intro hz
    have h0 : ∀ v : CyclicQuiver r, IsZero ((tubeIndec k r a b).obj.obj v) := fun v ↦
      (((isTubeNilpotent k r).ι ⋙ (evaluation (Paths (CyclicQuiver r)) (ModuleCat k)).obj
        ((Paths.of (CyclicQuiver r)).obj v)).map_isZero hz)
    have hsum :
        (∑ v : CyclicQuiver r, Module.finrank k ((tubeIndec k r a b).obj.obj v)) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by
        have hsub : Subsingleton ((tubeIndec k r a b).obj.obj v) := ⟨fun x y ↦ by
          have hid : (𝟙 ((tubeIndec k r a b).obj.obj v)) = 0 := (h0 v).eq_of_src _ _
          exact (ConcreteCategory.congr_hom hid x).trans (ConcreteCategory.congr_hom hid y).symm⟩
        exact Module.finrank_zero_of_subsingleton
    rw [sum_finrank_tubeIndec] at hsum; omega
  · intro hba; rw [IsZero.iff_id_eq_zero]
    apply ObjectProperty.hom_ext; apply NatTrans.ext; funext v
    apply ModuleCat.hom_ext; ext (x : tubeSpace k r a b v); funext ⟨m, hm⟩
    have hmem := (mem_tubeSupport_iff.mp hm).1; omega

/-- Shift periodicity isomorphism $M_{a + q r}^{b + q r} \cong M_a^b$ in `TubeCat k r`. -/
@[expose] noncomputable def tubeIndecIsoAddMul {k : Type u} [Field k] (r : ℕ) (a b q : ℤ) :
    tubeIndec k r (a + q * r) (b + q * r) ≅ tubeIndec k r a b := by
  let eSpace (v : CyclicQuiver r) :
      tubeSpace k r (a + q * r) (b + q * r) v ≃ₗ[k] tubeSpace k r a b v :=
    { toFun := fun x m ↦ x ⟨m.1 + q * r, mem_tubeSupport_iff.mpr ⟨⟨by
        have hma := (mem_tubeSupport_iff.mp m.2).1.1; omega, by
        have hmb := (mem_tubeSupport_iff.mp m.2).1.2; omega⟩, by
        rw [cyclicVertex_add_mul_right, (mem_tubeSupport_iff.mp m.2).2]⟩⟩
      invFun := fun y m ↦ y ⟨m.1 - q * r, mem_tubeSupport_iff.mpr ⟨⟨by
        have hma := (mem_tubeSupport_iff.mp m.2).1.1; omega, by
        have hmb := (mem_tubeSupport_iff.mp m.2).1.2; omega⟩, by
        have hm := (mem_tubeSupport_iff.mp m.2).2
        have hsub : m.1 = (m.1 - q * r) + q * r := by ring
        rw [hsub, cyclicVertex_add_mul_right] at hm; exact hm⟩⟩
      left_inv := fun x ↦ by funext m; dsimp; congr 1; ext; dsimp; ring
      right_inv := fun y ↦ by funext m; dsimp; congr 1; ext; dsimp; ring
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine (isTubeNilpotent k r).isoMk (NatIso.ofComponents
    (fun v ↦ (eSpace v).toModuleIso) fun {u v} p ↦ ?_)
  apply ModuleCat.hom_ext; ext (x : tubeSpace k r (a + q * r) (b + q * r) u); funext m
  change eSpace v (((tubeIndecRep k r (a + q * r) (b + q * r)).map p).hom x) m =
    (((tubeIndecRep k r a b).map p).hom (eSpace u x)) m
  dsimp [eSpace]
  let u' : CyclicQuiver r := u; let v' : CyclicQuiver r := v; let p' : Quiver.Path u' v' := p
  have happ1 := tubeIndecRep_map_apply p' x
    ⟨m.1 + q * r, mem_tubeSupport_iff.mpr ⟨⟨by
      have hma := (mem_tubeSupport_iff.mp m.2).1.1; omega, by
      have hmb := (mem_tubeSupport_iff.mp m.2).1.2; omega⟩, by
      rw [cyclicVertex_add_mul_right, (mem_tubeSupport_iff.mp m.2).2]⟩⟩
    (k := k) (r := r) (a := a + q * r) (b := b + q * r)
  have happ2 := tubeIndecRep_map_apply p' (eSpace u x) m (k := k) (r := r) (a := a) (b := b)
  change (((tubeIndecRep k r (a + q * r) (b + q * r)).map p').hom x) _ =
    (((tubeIndecRep k r a b).map p').hom (eSpace u x)) m
  rw [happ1, happ2]; dsimp [eSpace]; split_ifs with h1 h2
  · congr 1; ext; dsimp; ring
  · omega
  · omega
  · rfl

/-- Pointwise formula for the inverse shift isomorphism `tubeIndecIsoAddMul`. -/
theorem tubeIndecIsoAddMul_inv_app_apply {k : Type u} [Field k] (r : ℕ) (a b q : ℤ)
    (v : CyclicQuiver r) (y : tubeSpace k r a b v)
    (m : ↥(tubeSupport r (a + q * r) (b + q * r) v)) :
    (((tubeIndecIsoAddMul (k := k) r a b q).inv.hom.app ((Paths.of _).obj v)).hom y) m =
      y ⟨m.1 - q * r, mem_tubeSupport_iff.mpr ⟨⟨by
        have hma := (mem_tubeSupport_iff.mp m.2).1.1; omega, by
        have hmb := (mem_tubeSupport_iff.mp m.2).1.2; omega⟩, by
        have hm := (mem_tubeSupport_iff.mp m.2).2
        have hsub : m.1 = (m.1 - q * r) + q * r := by ring
        rw [hsub, cyclicVertex_add_mul_right] at hm; exact hm⟩⟩ := rfl

/-- Periodicity isomorphism $M_{a+r}^{b+r} \cong M_a^b$. -/
@[expose] noncomputable def tubeIndecIsoShift {k : Type u} [Field k] (r : ℕ) (a b : ℤ) :
    tubeIndec k r (a + r) (b + r) ≅ tubeIndec k r a b := by
  simpa using tubeIndecIsoAddMul (k := k) r a b 1

private noncomputable def tubeIndecHomPath {r : ℕ} {a b : ℤ} (hab : a ≤ b)
    (v : CyclicQuiver r) (m : ↥(tubeSupport r a b v)) :
    ((Paths.of (CyclicQuiver r)).obj (cyclicVertex r b) ⟶
      (Paths.of (CyclicQuiver r)).obj v) :=
  let _ := hab
  cyclicPathOfLength (cyclicVertex r b) (b - m.1).toNat v (by
    have hm := mem_tubeSupport_iff.mp m.2
    have hmb : ((b - m.1).toNat : ℤ) = b - m.1 := Int.toNat_of_nonneg (sub_nonneg.mpr hm.1.2)
    have hmv : (m.1 : ZMod r) = v.val := congrArg CyclicQuiver.val hm.2
    have hcast : (((b - m.1).toNat : ℕ) : ZMod r) = ((b - m.1 : ℤ) : ZMod r) := by
      rw [← Int.cast_natCast, hmb]
    rw [← hmv, cyclicVertex_val, hcast]; push_cast; ring)

private lemma tubeIndecHom_toFun_mem_ker {k : Type u} [Field k] {r : ℕ} {a b : ℤ} (hab : a ≤ b)
    (M : QuiverRep.{u, 0, 0, u} k (CyclicQuiver r)) (f : tubeIndecRep k r a b ⟶ M) :
    (f.app ((Paths.of _).obj (cyclicVertex r b))).hom (tubeBasis k r a b ⟨hab, le_refl b⟩) ∈
      LinearMap.ker ((M.map (cyclicIntPath r (a := a - 1) (b := b) (by omega))).hom) := by
  let p := cyclicIntPath r (a := a - 1) (b := b) (by omega)
  let ub : Paths (CyclicQuiver r) := (Paths.of _).obj (cyclicVertex r b)
  let ua : Paths (CyclicQuiver r) := (Paths.of _).obj (cyclicVertex r (a - 1))
  let p' : ub ⟶ ua := p
  change ((M.map p').hom ((f.app ub).hom (tubeBasis k r a b ⟨hab, le_refl b⟩))) = 0
  have hnat := ConcreteCategory.congr_hom (f.naturality p') (tubeBasis k r a b ⟨hab, le_refl b⟩)
  have hp0 :
      ((tubeIndecRep k r a b).map p').hom (tubeBasis k r a b ⟨hab, le_refl b⟩) = 0 := by
    funext m
    have happ := tubeIndecRep_map_apply p (tubeBasis k r a b ⟨hab, le_refl b⟩) m
      (k := k) (r := r) (a := a) (b := b)
    change (((tubeIndecRep k r a b).map p).hom _) m = 0; rw [happ]
    have hlen := length_cyclicIntPath r (a := a - 1) (b := b) (by omega)
    have hm := (mem_tubeSupport_iff.mp m.2).1.1
    split_ifs with h
    · exfalso; dsimp [p] at h; omega
    · rfl
  change (f.app ua).hom (((tubeIndecRep k r a b).map p').hom _) =
    (M.map p').hom ((f.app ub).hom _) at hnat
  rw [hp0, map_zero] at hnat; exact hnat.symm

private noncomputable def tubeIndecHomVertex {k : Type u} [Field k] {r : ℕ} {a b : ℤ}
    (hab : a ≤ b) (M : QuiverRep.{u, 0, 0, u} k (CyclicQuiver r))
    (z : M.obj ((Paths.of (CyclicQuiver r)).obj (cyclicVertex r b))) :
    (tubeIndecRep k r a b).HomVertex M := fun v ↦
  { toFun := fun x ↦ ∑ m : ↥(tubeSupport r a b v),
      (x : tubeSpace k r a b v) m • (M.map (tubeIndecHomPath hab v m)).hom z
    map_add' := fun x y ↦ by
      have h : ∀ m : ↥(tubeSupport r a b v),
          ((x + y : vertexSpace k (CyclicQuiver r) (tubeIndecRep k r a b) v) :
            tubeSpace k r a b v) m =
            (x : tubeSpace k r a b v) m + (y : tubeSpace k r a b v) m := fun _ ↦ rfl
      refine (Finset.sum_congr rfl fun m _ ↦ by
        rw [h m, add_smul]; rfl).trans Finset.sum_add_distrib
    map_smul' := fun c x ↦ by
      have h : ∀ m : ↥(tubeSupport r a b v),
          ((c • x : vertexSpace k (CyclicQuiver r) (tubeIndecRep k r a b) v) :
            tubeSpace k r a b v) m = c * (x : tubeSpace k r a b v) m := fun _ ↦ rfl
      refine (Finset.sum_congr rfl fun m _ ↦ by
        rw [h m, mul_smul]; rfl).trans Finset.smul_sum.symm }

private lemma tubeIndecHomVertex_mem_ker {k : Type u} [Field k] {r : ℕ} {a b : ℤ} (hab : a ≤ b)
    (M : QuiverRep.{u, 0, 0, u} k (CyclicQuiver r))
    (z : LinearMap.ker ((M.map (cyclicIntPath r (a := a - 1) (b := b) (by omega))).hom)) :
    tubeIndecHomVertex hab M z.1 ∈ LinearMap.ker (homDifferential (tubeIndecRep k r a b) M) := by
  rw [LinearMap.mem_ker, homDifferential_eq_zero_iff]
  intro u v e; ext (x : tubeSpace k r a b u); classical
  let u' : Paths (CyclicQuiver r) := (Paths.of (CyclicQuiver r)).obj u
  let v' : Paths (CyclicQuiver r) := (Paths.of (CyclicQuiver r)).obj v
  let ep : u' ⟶ v' := e.toPath
  let mapTube : tubeSpace k r a b u →ₗ[k] tubeSpace k r a b v :=
    ((tubeIndecRep k r a b).map ep).hom
  let mapM : M.obj u' →ₗ[k] M.obj v' := (M.map ep).hom
  let fv := tubeIndecHomVertex (k := k) hab M z.1
  have hfv_eval : ∀ (w : CyclicQuiver r) (y : tubeSpace k r a b w),
      (fv w) y = ∑ m : ↥(tubeSupport r a b w), y m • (M.map (tubeIndecHomPath hab w m)).hom z.1 :=
    fun _ _ ↦ rfl
  have hx : x = ∑ n : ↥(tubeSupport r a b u), x n • Pi.single n (1 : k) := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  change mapM (fv u x) = fv v (mapTube x)
  rw [hfv_eval u x, map_sum, hfv_eval v (mapTube x)]
  have hterm : ∀ m : ↥(tubeSupport r a b v),
      (mapTube x) m = ∑ n : ↥(tubeSupport r a b u), x n * (mapTube (Pi.single n 1)) m := by
    intro m; conv_lhs => rw [hx]
    rw [map_sum]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [hterm, Finset.sum_smul, mul_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mapM.map_smul]
  let p_n : Quiver.Path (cyclicVertex r b) u := tubeIndecHomPath hab u n
  have hstep : mapM ((M.map (tubeIndecHomPath hab u n)).hom z.1) =
      (M.map (p_n.cons e : (Paths.of _).obj (cyclicVertex r b) ⟶ v')).hom z.1 :=
    (ConcreteCategory.congr_hom (M.map_comp (tubeIndecHomPath hab u n) ep) z.1).symm
  rw [hstep]
  have hn_bounds := (mem_tubeSupport_iff.mp n.2).1
  have hnu : (n.1 : ZMod r) = u.val := congrArg CyclicQuiver.val (mem_tubeSupport_iff.mp n.2).2
  by_cases hna : a < n.1
  · let m₀ : ↥(tubeSupport r a b v) := ⟨n.1 - 1, mem_tubeSupport_iff.mpr
      ⟨⟨by omega, by omega⟩, by
        ext; simp only [cyclicVertex_val]; push_cast; rw [hnu, e.down]⟩⟩
    rw [Finset.sum_eq_single m₀]
    · have h1' : (mapTube (Pi.single n 1)) m₀ = 1 := by
        change tubeArrowMap k r a b e (Pi.single n 1) m₀ = 1
        dsimp [tubeArrowMap, m₀]; split_ifs with hmb
        · have heq : (⟨n.1 - 1 + 1, mem_tubeSupport_iff.mpr ⟨⟨by omega, hmb⟩, by
              ext; simp only [cyclicVertex_val]; push_cast; rw [hnu]; ring⟩⟩ :
            ↥(tubeSupport r a b u)) = n := by ext; dsimp; omega
          rw [heq, Pi.single_eq_same]
        · omega
      rw [h1', one_smul]
      have hp_eq :
          (p_n.cons e : Quiver.Path (cyclicVertex r b) v) = tubeIndecHomPath hab v m₀ := by
        apply cyclicPath_unique_of_length_eq
        have hcons : (p_n.cons e).length = p_n.length + 1 := rfl
        rw [hcons]; dsimp [p_n, tubeIndecHomPath, m₀]
        rw [length_cyclicPathOfLength, length_cyclicPathOfLength]; omega
      congr 1
      exact congrArg (fun p : (Paths.of _).obj (cyclicVertex r b) ⟶ v' ↦ (M.map p).hom z.1)
        hp_eq
    · intro m _ hm₀
      have h0 : (mapTube (Pi.single n 1)) m = 0 := by
        change tubeArrowMap k r a b e (Pi.single n 1) m = 0
        dsimp [tubeArrowMap]; split_ifs with hmb
        · apply Pi.single_eq_of_ne; intro heq; apply hm₀
          ext; have hval := congrArg Subtype.val heq; dsimp [m₀] at hval ⊢; omega
        · rfl
      rw [h0, zero_smul, smul_zero]
    · simp
  · have hna_eq : n.1 = a := by omega
    have hsum0 : (∑ m : ↥(tubeSupport r a b v),
        x n • (mapTube (Pi.single n 1)) m • (M.map (tubeIndecHomPath hab v m)).hom z.1) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        have hma := (mem_tubeSupport_iff.mp m.2).1.1
        have h0 : (mapTube (Pi.single n 1)) m = 0 := by
          change tubeArrowMap k r a b e (Pi.single n 1) m = 0
          dsimp [tubeArrowMap]; split_ifs with hmb
          · apply Pi.single_eq_of_ne; intro heq
            have hval := congrArg Subtype.val heq; dsimp at hval; omega
          · rfl
        rw [h0, zero_smul, smul_zero]
    rw [hsum0]
    have huv : v = cyclicVertex r (a - 1) := by
      ext; rw [e.down, ← hnu, hna_eq, cyclicVertex_val]; push_cast; ring
    subst huv
    have hp_eq : p_n.cons e = cyclicIntPath r (a := a - 1) (b := b) (by omega) := by
      apply cyclicPath_unique_of_length_eq
      have hcons : (p_n.cons e).length = p_n.length + 1 := rfl
      rw [hcons]; dsimp [p_n, tubeIndecHomPath]
      rw [length_cyclicPathOfLength, length_cyclicIntPath]; omega
    have hkill : (M.map (p_n.cons e)).hom z.1 = 0 := by
      rw [hp_eq]; exact LinearMap.mem_ker.mp z.2
    change x n • (M.map (p_n.cons e)).hom z.1 = 0; rw [hkill, smul_zero]

private lemma tubeIndecHom_left_inv {k : Type u} [Field k] {r : ℕ} {a b : ℤ} (hab : a ≤ b)
    (M : QuiverRep.{u, 0, 0, u} k (CyclicQuiver r)) (f : tubeIndecRep k r a b ⟶ M) :
    (homEquivKerDifferential (tubeIndecRep k r a b) M).symm
      ⟨tubeIndecHomVertex hab M ((f.app ((Paths.of _).obj (cyclicVertex r b))).hom
          (tubeBasis k r a b ⟨hab, le_refl b⟩)),
        tubeIndecHomVertex_mem_ker hab M ⟨_, tubeIndecHom_toFun_mem_ker hab M f⟩⟩ = f := by
  apply NatTrans.ext; funext (v : CyclicQuiver r); apply ModuleCat.hom_ext
  ext (x : tubeSpace k r a b v); classical
  have hx : x = ∑ m : ↥(tubeSupport r a b v), x m • Pi.single m (1 : k) := by
    ext n; simp [Finset.sum_apply, Pi.single_apply]
  let v' : Paths (CyclicQuiver r) := (Paths.of (CyclicQuiver r)).obj v
  let flin : tubeSpace k r a b v →ₗ[k] M.obj v' := (f.app v').hom
  let g := (homEquivKerDifferential (tubeIndecRep k r a b) M).symm
    ⟨tubeIndecHomVertex hab M ((f.app ((Paths.of _).obj (cyclicVertex r b))).hom
        (tubeBasis k r a b ⟨hab, le_refl b⟩)),
      tubeIndecHomVertex_mem_ker hab M ⟨_, tubeIndecHom_toFun_mem_ker hab M f⟩⟩
  have hlhs : (g.app v').hom x =
      ∑ m : ↥(tubeSupport r a b v), x m • (M.map (tubeIndecHomPath hab v m)).hom
        ((f.app ((Paths.of _).obj (cyclicVertex r b))).hom
          (tubeBasis k r a b ⟨hab, le_refl b⟩)) := by
    change ((homEquivKerDifferential (tubeIndecRep k r a b) M).symm _ |>.app v).hom x = _
    rw [homEquivKerDifferential_symm_apply]; rfl
  change (g.app v').hom x = flin x; rw [hlhs]
  have hflin : flin x = ∑ m : ↥(tubeSupport r a b v), x m • flin (Pi.single m (1 : k)) := by
    conv_lhs => rw [hx]
    exact (map_sum flin _ _).trans (Finset.sum_congr rfl fun m _ ↦ flin.map_smul _ _)
  rw [hflin]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1; have hm := mem_tubeSupport_iff.mp m.2
  have haux : ∀ (w : CyclicQuiver r) (_ : cyclicVertex r m.1 = w)
      (m' : ↥(tubeSupport r a b w)) (_ : m'.1 = m.1),
      (M.map (tubeIndecHomPath hab w m')).hom
          ((f.app ((Paths.of _).obj (cyclicVertex r b))).hom
            (tubeBasis k r a b ⟨hab, le_refl b⟩)) =
        (f.app ((Paths.of _).obj w)).hom (Pi.single m' (1 : k)) := by
    intro w hw m' hm'; subst hw
    have hm'_eq : m' = ⟨m.1, mem_tubeSupport_iff.mpr ⟨hm.1, rfl⟩⟩ := Subtype.ext hm'
    subst hm'_eq
    let ub : Paths (CyclicQuiver r) := (Paths.of _).obj (cyclicVertex r b)
    let um : Paths (CyclicQuiver r) := (Paths.of _).obj (cyclicVertex r m.1)
    let pm : ub ⟶ um := cyclicIntPath r hm.1.2
    have hp_eq : tubeIndecHomPath hab (cyclicVertex r m.1)
        ⟨m.1, mem_tubeSupport_iff.mpr ⟨hm.1, rfl⟩⟩ = pm := by
      apply cyclicPath_unique_of_length_eq; dsimp [tubeIndecHomPath, pm]
      change (cyclicPathOfLength (cyclicVertex r b) (b - m.1).toNat
          (cyclicVertex r m.1) _).length = (cyclicIntPath r hm.1.2).length
      rw [length_cyclicPathOfLength, length_cyclicIntPath]
    have hnat := ConcreteCategory.congr_hom (f.naturality pm) (tubeBasis k r a b ⟨hab, le_refl b⟩)
    have hbasis : ((tubeIndecRep k r a b).map pm).hom (tubeBasis k r a b ⟨hab, le_refl b⟩) =
        Pi.single (⟨m.1, mem_tubeSupport_iff.mpr ⟨hm.1, rfl⟩⟩ :
          ↥(tubeSupport r a b (cyclicVertex r m.1))) (1 : k) := by
      change ((tubeIndecRep k r a b).map (cyclicIntPath r hm.1.2)).hom _ = _
      rw [tubeIndecRep_map_cyclicIntPath_basis hm.1.1 hm.1.2 (le_refl b)]; funext q
      rw [tubeBasis_apply]
      by_cases hqm : q = ⟨m.1, mem_tubeSupport_iff.mpr ⟨hm.1, rfl⟩⟩
      · subst hqm; simp
      · rw [ite_eq_right_iff.mpr (fun hval ↦ absurd (Subtype.ext hval) hqm),
          Pi.single_eq_of_ne hqm]
    rw [hp_eq]
    change (M.map pm).hom ((f.app ub).hom _) = (f.app um).hom _
    change (f.app um).hom (((tubeIndecRep k r a b).map pm).hom _) =
      (M.map pm).hom ((f.app ub).hom _) at hnat
    exact hnat.symm.trans (congrArg _ hbasis)
  exact haux v hm.2 m rfl

private lemma tubeIndecHom_right_inv {k : Type u} [Field k] {r : ℕ} {a b : ℤ} (hab : a ≤ b)
    (M : QuiverRep.{u, 0, 0, u} k (CyclicQuiver r))
    (z : LinearMap.ker ((M.map (cyclicIntPath r (a := a - 1) (b := b) (by omega))).hom)) :
    (((homEquivKerDifferential (tubeIndecRep k r a b) M).symm
          ⟨tubeIndecHomVertex hab M z.1, tubeIndecHomVertex_mem_ker hab M z⟩).app
        ((Paths.of _).obj (cyclicVertex r b))).hom
      (tubeBasis k r a b ⟨hab, le_refl b⟩) = z.1 := by
  have happ := homEquivKerDifferential_symm_apply (tubeIndecRep k r a b) M
    ⟨tubeIndecHomVertex hab M z.1, tubeIndecHomVertex_mem_ker hab M z⟩ (cyclicVertex r b)
  change ((((homEquivKerDifferential (tubeIndecRep k r a b) M).symm
      ⟨tubeIndecHomVertex hab M z.1, tubeIndecHomVertex_mem_ker hab M z⟩).app
      (cyclicVertex r b))).hom (tubeBasis k r a b ⟨hab, le_refl b⟩) = z.1
  rw [happ]
  change (tubeIndecHomVertex hab M z.1 (cyclicVertex r b))
      (tubeBasis k r a b ⟨hab, le_refl b⟩) = z.1
  dsimp [tubeBasis, tubeIndecHomVertex]; classical
  let bElt : ↥(tubeSupport r a b (cyclicVertex r b)) :=
    ⟨b, mem_tubeSupport_iff.mpr ⟨⟨hab, le_refl b⟩, rfl⟩⟩
  change (∑ m : ↥(tubeSupport r a b (cyclicVertex r b)),
      Pi.single (M := fun _ ↦ k) bElt (1 : k) m •
        (M.map (tubeIndecHomPath hab (cyclicVertex r b) m)).hom z.1) = z.1
  rw [Finset.sum_eq_single bElt]
  · simp only [Pi.single_eq_same, one_smul]
    have hp0 : ∀ (n : ℕ) (hv : (cyclicVertex r b).val = (cyclicVertex r b).val - (n : ZMod r)),
        n = 0 →
        (cyclicPathOfLength (cyclicVertex r b) n (cyclicVertex r b) hv :
          (Paths.of (CyclicQuiver r)).obj (cyclicVertex r b) ⟶
            (Paths.of (CyclicQuiver r)).obj (cyclicVertex r b)) =
          𝟙 ((Paths.of (CyclicQuiver r)).obj (cyclicVertex r b)) := by
      rintro _ hv rfl
      exact cyclicPath_unique_of_length_eq _ Quiver.Path.nil
        (length_cyclicPathOfLength _ 0 _ hv)
    rw [tubeIndecHomPath, hp0 _ _ (by simp [bElt]), CategoryTheory.Functor.map_id]; rfl
  · intro m _ hmb; rw [Pi.single_eq_of_ne hmb, zero_smul]
  · simp

/-- Universal outward `Hom` equivalence for $a \le b$: morphisms $M_a^b \to M$ correspond
$k$-linearly to vectors in $M_{b \bmod r}$ annihilated by the path of length $b - a + 1$. -/
noncomputable def tubeIndecHomLinearEquiv {k : Type u} [Field k] {r : ℕ} {a b : ℤ} (hab : a ≤ b)
    (M : QuiverRep.{u, 0, 0, u} k (CyclicQuiver r)) :
    (tubeIndecRep k r a b ⟶ M) ≃ₗ[k]
      LinearMap.ker ((M.map (cyclicIntPath r (a := a - 1) (b := b) (by omega))).hom) where
  toFun f :=
    ⟨(f.app ((Paths.of _).obj (cyclicVertex r b))).hom (tubeBasis k r a b ⟨hab, le_refl b⟩),
      tubeIndecHom_toFun_mem_ker hab M f⟩
  invFun z := (homEquivKerDifferential (tubeIndecRep k r a b) M).symm
    ⟨tubeIndecHomVertex hab M z.1, tubeIndecHomVertex_mem_ker hab M z⟩
  left_inv f := tubeIndecHom_left_inv hab M f
  right_inv z := Subtype.ext (tubeIndecHom_right_inv hab M z)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Evaluation of `tubeIndecHomLinearEquiv`. -/
@[simp] theorem tubeIndecHomLinearEquiv_apply_val {k : Type u} [Field k] {r : ℕ} {a b : ℤ}
    (hab : a ≤ b) (M : QuiverRep.{u, 0, 0, u} k (CyclicQuiver r))
    (f : tubeIndecRep k r a b ⟶ M) :
    (tubeIndecHomLinearEquiv hab M f).1 =
      (f.app ((Paths.of _).obj (cyclicVertex r b))).hom
        (tubeBasis k r a b ⟨hab, le_refl b⟩) := by
  rfl

/-- Canonical inclusion morphism $M_a^c \hookrightarrow M_a^b$ for $c \le b$. -/
@[expose] noncomputable def tubeMono {k : Type u} [Field k] (r : ℕ) (a c b : ℤ)
    (hcb : c ≤ b) : tubeIndec k r a c ⟶ tubeIndec k r a b :=
  ObjectProperty.homMk
    { app := fun v ↦ ModuleCat.ofHom
        { toFun := fun x m ↦
            if hmc : m.1 ≤ c then
              x ⟨m.1, mem_tubeSupport_iff.mpr ⟨⟨(mem_tubeSupport_iff.mp m.2).1.1, hmc⟩,
                (mem_tubeSupport_iff.mp m.2).2⟩⟩
            else 0
          map_add' := fun x y ↦ by ext m; dsimp; split_ifs <;> simp
          map_smul' := fun s x ↦ by ext m; dsimp; split_ifs <;> simp }
      naturality := fun {u w} p ↦ by
        apply ModuleCat.hom_ext; ext (x : tubeSpace k r a c u); funext m
        let u' : CyclicQuiver r := u; let w' : CyclicQuiver r := w
        let p' : Quiver.Path u' w' := p
        have happ := tubeIndecRep_map_apply p'
          (fun m : ↥(tubeSupport r a b u') ↦ if hmc : m.1 ≤ c then
            x ⟨m.1, mem_tubeSupport_iff.mpr ⟨⟨(mem_tubeSupport_iff.mp m.2).1.1, hmc⟩,
              (mem_tubeSupport_iff.mp m.2).2⟩⟩
          else 0) m (k := k) (r := r) (a := a) (b := b)
        change (if hmc : m.1 ≤ c then
            (((tubeIndecRep k r a c).map p').hom x)
              ⟨m.1, mem_tubeSupport_iff.mpr ⟨⟨(mem_tubeSupport_iff.mp m.2).1.1, hmc⟩,
                (mem_tubeSupport_iff.mp m.2).2⟩⟩
          else 0) =
          (((tubeIndecRep k r a b).map p').hom
            (fun m : ↥(tubeSupport r a b u') ↦ if hmc : m.1 ≤ c then
              x ⟨m.1, mem_tubeSupport_iff.mpr ⟨⟨(mem_tubeSupport_iff.mp m.2).1.1, hmc⟩,
                (mem_tubeSupport_iff.mp m.2).2⟩⟩
            else 0)) m
        rw [happ]; dsimp
        split_ifs with hmc hpb hpc
        · have happ2 := tubeIndecRep_map_apply p' x
            ⟨m.1, mem_tubeSupport_iff.mpr ⟨⟨(mem_tubeSupport_iff.mp m.2).1.1, hmc⟩,
              (mem_tubeSupport_iff.mp m.2).2⟩⟩ (k := k) (r := r) (a := a) (b := c)
          change (((tubeIndecRep k r a c).map p').hom x) _ = _; rw [happ2]
          split_ifs with hpc'
          · rfl
          · exfalso; dsimp at hpc'; omega
        · have happ2 := tubeIndecRep_map_apply p' x
            ⟨m.1, mem_tubeSupport_iff.mpr ⟨⟨(mem_tubeSupport_iff.mp m.2).1.1, hmc⟩,
              (mem_tubeSupport_iff.mp m.2).2⟩⟩ (k := k) (r := r) (a := a) (b := c)
          change (((tubeIndecRep k r a c).map p').hom x) _ = 0; rw [happ2]
          split_ifs with hpc'
          · exfalso; dsimp at hpc'; omega
          · rfl
        · have happ2 := tubeIndecRep_map_apply p' x
            ⟨m.1, mem_tubeSupport_iff.mpr ⟨⟨(mem_tubeSupport_iff.mp m.2).1.1, hmc⟩,
              (mem_tubeSupport_iff.mp m.2).2⟩⟩ (k := k) (r := r) (a := a) (b := c)
          change (((tubeIndecRep k r a c).map p').hom x) _ = 0; rw [happ2]
          split_ifs with hpc'
          · exfalso; dsimp at hpc'; omega
          · rfl
        · exfalso; omega
        · rfl
        · rfl }

/-- Pointwise evaluation of `tubeMono`. -/
theorem tubeMono_app_apply {k : Type u} [Field k] (r : ℕ) (a c b : ℤ)
    (hcb : c ≤ b) (v : CyclicQuiver r) (x : tubeSpace k r a c v)
    (m : ↥(tubeSupport r a b v)) :
    (((tubeMono (k := k) r a c b hcb).hom.app ((Paths.of _).obj v)).hom x) m =
      if hmc : m.1 ≤ c then
        x ⟨m.1, mem_tubeSupport_iff.mpr ⟨⟨(mem_tubeSupport_iff.mp m.2).1.1, hmc⟩,
          (mem_tubeSupport_iff.mp m.2).2⟩⟩
      else 0 := rfl

/-- `tubeMono r a c b hcb` is a monomorphism in `TubeCat k r`. -/
instance instMonoTubeMono {k : Type u} [Field k] (r : ℕ) (a c b : ℤ)
    (hcb : c ≤ b) : Mono (tubeMono (k := k) r a c b hcb) := by
  rw [← (isTubeNilpotent k r).ι.mono_map_iff_mono]
  have hmonoApp : ∀ v, Mono ((tubeMono (k := k) r a c b hcb).hom.app v) := fun v ↦
    (ModuleCat.mono_iff_injective _).mpr fun x y hxy ↦ by
      funext m; have hm := mem_tubeSupport_iff.mp m.2
      have hval := congrFun hxy ⟨m.1, mem_tubeSupport_iff.mpr ⟨⟨hm.1.1, hm.1.2.trans hcb⟩, hm.2⟩⟩
      change (if hmc : m.1 ≤ c then x ⟨m.1, _⟩ else 0) =
        (if hmc : m.1 ≤ c then y ⟨m.1, _⟩ else 0) at hval
      split_ifs at hval with hmc
      · exact hval
      · exfalso; omega
  exact NatTrans.mono_of_mono_app (tubeMono (k := k) r a c b hcb).hom

/-- `tubeMono` at equal endpoints is the identity. -/
@[simp] theorem tubeMono_refl {k : Type u} [Field k] (r : ℕ) (a b : ℤ) :
    tubeMono (k := k) r a b b (le_refl b) = 𝟙 (tubeIndec k r a b) := by
  apply ObjectProperty.hom_ext; apply NatTrans.ext; funext v
  apply ModuleCat.hom_ext; ext (x : tubeSpace k r a b v); funext m
  have hm := (mem_tubeSupport_iff.mp m.2).1.2
  change (if hmc : m.1 ≤ b then x ⟨m.1, _⟩ else 0) = x m
  split_ifs; rfl

/-- Composition of consecutive `tubeMono` inclusions. -/
@[simp] theorem tubeMono_comp {k : Type u} [Field k] (r : ℕ) {a c d b : ℤ}
    (hcd : c ≤ d) (hdb : d ≤ b) :
    tubeMono (k := k) r a c d hcd ≫ tubeMono r a d b hdb =
      tubeMono r a c b (hcd.trans hdb) := by
  apply ObjectProperty.hom_ext; apply NatTrans.ext; funext v
  apply ModuleCat.hom_ext; ext (x : tubeSpace k r a c v); funext m
  change (if hmd : m.1 ≤ d then (if hmc : m.1 ≤ c then x ⟨m.1, _⟩ else 0) else 0) =
    (if hmc : m.1 ≤ c then x ⟨m.1, _⟩ else 0)
  split_ifs <;> first | rfl | (exfalso; omega)

/-- Canonical quotient morphism $M_a^b \twoheadrightarrow M_c^b$ for $a \le c$. -/
@[expose] noncomputable def tubeEpi {k : Type u} [Field k] (r : ℕ) (a c b : ℤ) (hac : a ≤ c) :
    tubeIndec k r a b ⟶ tubeIndec k r c b :=
  ObjectProperty.homMk
    { app := fun v ↦ ModuleCat.ofHom
        { toFun := fun x m ↦
            x ⟨m.1, mem_tubeSupport_iff.mpr ⟨⟨hac.trans (mem_tubeSupport_iff.mp m.2).1.1,
              (mem_tubeSupport_iff.mp m.2).1.2⟩, (mem_tubeSupport_iff.mp m.2).2⟩⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      naturality := fun {u w} p ↦ by
        apply ModuleCat.hom_ext; ext (x : tubeSpace k r a b u); funext m
        let u' : CyclicQuiver r := u; let w' : CyclicQuiver r := w
        let p' : Quiver.Path u' w' := p
        have happ := tubeIndecRep_map_apply p'
          (fun m : ↥(tubeSupport r c b u') ↦ x ⟨m.1, mem_tubeSupport_iff.mpr
            ⟨⟨hac.trans (mem_tubeSupport_iff.mp m.2).1.1, (mem_tubeSupport_iff.mp m.2).1.2⟩,
              (mem_tubeSupport_iff.mp m.2).2⟩⟩) m (k := k) (r := r) (a := c) (b := b)
        have happ2 := tubeIndecRep_map_apply p' x
          ⟨m.1, mem_tubeSupport_iff.mpr ⟨⟨hac.trans (mem_tubeSupport_iff.mp m.2).1.1,
            (mem_tubeSupport_iff.mp m.2).1.2⟩, (mem_tubeSupport_iff.mp m.2).2⟩⟩
          (k := k) (r := r) (a := a) (b := b)
        change (((tubeIndecRep k r a b).map p').hom x) _ =
          (((tubeIndecRep k r c b).map p').hom
            (fun m : ↥(tubeSupport r c b u') ↦ x ⟨m.1, mem_tubeSupport_iff.mpr
              ⟨⟨hac.trans (mem_tubeSupport_iff.mp m.2).1.1, (mem_tubeSupport_iff.mp m.2).1.2⟩,
                (mem_tubeSupport_iff.mp m.2).2⟩⟩)) m
        rw [happ, happ2] }

/-- Pointwise evaluation of `tubeEpi`. -/
theorem tubeEpi_app_apply {k : Type u} [Field k] (r : ℕ) (a c b : ℤ)
    (hac : a ≤ c) (v : CyclicQuiver r) (x : tubeSpace k r a b v)
    (m : ↥(tubeSupport r c b v)) :
    (((tubeEpi (k := k) r a c b hac).hom.app ((Paths.of _).obj v)).hom x) m =
      x ⟨m.1, mem_tubeSupport_iff.mpr ⟨⟨hac.trans (mem_tubeSupport_iff.mp m.2).1.1,
        (mem_tubeSupport_iff.mp m.2).1.2⟩, (mem_tubeSupport_iff.mp m.2).2⟩⟩ := rfl

/-- `tubeEpi r a c b hac` is an epimorphism in `TubeCat k r`. -/
instance instEpiTubeEpi {k : Type u} [Field k] (r : ℕ) (a c b : ℤ) (hac : a ≤ c) :
    Epi (tubeEpi (k := k) r a c b hac) := by
  rw [← (isTubeNilpotent k r).ι.epi_map_iff_epi]
  have hepiApp : ∀ v, Epi ((tubeEpi (k := k) r a c b hac).hom.app v) := fun v ↦
    (ModuleCat.epi_iff_surjective _).mpr fun y ↦ by
      refine ⟨fun m ↦ if hcm : c ≤ m.1 then
          y ⟨m.1, mem_tubeSupport_iff.mpr ⟨⟨hcm, (mem_tubeSupport_iff.mp m.2).1.2⟩,
            (mem_tubeSupport_iff.mp m.2).2⟩⟩ else 0, ?_⟩
      funext m; change (if hcm : c ≤ m.1 then y ⟨m.1, _⟩ else 0) = y m
      split_ifs with hcm
      · rfl
      · exfalso; exact hcm (mem_tubeSupport_iff.mp m.2).1.1
  exact NatTrans.epi_of_epi_app (tubeEpi (k := k) r a c b hac).hom

/-- `tubeEpi` at equal endpoints is the identity. -/
@[simp] theorem tubeEpi_refl {k : Type u} [Field k] (r : ℕ) (a b : ℤ) :
    tubeEpi (k := k) r a a b (le_refl a) = 𝟙 (tubeIndec k r a b) := by
  apply ObjectProperty.hom_ext; apply NatTrans.ext; funext v
  apply ModuleCat.hom_ext; ext (x : tubeSpace k r a b v); funext m; rfl

/-- Composition of consecutive `tubeEpi` projections. -/
@[simp] theorem tubeEpi_comp {k : Type u} [Field k] (r : ℕ) {a c d b : ℤ}
    (hac : a ≤ c) (hcd : c ≤ d) :
    tubeEpi (k := k) r a c b hac ≫ tubeEpi r c d b hcd =
      tubeEpi r a d b (hac.trans hcd) := by
  apply ObjectProperty.hom_ext; apply NatTrans.ext; funext v
  apply ModuleCat.hom_ext; ext (x : tubeSpace k r a b v); funext m; rfl

/-- Uniserial short exact sequence $0 \to M_a^{c-1} \to M_a^b \to M_c^b \to 0$ for
$a \le c - 1 < c \le b$. -/
theorem shortExact_tubeUniserial {k : Type u} [Field k] (r : ℕ) {a c b : ℤ}
    (hac : a ≤ c - 1) (hcb : c ≤ b) :
    (ShortComplex.mk (tubeMono (k := k) r a (c - 1) b (by omega))
      (tubeEpi (k := k) r a c b (by omega)) (by
        apply ObjectProperty.hom_ext; apply NatTrans.ext; funext v
        apply ModuleCat.hom_ext; ext (x : tubeSpace k r a (c - 1) v); funext m
        have hcm := (mem_tubeSupport_iff.mp m.2).1.1
        change (if hmc : m.1 ≤ c - 1 then x ⟨m.1, _⟩ else 0) = 0
        split_ifs with h
        · exfalso; omega
        · rfl)).ShortExact := by
  rw [← ShortExact.shortExact_map_iff (isTubeNilpotent k r).ι]
  let E (v : Paths (CyclicQuiver r)) : QuiverRep.{u, 0, 0, u} k (CyclicQuiver r) ⥤ ModuleCat k :=
    (evaluation (Paths (CyclicQuiver r)) (ModuleCat k)).obj v
  have hrefl : JointlyReflectIsomorphisms E :=
    ⟨fun f _ ↦ by
      have hiso : ∀ v, IsIso (f.app v) := fun v ↦ inferInstanceAs
        (IsIso (((evaluation (Paths (CyclicQuiver r)) (ModuleCat k)).obj v).map f))
      exact NatIso.isIso_of_isIso_app f⟩
  refine (hrefl.shortExact_iff _).mpr fun v ↦ ?_
  have hmono : Mono ((tubeMono (k := k) r a (c - 1) b (by omega)).hom.app v) :=
    inferInstanceAs (Mono (((isTubeNilpotent k r).ι.map
      (tubeMono (k := k) r a (c - 1) b (by omega))).app v))
  have hepi : Epi ((tubeEpi (k := k) r a c b (by omega)).hom.app v) :=
    inferInstanceAs (Epi (((isTubeNilpotent k r).ι.map
      (tubeEpi (k := k) r a c b (by omega))).app v))
  refine { mono_f := hmono, epi_g := hepi, exact := ?_ }
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  intro (z : tubeSpace k r a b v); constructor
  · intro hz
    refine ⟨(fun m ↦ z ⟨m.1, mem_tubeSupport_iff.mpr
      ⟨⟨(mem_tubeSupport_iff.mp m.2).1.1, by
        have h12 := (mem_tubeSupport_iff.mp m.2).1.2; omega⟩,
        (mem_tubeSupport_iff.mp m.2).2⟩⟩ : tubeSpace k r a (c - 1) v), ?_⟩
    funext m; change (if hm : m.1 ≤ c - 1 then z ⟨m.1, _⟩ else 0) = z m
    split_ifs with hm
    · rfl
    · exact (congrFun hz ⟨m.1, mem_tubeSupport_iff.mpr
        ⟨⟨by omega, (mem_tubeSupport_iff.mp m.2).1.2⟩, (mem_tubeSupport_iff.mp m.2).2⟩⟩).symm
  · rintro ⟨(x : tubeSpace k r a (c - 1) v), rfl⟩; funext m
    have hcm := (mem_tubeSupport_iff.mp m.2).1.1
    change (if hmc : m.1 ≤ c - 1 then x ⟨m.1, _⟩ else 0) = 0
    split_ifs with h
    · exfalso; omega
    · rfl

/-- Exact `Hom`-dimension formula from a uniserial object $M_a^b$ ($a \le b$) to $M_c^d$
($c, d \in \mathbb{Z}$). -/
theorem finrank_hom_tubeIndec {k : Type u} [Field k] {r : ℕ} {a b c d : ℤ}
    (hab : a ≤ b) :
    Module.finrank k (tubeIndec k r a b ⟶ tubeIndec k r c d) =
      ((Finset.Icc c (min d (c + (b - a)))).filter
        (fun m ↦ cyclicVertex r m = cyclicVertex r b)).card := by
  let S := (Finset.Icc c (min d (c + (b - a)))).filter
    (fun m ↦ cyclicVertex r m = cyclicVertex r b)
  let p := cyclicIntPath r (a := a - 1) (b := b) (by omega)
  let K := LinearMap.ker (((tubeIndecRep k r c d).map p).hom)
  have e₁ : (tubeIndec k r a b ⟶ tubeIndec k r c d) ≃ₗ[k] K :=
    (InducedCategory.homLinearEquiv (R := k)).trans (tubeIndecHomLinearEquiv hab _)
  let e₂ : K ≃ₗ[k] (↥S → k) :=
    { toFun := fun z m ↦ (z.1 : tubeSpace k r c d (cyclicVertex r b))
        ⟨m.1, mem_tubeSupport_iff.mpr ⟨⟨(Finset.mem_Icc.mp
          (Finset.mem_filter.mp m.2).1).1, le_trans (Finset.mem_Icc.mp
          (Finset.mem_filter.mp m.2).1).2 (min_le_left _ _)⟩,
          (Finset.mem_filter.mp m.2).2⟩⟩
      invFun := fun y ↦ ⟨(fun m ↦ if hm : m.1 ≤ c + (b - a) then
          y ⟨m.1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨(mem_tubeSupport_iff.mp m.2).1.1, le_min (mem_tubeSupport_iff.mp m.2).1.2 hm⟩,
            (mem_tubeSupport_iff.mp m.2).2⟩⟩
        else 0 : tubeSpace k r c d (cyclicVertex r b)), by
        let ub : Paths (CyclicQuiver r) := (Paths.of _).obj (cyclicVertex r b)
        let ua : Paths (CyclicQuiver r) := (Paths.of _).obj (cyclicVertex r (a - 1))
        let p' : ub ⟶ ua := p
        change ((tubeIndecRep k r c d).map p').hom _ = 0; funext q
        have happ := tubeIndecRep_map_apply p
          (fun m : ↥(tubeSupport r c d (cyclicVertex r b)) ↦
            if hm : m.1 ≤ c + (b - a) then
              y ⟨m.1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
                ⟨(mem_tubeSupport_iff.mp m.2).1.1, le_min (mem_tubeSupport_iff.mp m.2).1.2 hm⟩,
                (mem_tubeSupport_iff.mp m.2).2⟩⟩
            else 0) q (k := k) (r := r) (a := c) (b := d)
        change (((tubeIndecRep k r c d).map p).hom _) q = 0; rw [happ]
        have hlen := length_cyclicIntPath r (a := a - 1) (b := b) (by omega)
        split_ifs with hqd hmc
        · exfalso; have hqc := (mem_tubeSupport_iff.mp q.2).1.1; dsimp [p] at hmc; omega
        · rfl
        · rfl⟩
      left_inv := fun z ↦ by
        ext; funext m; dsimp; split_ifs with hmc
        · rfl
        · symm
          have hz0 : ((tubeIndecRep k r c d).map p).hom z.1 = 0 := LinearMap.mem_ker.mp z.2
          let q₀ : ↥(tubeSupport r c d (cyclicVertex r (a - 1))) :=
            ⟨m.1 - (b - a + 1), mem_tubeSupport_iff.mpr ⟨⟨by omega, by
              have hmd := (mem_tubeSupport_iff.mp m.2).1.2; omega⟩, by
              have hmb : (m.1 : ZMod r) = (b : ZMod r) :=
                congrArg CyclicQuiver.val (mem_tubeSupport_iff.mp m.2).2
              ext; simp only [cyclicVertex_val]; push_cast; rw [hmb]; ring⟩⟩
          have hz := congrFun hz0 q₀
          have happ := tubeIndecRep_map_apply p z.1 q₀ (k := k) (r := r) (a := c) (b := d)
          change (((tubeIndecRep k r c d).map p).hom z.1) q₀ = 0 at hz; rw [happ] at hz
          have hlen := length_cyclicIntPath r (a := a - 1) (b := b) (by omega)
          revert hz; split_ifs with hle
          · intro hz; rw [← hz]; refine congrArg z.1 (Subtype.ext ?_); dsimp [q₀, p]; omega
          · exfalso; have hmd := (mem_tubeSupport_iff.mp m.2).1.2
            dsimp [q₀, p] at hle; omega
      right_inv := fun y ↦ by
        funext m; dsimp
        have hm := (Finset.mem_Icc.mp (Finset.mem_filter.mp m.2).1).2
        split_ifs with h
        · rfl
        · exfalso; exact h (le_trans hm (min_le_right _ _))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [(e₁.trans e₂).finrank_eq, Module.finrank_pi]; simp [S]

/-- Vanishing criterion for $\mathrm{Hom}(M_a^b, M_c^d)$ ($a \le b$). -/
theorem subsingleton_hom_tubeIndec_iff {k : Type u} [Field k] {r : ℕ} [NeZero r] {a b c d : ℤ}
    (hab : a ≤ b) :
    Subsingleton (tubeIndec k r a b ⟶ tubeIndec k r c d) ↔
      ∀ m ∈ Finset.Icc c (min d (c + (b - a))), cyclicVertex r m ≠ cyclicVertex r b := by
  rw [← Module.finrank_zero_iff (R := k), finrank_hom_tubeIndec hab, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]

/-- Telescoping identity for the Euler form of `CyclicQuiver r` on $M_a^b$ ($a \le b$). -/
theorem eulerForm_tubeIndec_left {k : Type u} [Field k] {r : ℕ} [NeZero r] {a b : ℤ}
    (hab : a ≤ b) (N : QuiverRep.{u, 0, 0, u} k (CyclicQuiver r)) :
    eulerForm (CyclicQuiver r)
        (fun v ↦ (dimVector (tubeIndecRep k r a b) v : ℤ))
        (fun v ↦ (dimVector N v : ℤ)) =
      (dimVector N (cyclicVertex r b) : ℤ) -
        (dimVector N (cyclicVertex r (a - 1)) : ℤ) := by
  let f : CyclicQuiver r → ℤ := fun v ↦ (dimVector N v : ℤ)
  have hdim : ∀ v : CyclicQuiver r,
      (dimVector (tubeIndecRep k r a b) v : ℤ) = (tubeSupport r a b v).card := fun v ↦ by
    rw [dimVector_apply]; change (Module.finrank k (tubeSpace k r a b v) : ℤ) = _
    simp [tubeSpace]
  rw [eulerForm_eq_sum_card]; simp_rw [hdim]
  have h1 : (∑ v : CyclicQuiver r, ((tubeSupport r a b v).card : ℤ) * f v) =
      ∑ m ∈ Finset.Icc a b, f (cyclicVertex r m) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.Icc a b) (t := Finset.univ) (g := fun m : ℤ ↦ cyclicVertex r m)
      (f := fun m : ℤ ↦ f (cyclicVertex r m)) (fun _ _ ↦ Finset.mem_univ _)
    rw [← hfib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hconst : ∀ m ∈ (Finset.Icc a b).filter (fun m ↦ cyclicVertex r m = v),
        f (cyclicVertex r m) = f v := fun m hm ↦ congrArg f (Finset.mem_filter.mp hm).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; rfl
  have h2 : (∑ u : CyclicQuiver r, ∑ v : CyclicQuiver r,
      (Fintype.card (u ⟶ v) : ℤ) * (((tubeSupport r a b u).card : ℤ) * f v)) =
      ∑ m ∈ Finset.Icc a b, f (cyclicVertex r (m - 1)) := by
    have hstep : ∀ u : CyclicQuiver r,
        (∑ v : CyclicQuiver r,
          (Fintype.card (u ⟶ v) : ℤ) * (((tubeSupport r a b u).card : ℤ) * f v)) =
          ((tubeSupport r a b u).card : ℤ) * f ⟨u.val - 1⟩ := fun u ↦ by
      rw [Finset.sum_eq_single ⟨u.val - 1⟩]
      · rw [Fintype.card_eq_one_iff.mpr ⟨⟨rfl⟩, fun _ ↦ Subsingleton.elim _ _⟩,
          Nat.cast_one, one_mul]
      · intro v _ hvu
        rw [Fintype.card_eq_zero_iff.mpr ⟨fun e ↦ hvu (CyclicQuiver.ext e.down)⟩,
          Nat.cast_zero, zero_mul]
      · simp
    simp_rw [hstep]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.Icc a b) (t := Finset.univ) (g := fun m : ℤ ↦ cyclicVertex r m)
      (f := fun m : ℤ ↦ f (cyclicVertex r (m - 1))) (fun _ _ ↦ Finset.mem_univ _)
    rw [← hfib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hconst : ∀ m ∈ (Finset.Icc a b).filter (fun m ↦ cyclicVertex r m = u),
        f (cyclicVertex r (m - 1)) = f ⟨u.val - 1⟩ := fun m hm ↦ by
      have hmu : (m : ZMod r) = u.val := congrArg CyclicQuiver.val (Finset.mem_filter.mp hm).2
      congr 1; ext; simp [cyclicVertex, hmu]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; rfl
  rw [h1, h2, ← Finset.sum_sub_distrib]
  change ∑ m ∈ Finset.Icc a b, (f (cyclicVertex r m) - f (cyclicVertex r (m - 1))) =
    f (cyclicVertex r b) - f (cyclicVertex r (a - 1))
  clear hdim h1 h2; obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩; clear hab
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit :
        Finset.Icc a (a + ↑(n + 1)) = insert (a + ↑(n + 1)) (Finset.Icc a (a + ↑n)) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    have hsub : a + ↑(n + 1) - 1 = a + (n : ℤ) := by push_cast; ring
    rw [hsub]; abel

/-- Exact `Ext¹`-dimension formula from a uniserial object $M_a^b$ ($a \le b$) to $M_c^d$
($c, d \in \mathbb{Z}$). -/
theorem finrank_extSpace_tubeIndec {k : Type u} [Field k] {r : ℕ} [NeZero r] {a b c d : ℤ}
    (hab : a ≤ b) :
    Module.finrank k (extSpace (tubeIndecRep k r a b) (tubeIndecRep k r c d)) =
      ((Finset.Icc (max c (d - (b - a))) d).filter
        (fun m ↦ cyclicVertex r m = cyclicVertex r (a - 1))).card := by
  have heuler := eulerForm_eq_finrank_hom_sub_finrank_ext
    (isTubeNilpotent_tubeIndecRep k r a b).1 (isTubeNilpotent_tubeIndecRep k r c d).1
  rw [eulerForm_tubeIndec_left hab] at heuler
  have hhom : Module.finrank k (tubeIndecRep k r a b ⟶ tubeIndecRep k r c d) =
      ((Finset.Icc c (min d (c + (b - a)))).filter
        (fun m ↦ cyclicVertex r m = cyclicVertex r b)).card :=
    (InducedCategory.homLinearEquiv (R := k) (X := tubeIndec k r a b)
      (Y := tubeIndec k r c d)).symm.finrank_eq.trans (finrank_hom_tubeIndec hab)
  have hdim_b : dimVector (tubeIndecRep k r c d) (cyclicVertex r b) =
      ((Finset.Icc c d).filter (fun m ↦ cyclicVertex r m = cyclicVertex r b)).card := by
    rw [dimVector_apply]; change Module.finrank k (tubeSpace k r c d (cyclicVertex r b)) = _
    rw [Module.finrank_pi, Fintype.card_coe]; rfl
  have hdim_a : dimVector (tubeIndecRep k r c d) (cyclicVertex r (a - 1)) =
      ((Finset.Icc c d).filter (fun m ↦ cyclicVertex r m = cyclicVertex r (a - 1))).card := by
    rw [dimVector_apply]
    change Module.finrank k (tubeSpace k r c d (cyclicVertex r (a - 1))) = _
    rw [Module.finrank_pi, Fintype.card_coe]; rfl
  rw [hdim_b, hdim_a, hhom] at heuler
  let Sb_all := (Finset.Icc c d).filter (fun m ↦ cyclicVertex r m = cyclicVertex r b)
  let Sb_low := (Finset.Icc c (min d (c + (b - a)))).filter
    (fun m ↦ cyclicVertex r m = cyclicVertex r b)
  let Sb_high := (Finset.Icc (c + (b - a) + 1) d).filter
    (fun m ↦ cyclicVertex r m = cyclicVertex r b)
  have hpart_b : Sb_all.card = Sb_low.card + Sb_high.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext m
      simp only [Sb_all, Sb_low, Sb_high, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨⟨hcm, hmd⟩, hv⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hle : m ≤ c + (b - a)
        · exact Or.inl ⟨⟨hcm, le_min hmd hle⟩, hv⟩
        · exact Or.inr ⟨⟨by omega, hmd⟩, hv⟩
      · rcases h with ⟨⟨hcm, hmin⟩, hv⟩ | ⟨⟨_, hmd⟩, hv⟩
        · exact ⟨⟨hcm, le_trans hmin (min_le_left _ _)⟩, hv⟩
        · exact ⟨⟨by omega, hmd⟩, hv⟩
    · rw [Finset.disjoint_left]; intro m hm1 hm2
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1).1).2
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm2).1).1
      have hmin := le_trans h1 (min_le_right _ _); omega
  let Sa_all := (Finset.Icc c d).filter (fun m ↦ cyclicVertex r m = cyclicVertex r (a - 1))
  let Sa_low := (Finset.Icc c (d - (b - a + 1))).filter
    (fun m ↦ cyclicVertex r m = cyclicVertex r (a - 1))
  let Sa_high := (Finset.Icc (max c (d - (b - a))) d).filter
    (fun m ↦ cyclicVertex r m = cyclicVertex r (a - 1))
  have hpart_a : Sa_all.card = Sa_low.card + Sa_high.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext m
      simp only [Sa_all, Sa_low, Sa_high, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨⟨hcm, hmd⟩, hv⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hle : m ≤ d - (b - a + 1)
        · exact Or.inl ⟨⟨hcm, hle⟩, hv⟩
        · exact Or.inr ⟨⟨max_le hcm (by omega), hmd⟩, hv⟩
      · rcases h with ⟨⟨hcm, _⟩, hv⟩ | ⟨⟨hmax, hmd⟩, hv⟩
        · exact ⟨⟨hcm, by omega⟩, hv⟩
        · exact ⟨⟨le_trans (le_max_left _ _) hmax, hmd⟩, hv⟩
    · rw [Finset.disjoint_left]; intro m hm1 hm2
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1).1).2
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm2).1).1
      have hmax := le_trans (le_max_right _ _) h2; omega
  have hbij : Sb_high.card = Sa_low.card := by
    refine Finset.card_bij (fun m _ ↦ m - (b - a + 1)) ?_ ?_ ?_
    · intro m hm; obtain ⟨hm_icc, hv⟩ := Finset.mem_filter.mp hm
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm_icc
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hmv : (m : ZMod r) = (b : ZMod r) := congrArg CyclicQuiver.val hv
      ext; simp only [cyclicVertex_val]; push_cast; rw [hmv]; ring
    · intro _ _ _ _ heq; omega
    · intro m' hm'; obtain ⟨hm'_icc, hv⟩ := Finset.mem_filter.mp hm'
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm'_icc
      refine ⟨m' + (b - a + 1),
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
      ext; have hmv : (m' : ZMod r) = ((a - 1 : ℤ) : ZMod r) := congrArg CyclicQuiver.val hv
      simp only [cyclicVertex_val]; push_cast at hmv ⊢; rw [hmv]; ring
  change (Sb_all.card : ℤ) - (Sa_all.card : ℤ) = (Sb_low.card : ℤ) - _ at heuler
  change _ = Sa_high.card; omega

/-- Auslander--Reiten duality on uniserials: for $a \le b$ and $c \le d$,
$\dim_k \mathrm{Ext}^1(M_a^b, M_c^d) = \dim_k \mathrm{Hom}(M_c^d, M_{a-1}^{b-1})$. -/
theorem finrank_extSpace_eq_finrank_hom_tau {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d) :
    Module.finrank k (extSpace (tubeIndecRep k r a b) (tubeIndecRep k r c d)) =
      Module.finrank k (tubeIndec k r c d ⟶ tubeIndec k r (a - 1) (b - 1)) := by
  rw [finrank_extSpace_tubeIndec hab, finrank_hom_tubeIndec hcd]
  refine Finset.card_bij (fun m _ ↦ d + (a - 1) - m) ?_ ?_ ?_
  · intro m hm; obtain ⟨hm_icc, hv⟩ := Finset.mem_filter.mp hm
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm_icc
    have hc := le_trans (le_max_left _ _) h1; have hdba := le_trans (le_max_right _ _) h1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_min (by omega) (by omega)⟩, ?_⟩
    ext; have hmv : (m : ZMod r) = ((a - 1 : ℤ) : ZMod r) := congrArg CyclicQuiver.val hv
    simp only [cyclicVertex_val]; push_cast at hmv ⊢; rw [hmv]; ring
  · intro _ _ _ _ heq; omega
  · intro n hn; obtain ⟨hn_icc, hv⟩ := Finset.mem_filter.mp hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn_icc
    have h2a := le_trans h2 (min_le_left _ _); have h2b := le_trans h2 (min_le_right _ _)
    refine ⟨d + (a - 1) - n, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨max_le (by omega) (by omega), by omega⟩, ?_⟩, by omega⟩
    have hnv : (n : ZMod r) = (d : ZMod r) := congrArg CyclicQuiver.val hv
    ext; simp only [cyclicVertex_val]; push_cast; rw [hnv]; ring

end UniserialIndecomposables

end RepresentationTheory.Quiver
