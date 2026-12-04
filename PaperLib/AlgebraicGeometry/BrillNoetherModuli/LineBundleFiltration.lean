module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.ExteriorFiltration
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import TauCeti.AlgebraicGeometry.Modules.Biprod
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

/-!
# Line-Bundle Filtrations and Filtered Koszul Euler Characteristics

This module develops line-bundle filtrations on schemes and their exterior-power Euler
characteristic identities:

1. **Line-bundle filtrations**: `HasLineBundleFiltration`, finite local freeness and rank, and
   closure under isomorphisms, extensions, direct sums, tensor products, arbitrary scheme
   pullbacks, and duals, together with rank-mismatch negative witnesses.
2. **Filtered exterior Euler characteristics and Koszul vanishing**: expressing `χ(G ⊗ ⋀^j E)`
   as a sum over `j`-element subsets of the filtration quotients, and deducing the alternating
   sum vanishing `∑_I (-1)^|I| χ(G ⊗ ⨂_{i ∈ I} L_i) = 0` from a locally split section of `E`.

## Main declarations

* `HasLineBundleFiltration`, `HasLineBundleFiltration.of_iso`, `HasLineBundleFiltration.cast_eq`,
  `HasLineBundleFiltration.singleton`, `HasLineBundleFiltration.isFiniteLocallyFree_and_rank`,
  `HasLineBundleFiltration.isQuasicoherent`, `not_hasLineBundleFiltration_of_rank_ne`,
  `not_hasLineBundleFiltration_invertible_of_ne_one`.
* `HasLineBundleFiltration.extension`, `HasLineBundleFiltration.biprod`,
  `HasLineBundleFiltration.tensorLeft_lineBundle`,
  `HasLineBundleFiltration.tensorRight_lineBundle`, `HasLineBundleFiltration.tensor`,
  `HasLineBundleFiltration.pullback`, `HasLineBundleFiltration.dual`.
* `tensorFinset`, `isInvertible_tensorFinset`,
  `hasFiniteCohom_and_eulerChar_exteriorPower_filtration`,
  `eulerChar_filtration_eq_zero_of_locallySplitSection`.
-/

@[expose] public section

namespace AlgebraicGeometry.BrillNoetherModuli.LineBundleFiltration

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open TopologicalSpace Opposite AlgebraicGeometry Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.BrillNoetherModuli.KoszulComplex
open AlgebraicGeometry.BrillNoetherModuli.ExteriorFiltration
open scoped BigOperators TensorProduct ZeroObject

universe u

noncomputable section

/-! ### Section 3: Line-bundle filtrations and closure properties -/

section LineBundleFiltration

variable {X : Scheme.{u}}

/-- `HasLineBundleFiltration X n E L` states inductively that `E` admits an `n`-step filtration
by quasicoherent submodules whose successive quotients are the invertible sheaves
`L 0, ..., L (n - 1)`. -/
inductive HasLineBundleFiltration (X : Scheme.{u}) :
    ∀ (n : ℕ), X.Modules → (Fin n → InvertibleSheaf X) → Prop
  | zero {E : X.Modules} (hE : IsZero E) (L : Fin 0 → InvertibleSheaf X) :
      HasLineBundleFiltration X 0 E L
  | succ {n : ℕ} {A E : X.Modules} {L : Fin (n + 1) → InvertibleSheaf X}
      (hA : HasLineBundleFiltration X n A (fun i ↦ L i.castSucc))
      (hQ : E.IsQuasicoherent)
      (S : ShortComplex X.Modules) (hS : S.ShortExact)
      (h1 : S.X₁ = A) (h2 : S.X₂ = E) (h3 : S.X₃ = (L (Fin.last n)).obj) :
      HasLineBundleFiltration X (n + 1) E L

/-- Transfer an `n`-step line-bundle filtration along an isomorphism `E ≅ E'` of `𝒪_X`-modules. -/
lemma HasLineBundleFiltration.of_iso {n : ℕ} {E E' : X.Modules} {L : Fin n → InvertibleSheaf X}
    (hE : HasLineBundleFiltration X n E L) (e : E ≅ E') :
    HasLineBundleFiltration X n E' L := by
  cases hE with
  | zero h0 L => exact .zero (h0.of_iso e.symm) L
  | succ hA hQ S hS h1 h2 h3 =>
    subst h1 h2
    have hQ' : E'.IsQuasicoherent :=
      (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e hQ
    let S' : ShortComplex X.Modules :=
      ShortComplex.mk (S.f ≫ e.hom) (e.inv ≫ S.g) (by simp [S.zero])
    let iso : S ≅ S' :=
      ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) (by simp [S']) (by simp [S'])
    exact .succ hA hQ' S' (ShortComplex.shortExact_of_iso iso hS) rfl rfl h3

/-- Reindex a line-bundle filtration along a natural number equality `a = b`. -/
lemma HasLineBundleFiltration.cast_eq {a b : ℕ} (h : a = b) {E : X.Modules}
    {L : Fin a → InvertibleSheaf X} (hE : HasLineBundleFiltration X a E L) :
    HasLineBundleFiltration X b E (fun i ↦ L (Fin.cast h.symm i)) := by
  subst h
  exact hE

/-- Every invertible sheaf `L` admits a `1`-step line-bundle filtration with sole quotient `L`. -/
lemma HasLineBundleFiltration.singleton (L : InvertibleSheaf X) :
    HasLineBundleFiltration X 1 L.obj (fun _ ↦ L) := by
  let Z : X.Modules := 0
  have h0 : IsZero Z := Limits.isZero_zero X.Modules
  let S : ShortComplex X.Modules := ShortComplex.mk (0 : Z ⟶ L.obj) (𝟙 L.obj) (by simp)
  have hmono : Mono S.f := ⟨fun _ _ _ ↦ h0.eq_of_tgt _ _⟩
  have hker : IsLimit (KernelFork.ofι S.f S.zero) :=
    KernelFork.IsLimit.ofι S.f S.zero (fun _ _ ↦ 0)
      (fun t ht ↦ by simpa [S] using ht.symm)
      (fun _ _ _ _ ↦ h0.eq_of_tgt _ _)
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel S hker) hmono inferInstance
  exact .succ (.zero h0 _) inferInstance S hS rfl rfl rfl

/-- Any sheaf admitting an `n`-step line-bundle filtration is finite locally free of constant
rank `n`. -/
lemma HasLineBundleFiltration.isFiniteLocallyFree_and_rank {n : ℕ} {E : X.Modules}
    {L : Fin n → InvertibleSheaf X} (hE : HasLineBundleFiltration X n E L) :
    ∃ hflf : Scheme.Modules.isFiniteLocallyFree X E,
      ∀ x : X, FiniteLocallyFreeSheaf.rank ⟨E, hflf⟩ x = n := by
  induction hE with
  | @zero E h0 _ =>
    have hflf : Scheme.Modules.isFiniteLocallyFree X E :=
      (Scheme.Modules.isFiniteLocallyFree X).prop_of_isZero h0
    refine ⟨hflf, fun x ↦ ?_⟩
    have hF0 : IsZero (FiniteLocallyFreeSheaf.free X PEmpty.{u + 1}).obj := by
      have h1 : IsZero (_root_.SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{u + 1}) := by
        rw [IsZero.iff_id_eq_zero]
        exact Limits.Sigma.hom_ext _ _ fun i ↦ i.elim
      exact h1.of_iso (eqToIso (FiniteLocallyFreeSheaf.free_obj X PEmpty.{u + 1}))
    have hiso : (⟨E, hflf⟩ : FiniteLocallyFreeSheaf X).obj ≅
        (FiniteLocallyFreeSheaf.free X PEmpty.{u + 1}).obj := h0.iso hF0
    rw [congrArg (fun f ↦ f x) (FiniteLocallyFreeSheaf.rank_eq_of_iso hiso),
      FiniteLocallyFreeSheaf.rank_free_apply]
    simp
  | @succ n A E L hA hQ S hS h1 h2 h3 ih =>
    subst h1 h2
    obtain ⟨hA_flf, hA_rank⟩ := ih
    let Aflf : FiniteLocallyFreeSheaf X := ⟨S.X₁, hA_flf⟩
    let Lflf : FiniteLocallyFreeSheaf X :=
      (InvertibleSheaf.toFiniteLocallyFree X).obj (L (Fin.last n))
    have : S.X₂.IsQuasicoherent := hQ
    have hL3 : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃ :=
      h3.symm ▸ (L (Fin.last n)).property
    choose U hU _ _ hsp using exists_affineOpen_splitting hS hL3
    let 𝒰 : X.OpenCover :=
      Scheme.Cover.mkOfCovers X (fun x ↦ (U x : Scheme)) (fun x ↦ (U x).ι)
        (fun x ↦ ⟨x, ⟨x, hU x⟩, rfl⟩) (fun _ ↦ inferInstance)
    let isoLoc (x : X) : (Scheme.Modules.pullback (U x).ι).obj S.X₂ ≅
        (((FiniteLocallyFreeSheaf.pullback (U x).ι).obj Aflf ⊞
          (FiniteLocallyFreeSheaf.pullback (U x).ι).obj Lflf) :
          FiniteLocallyFreeSheaf (U x : Scheme)).obj :=
      let sp := (hsp x).some
      let isoSp : (restrictFunctor (U x).ι).obj S.X₂ ≅
          (restrictFunctor (U x).ι).obj S.X₁ ⊞ (restrictFunctor (U x).ι).obj S.X₃ :=
        { hom := biprod.lift sp.r ((restrictFunctor (U x).ι).map S.g)
          inv := biprod.desc ((restrictFunctor (U x).ι).map S.f) sp.s
          hom_inv_id := by rw [biprod.lift_desc]; exact sp.id
          inv_hom_id := by
            apply biprod.hom_ext' <;> apply biprod.hom_ext
            · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_fst,
                Category.id_comp, biprod.inl_fst]
              exact sp.f_r
            · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd,
                Category.id_comp, biprod.inl_snd, ← Functor.map_comp, S.zero, Functor.map_zero]
            · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst,
                Category.id_comp, biprod.inr_fst]
              exact sp.s_r
            · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd,
                Category.id_comp, biprod.inr_snd]
              exact sp.s_g }
      let AF := (FiniteLocallyFreeSheaf.pullback (U x).ι).obj Aflf
      let LF := (FiniteLocallyFreeSheaf.pullback (U x).ι).obj Lflf
      let isoBip : AF.obj ⊞ LF.obj ≅ (AF ⊞ LF : FiniteLocallyFreeSheaf (U x : Scheme)).obj :=
        { hom := biprod.desc (biprod.inl (X := AF) (Y := LF)).hom
            (biprod.inr (X := AF) (Y := LF)).hom
          inv := biprod.lift (biprod.fst (X := AF) (Y := LF)).hom
            (biprod.snd (X := AF) (Y := LF)).hom
          hom_inv_id := by
            apply biprod.hom_ext' <;> apply biprod.hom_ext
            · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_fst,
                Category.id_comp, biprod.inl_fst]
              exact congrArg (fun f ↦ f.hom) (biprod.inl_fst (X := AF) (Y := LF))
            · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd,
                Category.id_comp, biprod.inl_snd]
              exact congrArg (fun f ↦ f.hom) (biprod.inl_snd (X := AF) (Y := LF))
            · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst,
                Category.id_comp, biprod.inr_fst]
              exact congrArg (fun f ↦ f.hom) (biprod.inr_fst (X := AF) (Y := LF))
            · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd,
                Category.id_comp, biprod.inr_snd]
              exact congrArg (fun f ↦ f.hom) (biprod.inr_snd (X := AF) (Y := LF))
          inv_hom_id := by
            rw [biprod.lift_desc]
            exact (congrArg (fun f ↦ f.hom) (biprod.total (X := AF) (Y := LF))) }
      ((restrictFunctorIsoPullback (U x).ι).app S.X₂).symm ≪≫
        isoSp ≪≫
        biprod.mapIso ((restrictFunctorIsoPullback (U x).ι).app S.X₁)
          ((restrictFunctorIsoPullback (U x).ι).app S.X₃ ≪≫
            (Scheme.Modules.pullback (U x).ι).mapIso (eqToIso h3)) ≪≫
        biprod.mapIso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (U x).ι Aflf).symm)
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (U x).ι Lflf).symm) ≪≫
        isoBip
    have hflf : Scheme.Modules.isFiniteLocallyFree X S.X₂ :=
      (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback 𝒰 S.X₂).mpr fun x ↦
        (Scheme.Modules.isFiniteLocallyFree (U x : Scheme)).prop_of_iso (isoLoc x).symm
          (((FiniteLocallyFreeSheaf.pullback (U x).ι).obj Aflf ⊞
            (FiniteLocallyFreeSheaf.pullback (U x).ι).obj Lflf) :
            FiniteLocallyFreeSheaf (U x : Scheme)).property
    refine ⟨hflf, fun x ↦ ?_⟩
    let Eflf : FiniteLocallyFreeSheaf X := ⟨S.X₂, hflf⟩
    let y : (U x : Scheme) := ⟨x, hU x⟩
    have hy : (U x).ι y = x := rfl
    have hpull : ((FiniteLocallyFreeSheaf.pullback (U x).ι).obj Eflf).obj ≅
        (((FiniteLocallyFreeSheaf.pullback (U x).ι).obj Aflf ⊞
          (FiniteLocallyFreeSheaf.pullback (U x).ι).obj Lflf) :
          FiniteLocallyFreeSheaf (U x : Scheme)).obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (U x).ι Eflf) ≪≫ isoLoc x
    calc FiniteLocallyFreeSheaf.rank Eflf x
        = FiniteLocallyFreeSheaf.rank ((FiniteLocallyFreeSheaf.pullback (U x).ι).obj Eflf) y := by
          rw [FiniteLocallyFreeSheaf.rank_pullback_apply, hy]
      _ = FiniteLocallyFreeSheaf.rank
            (((FiniteLocallyFreeSheaf.pullback (U x).ι).obj Aflf ⊞
              (FiniteLocallyFreeSheaf.pullback (U x).ι).obj Lflf) :
              FiniteLocallyFreeSheaf (U x : Scheme)) y :=
          congrArg (fun f ↦ f y) (FiniteLocallyFreeSheaf.rank_eq_of_iso hpull)
      _ = FiniteLocallyFreeSheaf.rank ((FiniteLocallyFreeSheaf.pullback (U x).ι).obj Aflf) y +
          FiniteLocallyFreeSheaf.rank ((FiniteLocallyFreeSheaf.pullback (U x).ι).obj Lflf) y :=
          FiniteLocallyFreeSheaf.rank_biprod_apply _ _ y
      _ = FiniteLocallyFreeSheaf.rank Aflf x + FiniteLocallyFreeSheaf.rank Lflf x := by
          rw [FiniteLocallyFreeSheaf.rank_pullback_apply,
            FiniteLocallyFreeSheaf.rank_pullback_apply, hy]
      _ = n + 1 := by
          rw [hA_rank x, InvertibleSheaf.rank_toFiniteLocallyFree_apply]

/-- A finite locally free sheaf whose rank at some point `x : X` differs from `n` does not
admit an `n`-step line-bundle filtration. -/
lemma not_hasLineBundleFiltration_of_rank_ne {n : ℕ} (E : FiniteLocallyFreeSheaf X)
    (x : X) (hr : FiniteLocallyFreeSheaf.rank E x ≠ n) (L : Fin n → InvertibleSheaf X) :
    ¬ HasLineBundleFiltration X n E.obj L := by
  intro hE
  obtain ⟨hflf, hrank⟩ := hE.isFiniteLocallyFree_and_rank
  exact hr (hrank x)

/-- On a nonempty scheme `X`, an invertible sheaf does not admit an `n`-step line-bundle
filtration for any `n ≠ 1` (in particular, not a `2`-step filtration). -/
lemma not_hasLineBundleFiltration_invertible_of_ne_one [Nonempty X] (M : InvertibleSheaf X)
    {n : ℕ} (hn : n ≠ 1) (L : Fin n → InvertibleSheaf X) :
    ¬ HasLineBundleFiltration X n M.obj L := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine not_hasLineBundleFiltration_of_rank_ne
    ((InvertibleSheaf.toFiniteLocallyFree X).obj M) x ?_ L
  rw [InvertibleSheaf.rank_toFiniteLocallyFree_apply]
  exact hn.symm

/-- Any `𝒪_X`-module admitting a line-bundle filtration is quasicoherent. -/
lemma HasLineBundleFiltration.isQuasicoherent {n : ℕ} {E : X.Modules}
    {L : Fin n → InvertibleSheaf X} (hE : HasLineBundleFiltration X n E L) :
    E.IsQuasicoherent := by
  obtain ⟨hflf, -⟩ := hE.isFiniteLocallyFree_and_rank
  let F : _root_.SheafOfModules X.ringCatSheaf := E
  have : F.IsLocallyFree := hflf.1
  exact inferInstanceAs F.IsQuasicoherent

/-- Closure of line-bundle filtrations under extensions. -/
lemma HasLineBundleFiltration.extension {a b : ℕ} {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] {L₁ : Fin a → InvertibleSheaf X}
    {L₃ : Fin b → InvertibleSheaf X}
    (h1 : HasLineBundleFiltration X a S.X₁ L₁) (h3 : HasLineBundleFiltration X b S.X₃ L₃) :
    HasLineBundleFiltration X (a + b) S.X₂ (Fin.append L₁ L₃) := by
  generalize hEq : S.X₃ = E₃ at h3
  induction h3 generalizing S with
  | @zero E₃ h0 L₃ =>
    have h0' : IsZero S.X₃ := hEq.symm ▸ h0
    have hf : IsIso S.f := (hS.isIso_f_iff).mpr h0'
    have hL : Fin.append L₁ L₃ = L₁ := by
      funext i
      exact Fin.append_left L₁ L₃ i
    rw [hL]
    exact h1.of_iso (asIso S.f)
  | @succ b A₃ E₃ L₃ hA₃ hQ₃ S₃ hS₃ h31 h32 h33 ih =>
    subst h31 h32
    have hSX₂ : S.X₂.IsQuasicoherent := inferInstance
    let Sadj : ShortComplex X.Modules :=
      ShortComplex.mk S.f (S.g ≫ (eqToIso hEq).hom) (by simp [S.zero_assoc])
    let isoAdj : S ≅ Sadj :=
      ShortComplex.isoMk (Iso.refl S.X₁) (Iso.refl S.X₂) (eqToIso hEq)
        (by simp [Sadj]) (by simp [Sadj])
    have hSadj : Sadj.ShortExact := ShortComplex.shortExact_of_iso isoAdj hS
    have := hSadj.mono_f
    have := hSadj.epi_g
    have := hS₃.mono_f
    have := hS₃.epi_g
    have hS₃X₃Q : S₃.X₃.IsQuasicoherent := by
      let F : _root_.SheafOfModules X.ringCatSheaf := (L₃ (Fin.last b)).obj
      have : F.IsLocallyFree := (L₃ (Fin.last b)).property.isLocallyFree
      exact h33.symm ▸ inferInstanceAs F.IsQuasicoherent
    let φ : Sadj.X₂ ⟶ S₃.X₃ := Sadj.g ≫ S₃.g
    have hφ_epi : Epi φ := epi_comp Sadj.g S₃.g
    let P : X.Modules := kernel φ
    have hPQ : P.IsQuasicoherent := Scheme.Modules.isQuasicoherent_kernel φ
    let T : ShortComplex X.Modules := ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ)
    have hT : T.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel T (kernelIsKernel φ))
        inferInstance hφ_epi
    let f' : Sadj.X₁ ⟶ P := kernel.lift φ Sadj.f (by simp [φ, Sadj.zero_assoc])
    have hf'_comp : f' ≫ kernel.ι φ = Sadj.f := kernel.lift_ι φ Sadj.f _
    have hf'_mono : Mono f' := mono_of_mono_fac hf'_comp
    let g' : P ⟶ S₃.X₁ := (KernelFork.IsLimit.lift' hS₃.fIsKernel (kernel.ι φ ≫ Sadj.g)
      (by simp [φ, Category.assoc, kernel.condition])).1
    have hg'_comp : g' ≫ S₃.f = kernel.ι φ ≫ Sadj.g :=
      (KernelFork.IsLimit.lift' hS₃.fIsKernel (kernel.ι φ ≫ Sadj.g) _).2
    have hf'g' : f' ≫ g' = 0 := by
      rw [← cancel_mono S₃.f, Category.assoc, hg'_comp, ← Category.assoc, hf'_comp, Sadj.zero,
        zero_comp]
    let S' : ShortComplex X.Modules := ShortComplex.mk f' g' hf'g'
    have hS'_ker : IsLimit (KernelFork.ofι f' hf'g') :=
      KernelFork.IsLimit.ofι _ _
        (fun {Z} t ht ↦ (KernelFork.IsLimit.lift' hSadj.fIsKernel (t ≫ kernel.ι φ)
          (by rw [Category.assoc, ← hg'_comp, ← Category.assoc, ht, zero_comp])).1)
        (fun {Z} t ht ↦ by
          rw [← cancel_mono (kernel.ι φ), Category.assoc, hf'_comp]
          exact (KernelFork.IsLimit.lift' hSadj.fIsKernel (t ≫ kernel.ι φ) _).2)
        (fun {Z} t ht m hm ↦ by
          rw [← cancel_mono Sadj.f]
          calc m ≫ Sadj.f = (m ≫ f') ≫ kernel.ι φ := by rw [Category.assoc, hf'_comp]
            _ = t ≫ kernel.ι φ := by rw [hm]
            _ = _ := (KernelFork.IsLimit.lift' hSadj.fIsKernel (t ≫ kernel.ι φ) _).2.symm)
    have hpb : IsLimit (PullbackCone.mk (kernel.ι φ) g' hg'_comp.symm) :=
      PullbackCone.IsLimit.mk hg'_comp.symm
        (fun s ↦ kernel.lift φ s.fst (by
          dsimp only [φ]
          rw [← Category.assoc, s.condition, Category.assoc, S₃.zero, comp_zero]))
        (fun s ↦ kernel.lift_ι φ s.fst _)
        (fun s ↦ by
          rw [← cancel_mono S₃.f, Category.assoc, hg'_comp, ← Category.assoc, kernel.lift_ι,
            s.condition])
        (fun s m hm _ ↦ by rw [← cancel_mono (kernel.ι φ), hm, kernel.lift_ι])
    have hg'_epi : Epi g' := Abelian.epi_snd_of_isLimit Sadj.g S₃.f hpb
    have hS' : S'.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel S' hS'_ker) hf'_mono hg'_epi
    have hP : HasLineBundleFiltration X (a + b) P (Fin.append L₁ (fun i ↦ L₃ i.castSucc)) :=
      ih hS' h1 rfl
    have hcast : (fun i : Fin (a + b) ↦ (Fin.append L₁ L₃) i.castSucc) =
        Fin.append L₁ (fun i ↦ L₃ i.castSucc) := by
      funext i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simp [Fin.append, Fin.castSucc_castAdd]
      · simp [Fin.append, Fin.castSucc_natAdd]
    have hlast : (Fin.append L₁ L₃) (Fin.last (a + b)) = L₃ (Fin.last b) := by
      have hnat : Fin.last (a + b) = Fin.natAdd a (Fin.last b) := by ext; simp
      rw [hnat, Fin.append_right]
    exact .succ (hcast.symm ▸ hP) hSX₂ T hT rfl rfl
      (h33.trans (congrArg (fun M ↦ M.obj) hlast.symm))

/-- The biproduct `E₁ ⊞ E₂` of two line-bundle-filtered sheaves admits a line-bundle filtration
with appended quotients. -/
lemma HasLineBundleFiltration.biprod {a b : ℕ} {E₁ E₂ : X.Modules}
    {L₁ : Fin a → InvertibleSheaf X} {L₂ : Fin b → InvertibleSheaf X}
    (h1 : HasLineBundleFiltration X a E₁ L₁) (h2 : HasLineBundleFiltration X b E₂ L₂) :
    HasLineBundleFiltration X (a + b) (E₁ ⊞ E₂) (Fin.append L₁ L₂) := by
  have := h1.isQuasicoherent
  have := h2.isQuasicoherent
  let S : ShortComplex X.Modules := ShortComplex.mk (biprod.inl : E₁ ⟶ E₁ ⊞ E₂) biprod.snd
    (by simp)
  have hS : S.ShortExact :=
    ShortComplex.Splitting.shortExact
      { r := biprod.fst, s := biprod.inr, f_r := biprod.inl_fst, s_g := biprod.inr_snd,
        id := biprod.total }
  exact h1.extension hS h2

/-- Tensoring a line-bundle-filtered sheaf on the left by an invertible sheaf `M` preserves the
filtration length and twists each quotient by `M`. -/
lemma HasLineBundleFiltration.tensorLeft_lineBundle {n : ℕ} {E : X.Modules}
    {L : Fin n → InvertibleSheaf X} (hE : HasLineBundleFiltration X n E L)
    (M : InvertibleSheaf X) :
    HasLineBundleFiltration X n (M.obj ⊗ E)
      (fun i ↦ InvertibleSheaf.tensorProduct M (L i)) := by
  induction hE with
  | @zero E h0 L =>
    exact .zero ((tensorLeft M.obj).map_isZero h0) _
  | @succ n A E L hA hQ S hS h1 h2 h3 ih =>
    subst h1 h2
    have hMflf := ((InvertibleSheaf.toFiniteLocallyFree X).obj M).property
    have : M.obj.IsLocallyFree := hMflf.1
    have : M.obj.IsFiniteType :=
      let F : _root_.SheafOfModules X.ringCatSheaf := M.obj
      have : F.IsFinitePresentation := hMflf.2
      inferInstanceAs F.IsFiniteType
    have : S.X₂.IsQuasicoherent := hQ
    have hS' : (S.map (tensorLeft M.obj)).ShortExact :=
      Scheme.Modules.shortExact_map_tensorLeft M.obj hS
    let e3 : (M.obj ⊗ S.X₃) ≅
        (InvertibleSheaf.tensorProduct M (L (Fin.last n))).obj :=
      (Iso.refl M.obj ⊗ᵢ eqToIso h3) ≪≫
        (InvertibleSheaf.tensorProductObjIso M (L (Fin.last n))).symm
    let S' : ShortComplex X.Modules :=
      ShortComplex.mk (M.obj ◁ S.f) ((M.obj ◁ S.g) ≫ e3.hom) (by
        have h0 : M.obj ◁ (0 : S.X₁ ⟶ S.X₃) = 0 :=
          @MonoidalPreadditive.whiskerLeft_zero _ _ _ _
            (TauCeti.SheafOfModules.monoidalPreadditive X.sheaf) M.obj _ _
        have h1 : (M.obj ◁ S.f) ≫ (M.obj ◁ S.g) = 0 :=
          (whiskerLeft_comp M.obj S.f S.g).symm.trans ((congrArg (M.obj ◁ ·) S.zero).trans h0)
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e3.hom) h1).trans zero_comp))
    let iso : S.map (tensorLeft M.obj) ≅ S' :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e3 (by simp [S']) (by simp [S'])
    exact .succ ih inferInstance S' (ShortComplex.shortExact_of_iso iso hS') rfl rfl rfl

/-- Tensoring a line-bundle-filtered sheaf on the right by an invertible sheaf `M` preserves the
filtration length and twists each quotient by `M`. -/
lemma HasLineBundleFiltration.tensorRight_lineBundle {n : ℕ} {E : X.Modules}
    {L : Fin n → InvertibleSheaf X} (hE : HasLineBundleFiltration X n E L)
    (M : InvertibleSheaf X) :
    HasLineBundleFiltration X n (E ⊗ M.obj) (fun i ↦ InvertibleSheaf.tensorProduct M (L i)) :=
  (hE.tensorLeft_lineBundle M).of_iso (β_ M.obj E)

/-- Tensor product of two line-bundle-filtered sheaves admits a line-bundle filtration of rank
`a * b` with quotients `L₁ i ⊗ L₂ j`. -/
lemma HasLineBundleFiltration.tensor {a b : ℕ} {E₁ E₂ : X.Modules}
    {L₁ : Fin a → InvertibleSheaf X} {L₂ : Fin b → InvertibleSheaf X}
    (h1 : HasLineBundleFiltration X a E₁ L₁) (h2 : HasLineBundleFiltration X b E₂ L₂) :
    ∃ L : Fin (a * b) → InvertibleSheaf X,
      HasLineBundleFiltration X (a * b) (E₁ ⊗ E₂) L ∧
      ∃ e : Fin (a * b) ≃ Fin a × Fin b,
        ∀ k, L k = InvertibleSheaf.tensorProduct (L₂ (e k).2) (L₁ (e k).1) := by
  induction h2 with
  | @zero E₂ h0 L₂ =>
    refine ⟨Fin.elim0, .zero ((tensorLeft E₁).map_isZero h0) Fin.elim0,
      ⟨fun k ↦ k.elim0, fun p ↦ p.2.elim0, fun k ↦ k.elim0, fun p ↦ p.2.elim0⟩,
      fun k ↦ k.elim0⟩
  | @succ b A₂ E₂ L₂ hA₂ hQ₂ S₂ hS₂ h21 h22 h23 ih =>
    subst h21 h22
    obtain ⟨Lprev, hprev, eprev, heprev⟩ := ih
    obtain ⟨h1flf, -⟩ := h1.isFiniteLocallyFree_and_rank
    have : E₁.IsLocallyFree := h1flf.1
    have : E₁.IsFiniteType :=
      let F : _root_.SheafOfModules X.ringCatSheaf := E₁
      have : F.IsFinitePresentation := h1flf.2
      inferInstanceAs F.IsFiniteType
    have : E₁.IsQuasicoherent := h1.isQuasicoherent
    have : S₂.X₂.IsQuasicoherent := hQ₂
    have : (S₂.map (tensorLeft E₁)).X₂.IsQuasicoherent :=
      inferInstanceAs (E₁ ⊗ S₂.X₂).IsQuasicoherent
    have hS' : (S₂.map (tensorLeft E₁)).ShortExact :=
      Scheme.Modules.shortExact_map_tensorLeft E₁ hS₂
    have hlast : HasLineBundleFiltration X a (E₁ ⊗ S₂.X₃)
        (fun i ↦ InvertibleSheaf.tensorProduct (L₂ (Fin.last b)) (L₁ i)) :=
      (h1.tensorRight_lineBundle (L₂ (Fin.last b))).of_iso
        (Iso.refl E₁ ⊗ᵢ (eqToIso h23).symm)
    have hext := hprev.extension hS' hlast
    refine ⟨Fin.append Lprev
      (fun i ↦ InvertibleSheaf.tensorProduct (L₂ (Fin.last b)) (L₁ i)), hext, ?_⟩
    let e : Fin (a * b + a) ≃ Fin a × Fin (b + 1) :=
      { toFun := Fin.addCases (fun j ↦ ((eprev j).1, (eprev j).2.castSucc))
          (fun i ↦ (i, Fin.last b))
        invFun := fun p ↦ Fin.lastCases (Fin.natAdd (a * b) p.1)
          (fun j ↦ Fin.castAdd a (eprev.symm (p.1, j))) p.2
        left_inv := fun k ↦ by
          refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) k
          · simp
          · simp
        right_inv := fun ⟨i, j⟩ ↦ by
          refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · simp
          · simp }
    refine ⟨e, fun k ↦ ?_⟩
    refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) k
    · simpa [e, Fin.append] using heprev j
    · simp [e, Fin.append]

private lemma pullback_map_add {Y : Scheme.{u}} (f : Y ⟶ X) {M N : X.Modules} (α β : M ⟶ N) :
    (Scheme.Modules.pullback f).map (α + β) =
      (Scheme.Modules.pullback f).map α + (Scheme.Modules.pullback f).map β := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (adj.homEquiv M _).injective
  simp only [Adjunction.homEquiv_unit]
  have hadd : (Scheme.Modules.pushforward f).map
      ((Scheme.Modules.pullback f).map α + (Scheme.Modules.pullback f).map β) =
      (Scheme.Modules.pushforward f).map ((Scheme.Modules.pullback f).map α) +
        (Scheme.Modules.pushforward f).map ((Scheme.Modules.pullback f).map β) := rfl
  have hnat (h : M ⟶ N) : adj.unit.app M ≫
      (Scheme.Modules.pushforward f).map ((Scheme.Modules.pullback f).map h) =
      h ≫ adj.unit.app N := (adj.unit.naturality h).symm
  rw [hadd, Preadditive.comp_add, hnat (α + β), hnat α, hnat β, Preadditive.add_comp]

private lemma pullback_map_zero {Y : Scheme.{u}} (f : Y ⟶ X) {M N : X.Modules} :
    (Scheme.Modules.pullback f).map (0 : M ⟶ N) = 0 := by
  have h := pullback_map_add f (0 : M ⟶ N) 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private lemma isZero_pullback_of_isZero {Y : Scheme.{u}} (f : Y ⟶ X) {M : X.Modules}
    (hM : IsZero M) : IsZero ((Scheme.Modules.pullback f).obj M) := by
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, hM.eq_of_src (𝟙 M) 0,
    pullback_map_zero]

private lemma splitting_map_pullback {Y : Scheme.{u}} (f : Y ⟶ X) {T : ShortComplex X.Modules}
    (sp : ShortComplex.Splitting T) :
    Nonempty (ShortComplex.Splitting (ShortComplex.mk ((Scheme.Modules.pullback f).map T.f)
      ((Scheme.Modules.pullback f).map T.g)
      (by rw [← CategoryTheory.Functor.map_comp, T.zero, pullback_map_zero]))) :=
  ⟨{ r := (Scheme.Modules.pullback f).map sp.r
     s := (Scheme.Modules.pullback f).map sp.s
     f_r := ((Scheme.Modules.pullback f).map_comp T.f sp.r).symm.trans
       ((congrArg (Scheme.Modules.pullback f).map sp.f_r).trans
         ((Scheme.Modules.pullback f).map_id T.X₁))
     s_g := ((Scheme.Modules.pullback f).map_comp sp.s T.g).symm.trans
       ((congrArg (Scheme.Modules.pullback f).map sp.s_g).trans
         ((Scheme.Modules.pullback f).map_id T.X₃))
     id := (congrArg₂ (· + ·)
       ((Scheme.Modules.pullback f).map_comp sp.r T.f).symm
       ((Scheme.Modules.pullback f).map_comp T.g sp.s).symm).trans
       ((pullback_map_add f _ _).symm.trans
         ((congrArg (Scheme.Modules.pullback f).map sp.id).trans
           ((Scheme.Modules.pullback f).map_id T.X₂))) }⟩

/-- Pullback along ANY scheme morphism `f : Y ⟶ X` preserves line-bundle filtrations. -/
lemma HasLineBundleFiltration.pullback {Y : Scheme.{u}} (f : Y ⟶ X) {n : ℕ} {E : X.Modules}
    {L : Fin n → InvertibleSheaf X} (hE : HasLineBundleFiltration X n E L) :
    HasLineBundleFiltration Y n ((Scheme.Modules.pullback f).obj E)
      (fun i ↦ (InvertibleSheaf.pullback f).obj (L i)) := by
  induction hE with
  | @zero E h0 L =>
    exact .zero (isZero_pullback_of_isZero f h0) _
  | @succ n A E L hA hQ S hS h1 h2 h3 ih =>
    subst h1 h2
    have : S.X₂.IsQuasicoherent := hQ
    let S' : ShortComplex Y.Modules := ShortComplex.mk
      ((Scheme.Modules.pullback f).map S.f) ((Scheme.Modules.pullback f).map S.g)
      (by rw [← CategoryTheory.Functor.map_comp, S.zero, pullback_map_zero])
    have hS' : S'.ShortExact := by
      have hL3 : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃ :=
        h3.symm ▸ (L (Fin.last n)).property
      choose U hU _ _ hsp using exists_affineOpen_splitting hS hL3
      let V (x : X) : Y.Opens := f ⁻¹ᵁ U x
      have hcov : iSup V = ⊤ := top_unique fun y _ ↦ Opens.mem_iSup.mpr ⟨f y, hU (f y)⟩
      rw [shortExact_iff_of_iSup_eq_top V hcov]
      intro x
      let e := Scheme.Modules.restrictPullbackIso f (U x) (V x) le_rfl
      let fU := f.resLE (U x) (V x) le_rfl
      let Tloc : ShortComplex (V x : Scheme).Modules := ShortComplex.mk
        ((Scheme.Modules.pullback fU).map ((restrictFunctor (U x).ι).map S.f))
        ((Scheme.Modules.pullback fU).map ((restrictFunctor (U x).ι).map S.g))
        (by rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
          S.zero, CategoryTheory.Functor.map_zero, pullback_map_zero])
      have hTloc : Tloc.ShortExact := (splitting_map_pullback fU (hsp x).some).some.shortExact
      let iso : Tloc ≅ S'.map (restrictFunctor (V x).ι) :=
        ShortComplex.isoMk (e.app S.X₁).symm (e.app S.X₂).symm (e.app S.X₃).symm
          (e.inv.naturality S.f).symm (e.inv.naturality S.g).symm
      exact ShortComplex.shortExact_of_iso iso hTloc
    exact .succ ih inferInstance S' hS' rfl rfl (by
      change (Scheme.Modules.pullback f).obj S.X₃ = _
      rw [h3, InvertibleSheaf.pullback_obj_obj])

private lemma pre_app_add {A B Y : X.Modules} (f g : A ⟶ B) :
    (MonoidalClosed.pre (f + g)).app Y =
      (MonoidalClosed.pre f).app Y + (MonoidalClosed.pre g).app Y := by
  apply MonoidalClosed.uncurry_injective
  have hL : A ◁ ((MonoidalClosed.pre f).app Y + (MonoidalClosed.pre g).app Y) =
      A ◁ (MonoidalClosed.pre f).app Y + A ◁ (MonoidalClosed.pre g).app Y :=
    @MonoidalPreadditive.whiskerLeft_add _ _ _ _
      (TauCeti.SheafOfModules.monoidalPreadditive X.sheaf) A _ _ _ _
  have hR : (f + g) ▷ ((ihom B).obj Y) =
      f ▷ ((ihom B).obj Y) + g ▷ ((ihom B).obj Y) :=
    @MonoidalPreadditive.add_whiskerRight _ _ _ _
      (TauCeti.SheafOfModules.monoidalPreadditive X.sheaf) _ _ _ _ _
  calc MonoidalClosed.uncurry ((MonoidalClosed.pre (f + g)).app Y)
      = (f + g) ▷ ((ihom B).obj Y) ≫ (ihom.ev B).app Y := MonoidalClosed.uncurry_pre (f + g) Y
    _ = f ▷ ((ihom B).obj Y) ≫ (ihom.ev B).app Y + g ▷ ((ihom B).obj Y) ≫ (ihom.ev B).app Y := by
        rw [hR, Preadditive.add_comp]
    _ = MonoidalClosed.uncurry ((MonoidalClosed.pre f).app Y) +
          MonoidalClosed.uncurry ((MonoidalClosed.pre g).app Y) := by
        rw [MonoidalClosed.uncurry_pre f Y, MonoidalClosed.uncurry_pre g Y]
    _ = (A ◁ (MonoidalClosed.pre f).app Y + A ◁ (MonoidalClosed.pre g).app Y) ≫
          (ihom.ev A).app Y := by
        rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, Preadditive.add_comp]
    _ = MonoidalClosed.uncurry ((MonoidalClosed.pre f).app Y + (MonoidalClosed.pre g).app Y) := by
        rw [← hL, ← MonoidalClosed.uncurry_eq]

private lemma pre_app_zero {A B Y : X.Modules} :
    (MonoidalClosed.pre (0 : A ⟶ B)).app Y = 0 := by
  have h := pre_app_add (Y := Y) (0 : A ⟶ B) 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private lemma pre_app_comp {A B C Y : X.Modules} (f : A ⟶ B) (g : B ⟶ C) :
    (MonoidalClosed.pre (f ≫ g)).app Y =
      (MonoidalClosed.pre g).app Y ≫ (MonoidalClosed.pre f).app Y :=
  congrArg (fun α ↦ α.app Y) (MonoidalClosed.pre_map f g)

private lemma pre_app_id {A Y : X.Modules} :
    (MonoidalClosed.pre (𝟙 A)).app Y = 𝟙 ((ihom A).obj Y) :=
  congrArg (fun α ↦ α.app Y) (MonoidalClosed.pre_id A)

private lemma isZero_dual_of_isZero {M : X.Modules} (hM : IsZero M) :
    IsZero ((ihom M).obj (𝟙_ X.Modules)) := by
  rw [IsZero.iff_id_eq_zero, ← pre_app_id, hM.eq_of_src (𝟙 M) 0, pre_app_zero]

private lemma splitting_dual {T : ShortComplex X.Modules} (sp : ShortComplex.Splitting T) :
    Nonempty (ShortComplex.Splitting (ShortComplex.mk
      ((MonoidalClosed.pre T.g).app (𝟙_ X.Modules))
      ((MonoidalClosed.pre T.f).app (𝟙_ X.Modules))
      (by rw [← pre_app_comp, T.zero, pre_app_zero]))) :=
  ⟨{ r := (MonoidalClosed.pre sp.s).app (𝟙_ X.Modules)
     s := (MonoidalClosed.pre sp.r).app (𝟙_ X.Modules)
     f_r := (pre_app_comp sp.s T.g).symm.trans
       ((congrArg (fun h ↦ (MonoidalClosed.pre h).app (𝟙_ X.Modules)) sp.s_g).trans pre_app_id)
     s_g := (pre_app_comp T.f sp.r).symm.trans
       ((congrArg (fun h ↦ (MonoidalClosed.pre h).app (𝟙_ X.Modules)) sp.f_r).trans pre_app_id)
     id := (congrArg₂ (· + ·) (pre_app_comp T.g sp.s).symm (pre_app_comp sp.r T.f).symm).trans
       ((pre_app_add _ _).symm.trans
         ((congrArg (fun h ↦ (MonoidalClosed.pre h).app (𝟙_ X.Modules))
           ((add_comm _ _).trans sp.id)).trans pre_app_id)) }⟩

/-- The dual of a line-bundle-filtered sheaf admits a line-bundle filtration of the same length
with dual quotients in reverse order. -/
lemma HasLineBundleFiltration.dual {n : ℕ} {E : X.Modules}
    {L : Fin n → InvertibleSheaf X} (hE : HasLineBundleFiltration X n E L) :
    HasLineBundleFiltration X n ((ihom E).obj (𝟙_ X.Modules)) (fun i ↦ (L i.rev).dual) := by
  induction hE with
  | @zero E h0 L =>
    exact .zero (isZero_dual_of_isZero h0) _
  | @succ n A E L hA hQ S hS h1 h2 h3 ih =>
    subst h1 h2
    obtain ⟨hAflf, -⟩ := hA.isFiniteLocallyFree_and_rank
    have hE' : HasLineBundleFiltration X (n + 1) S.X₂ L := .succ hA hQ S hS rfl rfl h3
    obtain ⟨hEflf, -⟩ := hE'.isFiniteLocallyFree_and_rank
    let Aflf : FiniteLocallyFreeSheaf X := ⟨S.X₁, hAflf⟩
    let Eflf : FiniteLocallyFreeSheaf X := ⟨S.X₂, hEflf⟩
    have hMflf : Scheme.Modules.isFiniteLocallyFree X S.X₃ :=
      h3.symm ▸ ((InvertibleSheaf.toFiniteLocallyFree X).obj (L (Fin.last n))).property
    let Mflf : FiniteLocallyFreeSheaf X := ⟨S.X₃, hMflf⟩
    let fflf : Aflf ⟶ Eflf := ObjectProperty.homMk S.f
    let gflf : Eflf ⟶ Mflf := ObjectProperty.homMk S.g
    let Sdual : ShortComplex X.Modules := ShortComplex.mk
      ((MonoidalClosed.pre S.g).app (𝟙_ X.Modules))
      ((MonoidalClosed.pre S.f).app (𝟙_ X.Modules))
      (by rw [← pre_app_comp, S.zero, pre_app_zero])
    have hSdual : Sdual.ShortExact := by
      have : S.X₂.IsQuasicoherent := hQ
      have hL3 : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃ :=
        h3.symm ▸ (L (Fin.last n)).property
      choose U hU _ _ hsp using exists_affineOpen_splitting hS hL3
      have hcov : iSup U = ⊤ := top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hU x⟩
      rw [shortExact_iff_of_iSup_eq_top U hcov]
      intro x
      let j := (U x).ι
      let rp := restrictFunctorIsoPullback j
      let t (F : FiniteLocallyFreeSheaf X) :
          F.obj.restrict j ≅ ((FiniteLocallyFreeSheaf.pullback j).obj F).obj :=
        rp.app F.obj ≪≫ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j F)).symm
      let eD (F : FiniteLocallyFreeSheaf X) :
          ((ihom (F.obj.restrict j)).obj (𝟙_ (U x : Scheme).Modules)) ≅
            ((ihom F.obj).obj (𝟙_ X.Modules)).restrict j :=
        let e1 : (ihom (F.obj.restrict j)).obj (𝟙_ (U x : Scheme).Modules) ≅
            (FiniteLocallyFreeSheaf.dual ((FiniteLocallyFreeSheaf.pullback j).obj F)).obj :=
          { hom := (MonoidalClosed.pre (t F).inv).app (𝟙_ (U x : Scheme).Modules)
            inv := (MonoidalClosed.pre (t F).hom).app (𝟙_ (U x : Scheme).Modules)
            hom_inv_id := (pre_app_comp (t F).hom (t F).inv).symm.trans
              ((congrArg (fun h ↦ (MonoidalClosed.pre h).app (𝟙_ (U x : Scheme).Modules))
                (t F).hom_inv_id).trans pre_app_id)
            inv_hom_id := (pre_app_comp (t F).inv (t F).hom).symm.trans
              ((congrArg (fun h ↦ (MonoidalClosed.pre h).app (𝟙_ (U x : Scheme).Modules))
                (t F).inv_hom_id).trans pre_app_id) }
        let e2 : (FiniteLocallyFreeSheaf.dual ((FiniteLocallyFreeSheaf.pullback j).obj F)).obj ≅
            ((FiniteLocallyFreeSheaf.pullback j).obj (FiniteLocallyFreeSheaf.dual F)).obj :=
          ((Scheme.Modules.isFiniteLocallyFree (U x : Scheme)).ι.mapIso
            (FiniteLocallyFreeSheaf.pullbackDualIso j F)).symm
        e1 ≪≫ e2 ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j _) ≪≫
          (rp.app (FiniteLocallyFreeSheaf.dual F).obj).symm
      have hnatD : ∀ {F₁ F₂ : FiniteLocallyFreeSheaf X} (α : F₁ ⟶ F₂),
          (eD F₂).hom ≫
              (restrictFunctor j).map ((MonoidalClosed.pre α.hom).app (𝟙_ X.Modules)) =
            (MonoidalClosed.pre ((restrictFunctor j).map α.hom)).app
              (𝟙_ (U x : Scheme).Modules) ≫ (eD F₁).hom := by
        intro F₁ F₂ α
        dsimp only [eD]
        let e₁ := FiniteLocallyFreeSheaf.pullbackDualIso j F₁
        let e₂ := FiniteLocallyFreeSheaf.pullbackDualIso j F₂
        let f₁ : (FiniteLocallyFreeSheaf.pullback j).obj F₂.dual ⟶
            (FiniteLocallyFreeSheaf.pullback j).obj F₁.dual :=
          (FiniteLocallyFreeSheaf.pullback j).map (FiniteLocallyFreeSheaf.dualFunctor.map α.op)
        let f₂ : ((FiniteLocallyFreeSheaf.pullback j).obj F₂).dual ⟶
            ((FiniteLocallyFreeSheaf.pullback j).obj F₁).dual :=
          FiniteLocallyFreeSheaf.dualFunctor.map ((FiniteLocallyFreeSheaf.pullback j).map α).op
        have hnat_pd_raw : f₁ ≫ e₁.hom = e₂.hom ≫ f₂ :=
          FiniteLocallyFreeSheaf.pullbackDualIso_naturality j α
        have hnat_pd_inv : e₂.inv ≫ f₁ = f₂ ≫ e₁.inv := by
          rw [← cancel_mono e₁.hom, Category.assoc, Category.assoc, e₁.inv_hom_id, Category.comp_id,
            hnat_pd_raw, ← Category.assoc, e₂.inv_hom_id, Category.id_comp]
        have hnat_pd :
            e₂.inv.hom ≫ f₁.hom =
            (MonoidalClosed.pre ((FiniteLocallyFreeSheaf.pullback j).map α).hom).app
                (𝟙_ (U x : Scheme).Modules) ≫ e₁.inv.hom :=
          congrArg (fun β ↦ β.hom) hnat_pd_inv
        have hnat_rp :
            (rp.app F₂.dual.obj).inv ≫
              (restrictFunctor j).map ((MonoidalClosed.pre α.hom).app (𝟙_ X.Modules)) =
            (Scheme.Modules.pullback j).map ((MonoidalClosed.pre α.hom).app (𝟙_ X.Modules)) ≫
              (rp.app F₁.dual.obj).inv :=
          (rp.inv.naturality ((MonoidalClosed.pre α.hom).app (𝟙_ X.Modules))).symm
        have hnat_t : (restrictFunctor j).map α.hom ≫ (t F₂).hom =
            (t F₁).hom ≫ ((FiniteLocallyFreeSheaf.pullback j).map α).hom := by
          dsimp only [t]
          simp only [Iso.trans_hom, Iso.symm_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
            Category.assoc, eqToIso.inv, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          have h1 := congrArg (· ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j F₂).symm)
            (rp.hom.naturality α.hom)
          simpa only [Iso.app_hom, Category.assoc] using h1
        have hpre_eq : (MonoidalClosed.pre (t F₂).inv).app (𝟙_ (U x : Scheme).Modules) ≫
            (MonoidalClosed.pre ((FiniteLocallyFreeSheaf.pullback j).map α).hom).app
              (𝟙_ (U x : Scheme).Modules) =
            (MonoidalClosed.pre ((restrictFunctor j).map α.hom)).app (𝟙_ (U x : Scheme).Modules) ≫
            (MonoidalClosed.pre (t F₁).inv).app (𝟙_ (U x : Scheme).Modules) := by
          rw [← pre_app_comp, ← pre_app_comp]
          congr 2
          rw [← cancel_epi (t F₁).hom, ← Category.assoc, ← hnat_t]
          simp [Category.assoc]
        have hstep1 :
            (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j F₂.dual)).hom ≫
              (rp.app F₂.dual.obj).inv ≫
              (restrictFunctor j).map ((MonoidalClosed.pre α.hom).app (𝟙_ X.Modules)) =
            f₁.hom ≫ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j F₁.dual)).hom ≫
              (rp.app F₁.dual.obj).inv := by
          rw [hnat_rp]
          have hpm := FiniteLocallyFreeSheaf.pullback_map_hom j
            (FiniteLocallyFreeSheaf.dualFunctor.map α.op)
          have hpm' : f₁.hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j F₂.dual) ≫
              (Scheme.Modules.pullback j).map ((MonoidalClosed.pre α.hom).app (𝟙_ X.Modules)) ≫
              eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j F₁.dual).symm := hpm
          rw [hpm']
          simp only [eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp]
        calc (eD F₂).hom ≫
              (restrictFunctor j).map ((MonoidalClosed.pre α.hom).app (𝟙_ X.Modules))
            = (MonoidalClosed.pre (t F₂).inv).app (𝟙_ (U x : Scheme).Modules) ≫
              (e₂.inv.hom ≫ f₁.hom) ≫
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j F₁.dual)).hom ≫
              (rp.app F₁.dual.obj).inv := by
              simp only [eD, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Category.assoc]
              exact congrArg ((MonoidalClosed.pre (t F₂).inv).app _ ≫ ·)
                (congrArg (e₂.inv.hom ≫ ·) hstep1)
          _ = (MonoidalClosed.pre (t F₂).inv).app (𝟙_ (U x : Scheme).Modules) ≫
              ((MonoidalClosed.pre ((FiniteLocallyFreeSheaf.pullback j).map α).hom).app _ ≫
                e₁.inv.hom) ≫
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j F₁.dual)).hom ≫
              (rp.app F₁.dual.obj).inv := by
              rw [hnat_pd]
          _ = (MonoidalClosed.pre ((restrictFunctor j).map α.hom)).app _ ≫ (eD F₁).hom := by
              simp only [eD, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Category.assoc]
              rw [← Category.assoc ((MonoidalClosed.pre (t F₂).inv).app _), hpre_eq,
                Category.assoc]
              rfl
      let Tloc : ShortComplex (U x : Scheme).Modules := ShortComplex.mk
        ((MonoidalClosed.pre ((restrictFunctor j).map S.g)).app (𝟙_ (U x : Scheme).Modules))
        ((MonoidalClosed.pre ((restrictFunctor j).map S.f)).app (𝟙_ (U x : Scheme).Modules))
        (by rw [← pre_app_comp, ← CategoryTheory.Functor.map_comp, S.zero,
          CategoryTheory.Functor.map_zero, pre_app_zero])
      have hTloc : Tloc.ShortExact := (splitting_dual (hsp x).some).some.shortExact
      exact ShortComplex.shortExact_of_iso
        (ShortComplex.isoMk (eD Mflf) (eD Eflf) (eD Aflf) (hnatD gflf) (hnatD fflf))
        hTloc
    have : ((ihom S.X₂).obj (𝟙_ X.Modules)).IsQuasicoherent :=
      let F : _root_.SheafOfModules X.ringCatSheaf := (FiniteLocallyFreeSheaf.dual Eflf).obj
      have : F.IsLocallyFree := (FiniteLocallyFreeSheaf.dual Eflf).property.1
      inferInstanceAs F.IsQuasicoherent
    have hMdual : HasLineBundleFiltration X 1 ((ihom S.X₃).obj (𝟙_ X.Modules))
        (fun _ ↦ (L (Fin.last n)).dual) :=
      (HasLineBundleFiltration.singleton (L (Fin.last n)).dual).of_iso
        (eqToIso (by rw [h3, InvertibleSheaf.dual_obj]; rfl))
    have hext := (hMdual.extension hSdual ih).cast_eq (Nat.add_comm 1 n)
    have hLeq : (fun i : Fin (n + 1) ↦
        Fin.append (fun _ : Fin 1 ↦ (L (Fin.last n)).dual)
          (fun j : Fin n ↦ (L j.rev.castSucc).dual) (Fin.cast (Nat.add_comm 1 n).symm i)) =
        (fun i : Fin (n + 1) ↦ (L i.rev).dual) := by
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [Fin.append, Fin.addCases]
      · intro j
        have hcast : Fin.cast (Nat.add_comm 1 n).symm j.succ = Fin.natAdd 1 j := by
          ext; simp [Nat.add_comm]
        rw [hcast, Fin.append_right, Fin.rev_succ]
    rwa [hLeq] at hext

end LineBundleFiltration

/-! ### Section 4: Filtered exterior Euler characteristics and Koszul vanishing -/

section FilteredEuler

variable {X : Scheme.{u}}

/-- Recursive tensor product of the line bundles `L i` over `i ∈ I ⊆ Fin n`. -/
def tensorFinset : ∀ {n : ℕ}, (Fin n → InvertibleSheaf X) → Finset (Fin n) → X.Modules
  | 0, _, _ => 𝟙_ X.Modules
  | n + 1, L, I =>
    let I' := I.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
    if Fin.last n ∈ I then
      tensorFinset (fun i ↦ L i.castSucc) I' ⊗ (L (Fin.last n)).obj
    else
      tensorFinset (fun i ↦ L i.castSucc) I'

/-- For any family of invertible sheaves `L : Fin n → InvertibleSheaf X` and subset
`I : Finset (Fin n)`, the finite tensor product `tensorFinset L I` is invertible. -/
lemma isInvertible_tensorFinset :
    ∀ {n : ℕ} (L : Fin n → InvertibleSheaf X) (I : Finset (Fin n)),
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (tensorFinset L I)
  | 0, _, _ => TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_tensorUnit X
  | n + 1, L, I => by
    dsimp only [tensorFinset]
    split_ifs
    · let K : InvertibleSheaf X :=
        ⟨tensorFinset (fun i ↦ L i.castSucc)
          (I.preimage Fin.castSucc (Fin.castSucc_injective n).injOn),
         isInvertible_tensorFinset _ _⟩
      exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso
        (InvertibleSheaf.tensorProductObjIso K (L (Fin.last n)))
        (InvertibleSheaf.tensorProduct K (L (Fin.last n))).property
    · exact isInvertible_tensorFinset _ _

private def castSuccMapEmb (n : ℕ) : Finset (Fin n) ↪ Finset (Fin (n + 1)) :=
  ⟨Finset.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩, Finset.map_injective _⟩

private lemma castSuccMapEmb_apply (n : ℕ) (I : Finset (Fin n)) :
    castSuccMapEmb n I = I.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := rfl

private def insertLastEmb (n : ℕ) : Finset (Fin n) ↪ Finset (Fin (n + 1)) :=
  ⟨fun I' ↦ insert (Fin.last n) (I'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩),
    fun I₁ I₂ h ↦ by
      have h1 : Fin.last n ∉ I₁.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
        simp [Fin.castSucc_ne_last]
      have h2 : Fin.last n ∉ I₂.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
        simp [Fin.castSucc_ne_last]
      have h' : I₁.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ =
          I₂.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
        have := congrArg (fun S ↦ S.erase (Fin.last n)) h
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      exact Finset.map_injective _ h'⟩

private lemma insertLastEmb_apply (n : ℕ) (I' : Finset (Fin n)) :
    insertLastEmb n I' =
      insert (Fin.last n) (I'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) := rfl

private lemma powersetCard_fin_succ_split (n j : ℕ) :
    ((Finset.univ : Finset (Fin (n + 1))).powersetCard (j + 1)) =
      ((Finset.univ : Finset (Fin n)).powersetCard (j + 1)).map (castSuccMapEmb n) ∪
      ((Finset.univ : Finset (Fin n)).powersetCard j).map (insertLastEmb n) := by
  ext I
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_union,
    Finset.mem_map, castSuccMapEmb_apply, insertLastEmb_apply]
  constructor
  · intro hcard
    let I' := I.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
    by_cases hlast : Fin.last n ∈ I
    · right
      refine ⟨I', ?_, ?_⟩
      · have hI :
            insert (Fin.last n) (I'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) = I := by
          ext x
          refine Fin.lastCases ?_ ?_ x
          · simp [hlast]
          · intro y; simp [I', Fin.castSucc_ne_last]
        have hnot : Fin.last n ∉ I'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
          simp [Fin.castSucc_ne_last]
        have hc := congrArg Finset.card hI
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hcard] at hc
        omega
      · ext x
        refine Fin.lastCases ?_ ?_ x
        · simp [hlast]
        · intro y; simp [I', Fin.castSucc_ne_last]
    · left
      refine ⟨I', ?_, ?_⟩
      · have hI : I'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ = I := by
          ext x
          refine Fin.lastCases ?_ ?_ x
          · simp [hlast, Fin.castSucc_ne_last]
          · intro y; simp [I']
        rw [← hI, Finset.card_map] at hcard
        exact hcard
      · ext x
        refine Fin.lastCases ?_ ?_ x
        · simp [hlast, Fin.castSucc_ne_last]
        · intro y; simp [I']
  · rintro (⟨I', hcard, rfl⟩ | ⟨I', hcard, rfl⟩)
    · rw [Finset.card_map, hcard]
    · have hnot : Fin.last n ∉ I'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
        simp [Fin.castSucc_ne_last]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hcard]

private lemma powersetCard_fin_succ_disjoint (n j : ℕ) :
    Disjoint
      (((Finset.univ : Finset (Fin n)).powersetCard (j + 1)).map (castSuccMapEmb n))
      (((Finset.univ : Finset (Fin n)).powersetCard j).map (insertLastEmb n)) := by
  rw [Finset.disjoint_left]
  intro I h1 h2
  simp only [Finset.mem_map, castSuccMapEmb_apply, insertLastEmb_apply] at h1 h2
  obtain ⟨I₁, _, rfl⟩ := h1
  obtain ⟨I₂, _, heq⟩ := h2
  have hmem : Fin.last n ∈ I₁.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
    rw [← heq]; simp
  simp [Fin.castSucc_ne_last] at hmem

/-- **Finite cohomology & Euler characteristic of `G ⊗ ⋀^j E` for a filtered bundle `E`**:
if `G ⊗ ⨂_{i ∈ I} L_i` has finite cohomology for every `j`-element subset `I ⊆ Fin n`, then
`G ⊗ ⋀^j E` has finite cohomology and its Euler characteristic equals the sum of
`χ(G ⊗ ⨂_{i ∈ I} L_i)` over all `I` of cardinality `j`. -/
theorem hasFiniteCohom_and_eulerChar_exteriorPower_filtration
    (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    {n : ℕ} {E : X.Modules} {L : Fin n → InvertibleSheaf X}
    (hE : HasLineBundleFiltration X n E L) (G : X.Modules) (j : ℕ)
    (hfin : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
      HasFiniteCohom k X (G ⊗ tensorFinset L I)) :
    HasFiniteCohom k X (G ⊗ (_root_.SheafOfModules.exteriorPower X.sheaf j).obj E) ∧
      eulerChar k X (G ⊗ (_root_.SheafOfModules.exteriorPower X.sheaf j).obj E) =
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          eulerChar k X (G ⊗ tensorFinset L I) := by
  induction hE generalizing G j with
  | @zero E h0 L =>
    cases j with
    | zero =>
      have e : G ⊗ (_root_.SheafOfModules.exteriorPower X.sheaf 0).obj E ≅
          G ⊗ tensorFinset L ∅ :=
        Iso.refl G ⊗ᵢ (_root_.SheafOfModules.exteriorPowerZeroIso X.sheaf).app E
      have hfin0 : HasFiniteCohom k X (G ⊗ tensorFinset L ∅) := hfin ∅ (by simp)
      refine ⟨(hasFiniteCohom_congr k e).mpr hfin0, ?_⟩
      rw [eulerChar_congr k e]
      simp
    | succ j =>
      obtain ⟨hflf, hrank⟩ := (HasLineBundleFiltration.zero h0 L).isFiniteLocallyFree_and_rank
      have hz : IsZero (G ⊗ (_root_.SheafOfModules.exteriorPower X.sheaf (j + 1)).obj E) :=
        (tensorLeft G).map_isZero
          (isZero_exteriorPower_of_rank_lt ⟨E, hflf⟩ (fun x ↦ le_of_eq (hrank x))
            (Nat.succ_pos j))
      refine ⟨hasFiniteCohom_of_isZero k hz, ?_⟩
      rw [eulerChar_of_isZero k hz]
      have hemp : ((Finset.univ : Finset (Fin 0)).powersetCard (j + 1)) = ∅ := by
        ext I
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.notMem_empty,
          iff_false]
        have h0' : I = ∅ := Subsingleton.elim _ _
        simp [h0']
      rw [hemp, Finset.sum_empty]
  | @succ n A E L hA hQ S hS h1 h2 h3 ih =>
    subst h1 h2
    cases j with
    | zero =>
      have e : G ⊗ (_root_.SheafOfModules.exteriorPower X.sheaf 0).obj S.X₂ ≅
          G ⊗ tensorFinset L ∅ := by
        have hnil : ∀ {m : ℕ} (M : Fin m → InvertibleSheaf X),
            tensorFinset M ∅ ≅ 𝟙_ X.Modules := by
          intro m
          induction m with
          | zero => intro _; exact Iso.refl _
          | succ m ihm =>
            intro M
            have hnot : Fin.last m ∉ (∅ : Finset (Fin (m + 1))) := Finset.notMem_empty _
            have hpre : (∅ : Finset (Fin (m + 1))).preimage Fin.castSucc
                (Fin.castSucc_injective m).injOn = ∅ := by ext x; simp
            exact eqToIso (by simp [tensorFinset, hnot, hpre]) ≪≫ ihm (fun i ↦ M i.castSucc)
        exact Iso.refl G ⊗ᵢ
          ((_root_.SheafOfModules.exteriorPowerZeroIso X.sheaf).app S.X₂ ≪≫ (hnil L).symm)
      have hfin0 : HasFiniteCohom k X (G ⊗ tensorFinset L ∅) := hfin ∅ (by simp)
      refine ⟨(hasFiniteCohom_congr k e).mpr hfin0, ?_⟩
      rw [eulerChar_congr k e]
      simp
    | succ j =>
      have : S.X₂.IsQuasicoherent := hQ
      have hL3 : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃ :=
        h3.symm ▸ (L (Fin.last n)).property
      have hSES := exteriorPower_shortExact_tensorLeft hS hL3 G j
      have hfin1 : ∀ I' ∈ (Finset.univ : Finset (Fin n)).powersetCard (j + 1),
          HasFiniteCohom k X (G ⊗ tensorFinset (fun i ↦ L i.castSucc) I') := by
        intro I' hI'
        let I := I'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩
        have hI : I ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard (j + 1) := by
          simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hI' ⊢
          rw [Finset.card_map, hI']
        have hnot : Fin.last n ∉ I := by simp [I, Fin.castSucc_ne_last]
        have hpre : I.preimage Fin.castSucc (Fin.castSucc_injective n).injOn = I' := by
          ext x; simp [I]
        have hEq : tensorFinset L I = tensorFinset (fun i ↦ L i.castSucc) I' := by
          simp [tensorFinset, hnot, hpre]
        exact hEq ▸ hfin I hI
      have hfin2 : ∀ I' ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          HasFiniteCohom k X ((G ⊗ S.X₃) ⊗ tensorFinset (fun i ↦ L i.castSucc) I') := by
        intro I' hI'
        let I := insert (Fin.last n) (I'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩)
        have hnot : Fin.last n ∉ I'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
          simp [Fin.castSucc_ne_last]
        have hI : I ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard (j + 1) := by
          simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hI' ⊢
          rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hI']
        have hpre : I.preimage Fin.castSucc (Fin.castSucc_injective n).injOn = I' := by
          ext x; simp [I, Fin.castSucc_ne_last]
        have hEq : tensorFinset L I = tensorFinset (fun i ↦ L i.castSucc) I' ⊗ S.X₃ := by
          simp [tensorFinset, I, hpre, h3]
        let eI : (G ⊗ S.X₃) ⊗ tensorFinset (fun i ↦ L i.castSucc) I' ≅
            G ⊗ tensorFinset L I :=
          α_ G S.X₃ _ ≪≫ (Iso.refl G ⊗ᵢ β_ S.X₃ _) ≪≫ eqToIso (by rw [hEq])
        exact (hasFiniteCohom_congr k eI).mpr (hfin I hI)
      obtain ⟨hfc1, hχ1⟩ := ih G (j + 1) hfin1
      obtain ⟨hfc2, hχ2⟩ := ih (G ⊗ S.X₃) j hfin2
      let eSwap : G ⊗ ((_root_.SheafOfModules.exteriorPower X.sheaf j).obj S.X₁ ⊗ S.X₃) ≅
          (G ⊗ S.X₃) ⊗ (_root_.SheafOfModules.exteriorPower X.sheaf j).obj S.X₁ :=
        (Iso.refl G ⊗ᵢ β_ _ S.X₃) ≪≫ (α_ G S.X₃ _).symm
      have hfc2' : HasFiniteCohom k X
          (G ⊗ ((_root_.SheafOfModules.exteriorPower X.sheaf j).obj S.X₁ ⊗ S.X₃)) :=
        (hasFiniteCohom_congr k eSwap).mpr hfc2
      have hfcMid := hasFiniteCohom_of_shortExact_mid k hSES hfc1 hfc2'
      refine ⟨hfcMid, ?_⟩
      have hadd := eulerChar_eq_add k hSES hfc1 hfcMid hfc2'
      change eulerChar k X (G ⊗ (_root_.SheafOfModules.exteriorPower X.sheaf (j + 1)).obj S.X₂) =
        eulerChar k X (G ⊗ (_root_.SheafOfModules.exteriorPower X.sheaf (j + 1)).obj S.X₁) +
          eulerChar k X
            (G ⊗ ((_root_.SheafOfModules.exteriorPower X.sheaf j).obj S.X₁ ⊗ S.X₃)) at hadd
      rw [hadd, eulerChar_congr k eSwap, hχ1, hχ2,
        powersetCard_fin_succ_split n j, Finset.sum_union (powersetCard_fin_succ_disjoint n j),
        Finset.sum_map, Finset.sum_map]
      congr 1
      · refine Finset.sum_congr rfl fun I' _ ↦ ?_
        have hnot : Fin.last n ∉ I'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
          simp [Fin.castSucc_ne_last]
        have hpre : (I'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩).preimage
            Fin.castSucc (Fin.castSucc_injective n).injOn = I' := by ext x; simp
        simp [castSuccMapEmb_apply, tensorFinset, hnot, hpre]
      · refine Finset.sum_congr rfl fun I' _ ↦ ?_
        let I := insert (Fin.last n) (I'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩)
        have hpre : I.preimage Fin.castSucc (Fin.castSucc_injective n).injOn = I' := by
          ext x; simp [I, Fin.castSucc_ne_last]
        have hEq : tensorFinset L I = tensorFinset (fun i ↦ L i.castSucc) I' ⊗ S.X₃ := by
          simp [tensorFinset, I, hpre, h3]
        exact eulerChar_congr k (α_ G S.X₃ _ ≪≫ (Iso.refl G ⊗ᵢ β_ S.X₃ _) ≪≫
          eqToIso (by rw [insertLastEmb_apply, ← hEq]))

/-- **Filtered Koszul Euler-characteristic vanishing**: if `E` admits an `n`-step line-bundle
filtration with quotients `L : Fin n → InvertibleSheaf X`, and `s : 𝒪_X ⟶ E` is a locally
split global section, and `G ⊗ ⨂_{i ∈ I} L_i` has finite cohomology for every
`I : Finset (Fin n)`, then `∑_{I ⊆ Fin n} (-1)^|I| χ(G ⊗ ⨂_{i ∈ I} L_i) = 0`. -/
theorem eulerChar_filtration_eq_zero_of_locallySplitSection
    (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    {n : ℕ} {E : X.Modules} {L : Fin n → InvertibleSheaf X}
    (hE : HasLineBundleFiltration X n E L)
    (s : 𝟙_ X.Modules ⟶ E) (hs : IsLocallySplitSection s) (G : X.Modules)
    (hfin : ∀ I : Finset (Fin n), HasFiniteCohom k X (G ⊗ tensorFinset L I)) :
    ∑ I : Finset (Fin n), (-1 : ℤ) ^ I.card * eulerChar k X (G ⊗ tensorFinset L I) = 0 := by
  obtain ⟨hflf, hrank⟩ := hE.isFiniteLocallyFree_and_rank
  have hpow : ∀ j ≤ n,
      HasFiniteCohom k X (G ⊗ (_root_.SheafOfModules.exteriorPower X.sheaf j).obj E) ∧
        eulerChar k X (G ⊗ (_root_.SheafOfModules.exteriorPower X.sheaf j).obj E) =
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
            eulerChar k X (G ⊗ tensorFinset L I) :=
    fun j _ ↦ hasFiniteCohom_and_eulerChar_exteriorPower_filtration k X hE G j
      (fun I _ ↦ hfin I)
  have hkosz := eulerChar_koszul_eq_zero k X ⟨E, hflf⟩ (fun x ↦ le_of_eq (hrank x))
    s hs G (fun j hj ↦ (hpow j hj).1)
  calc ∑ I : Finset (Fin n), (-1 : ℤ) ^ I.card * eulerChar k X (G ⊗ tensorFinset L I)
      = ∑ j ∈ Finset.range (n + 1),
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
            (-1 : ℤ) ^ I.card * eulerChar k X (G ⊗ tensorFinset L I) := by
        rw [← Finset.sum_biUnion]
        · congr 1
          ext I
          simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
            Finset.mem_powersetCard, Finset.subset_univ, true_and, true_iff]
          exact ⟨I.card, Nat.lt_succ_of_le (by simpa using I.card_le_univ), rfl⟩
        · intro j₁ _ j₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro I h1 h2
          simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
    _ = ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j *
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
            eulerChar k X (G ⊗ tensorFinset L I) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I hI ↦ ?_
        rw [(Finset.mem_powersetCard.mp hI).2]
    _ = ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j *
          eulerChar k X (G ⊗ (_root_.SheafOfModules.exteriorPower X.sheaf j).obj E) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [(hpow j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).2]
    _ = 0 := hkosz

end FilteredEuler

end

end AlgebraicGeometry.BrillNoetherModuli.LineBundleFiltration
