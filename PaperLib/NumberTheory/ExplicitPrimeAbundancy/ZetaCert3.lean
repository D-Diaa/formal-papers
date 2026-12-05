module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSignEngine

/-!
# Certified Critical-Line Zero Block 3

Pure-`Nat` kernel-verified sign-change certificate block 3 for `hardyZ` on
`[3040113/1024, 3720131/1024]`, yielding 662 distinct critical-line zeros.
-/

@[expose] public section

namespace ExplicitPrimeAbundancy

private def lf (m t a n : ℕ) (b : Bool) : CertTree := .leaf m t a n b

private def nd2 (x y : CertTree) : CertTree := .node x y

private def nd3 (x y z : CertTree) : CertTree := .node (.node x y) z

private def nd4 (w x y z : CertTree) : CertTree := .node (.node w x) (.node y z)

private def certTree3a : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 3040113 16 30 false) (lf 1 3040993 16 32 true))
          (nd2 (lf 1 3041935 16 30 false) (lf 1 3043021 16 28 true))
          (nd2 (lf 1 3043922 16 30 false) (lf 1 3045274 16 26 true))
          (nd2 (lf 1 3046687 16 30 false) (lf 1 3047485 16 30 true)))
        (nd4
          (nd2 (lf 1 3048448 16 30 false) (lf 1 3049247 16 34 true))
          (nd2 (lf 1 3050250 16 28 false) (lf 1 3051418 16 28 true))
          (nd2 (lf 1 3052462 16 30 false) (lf 1 3053527 16 28 true))
          (nd2 (lf 1 3054735 16 28 false) (lf 1 3055821 16 30 true)))
        (nd4
          (nd2 (lf 1 3056742 16 30 false) (lf 1 3057828 16 28 true))
          (nd2 (lf 1 3058954 16 30 false) (lf 1 3059896 16 32 true))
          (nd2 (lf 2 3060465 16 45 false) (lf 1 3061617 16 28 true))
          (nd2 (lf 1 3063009 16 26 false) (lf 1 3064300 16 30 true)))
        (nd4
          (nd2 (lf 1 3065242 16 28 false) (lf 1 3066245 16 30 true))
          (nd2 (lf 1 3067105 16 32 false) (lf 1 3068088 16 28 true))
          (nd2 (lf 1 3069133 16 30 false) (lf 1 3070239 16 28 true))
          (nd2 (lf 1 3071222 16 32 false) (lf 1 3072307 16 28 true))))
      (nd4
        (nd4
          (nd2 (lf 1 3073413 16 30 false) (lf 1 3074601 16 26 true))
          (nd2 (lf 1 3075891 16 32 false) (lf 1 3076588 16 38 true))
          (nd2 (lf 1 3077427 16 30 false) (lf 1 3078513 16 30 true))
          (nd2 (lf 1 3079414 16 32 false) (lf 1 3080499 16 28 true)))
        (nd4
          (nd2 (lf 1 3081851 16 26 false) (lf 1 3083121 16 30 true))
          (nd2 (lf 1 3083981 16 32 false) (lf 1 3084759 16 32 true))
          (nd2 (lf 1 3085926 16 28 false) (lf 1 3087032 16 32 true))
          (nd2 (lf 1 3087974 16 29 false) (lf 1 3088916 16 35 true)))
        (nd4
          (nd2 (lf 1 3089777 16 29 false) (lf 1 3091087 16 27 true))
          (nd2 (lf 1 3092398 16 29 false) (lf 1 3093422 16 29 true))
          (nd2 (lf 1 3094426 16 29 false) (lf 1 3095409 16 31 true))
          (nd2 (lf 1 3096207 16 33 false) (lf 1 3097027 16 31 true)))
        (nd4
          (nd2 (lf 1 3098317 16 27 false) (lf 1 3099525 16 29 true))
          (nd2 (lf 1 3100529 16 29 false) (lf 1 3101635 16 29 true))
          (nd2 (lf 1 3102720 16 29 false) (lf 1 3103683 16 31 true))
          (nd2 (lf 1 3104748 16 29 false) (lf 1 3105772 16 33 true))))
      (nd4
        (nd4
          (nd2 (lf 1 3106632 16 29 false) (lf 1 3107574 16 31 true))
          (nd2 (lf 1 3108536 16 29 false) (lf 1 3109929 16 27 true))
          (nd2 (lf 1 3111301 16 29 false) (lf 1 3112202 16 33 true))
          (nd2 (lf 1 3113001 16 31 false) (lf 1 3113882 16 31 true)))
        (nd4
          (nd2 (lf 1 3114988 16 29 false) (lf 1 3116134 16 29 true))
          (nd2 (lf 1 3116933 16 33 false) (lf 1 3118162 16 27 true))
          (nd2 (lf 1 3119350 16 33 false) (lf 1 3120271 16 29 true))
          (nd2 (lf 1 3121439 16 29 false) (lf 1 3122586 16 29 true)))
        (nd4
          (nd2 (lf 1 3123569 16 31 false) (lf 1 3124306 16 33 true))
          (nd2 (lf 1 3125228 16 29 false) (lf 1 3126231 16 29 true))
          (nd2 (lf 1 3127501 16 27 false) (lf 1 3128832 16 27 true))
          (nd2 (lf 1 3129856 16 33 false) (lf 1 3130778 16 29 true)))
        (nd4
          (nd2 (lf 1 3131822 16 31 false) (lf 1 3132600 16 33 true))
          (nd2 (lf 1 3133747 16 27 false) (lf 1 3134894 16 31 true))
          (nd2 (lf 1 3135775 16 31 false) (lf 1 3136635 16 31 true))
          (nd2 (lf 1 3137946 16 27 false) (lf 1 3139297 16 29 true))))
      (nd4
        (nd4
          (nd2 (lf 1 3140280 16 31 false) (lf 1 3141161 16 31 true))
          (nd2 (lf 1 3142124 16 31 false) (lf 1 3143045 16 31 true))
          (nd2 (lf 1 3143885 16 31 false) (lf 1 3145073 16 27 true))
          (nd2 (lf 1 3146322 16 27 false) (lf 1 3147510 16 29 true)))
        (nd4
          (nd2 (lf 1 3148554 16 33 false) (lf 1 3149292 16 31 true))
          (nd2 (lf 1 3150479 16 27 false) (lf 1 3151667 16 31 true))
          (nd2 (lf 1 3152486 16 33 false) (lf 1 3153347 16 31 true))
          (nd2 (lf 1 3154350 16 29 false) (lf 1 3155517 16 27 true)))
        (nd4
          (nd2 (lf 1 3156746 16 27 false) (lf 1 3157975 16 27 true))
          (nd2 (lf 1 3159122 16 33 false) (lf 1 3159757 16 35 true))
          (nd2 (lf 1 3160637 16 31 false) (lf 1 3161682 16 29 true))
          (nd2 (lf 1 3162788 16 29 false) (lf 1 3163894 16 29 true)))
        (nd4
          (nd2 (lf 1 3164918 16 29 false) (lf 1 3166085 16 27 true))
          (nd2 (lf 1 3167171 16 31 false) (lf 1 3168195 16 29 true))
          (nd2 (lf 1 3169260 16 37 false) (lf 1 3170161 16 29 true))
          (nd2 (lf 1 3171226 16 31 false) (lf 1 3172045 16 33 true)))))
    (nd2
      (nd4
        (nd4
          (nd2 (lf 1 3172823 16 31 false) (lf 1 3174298 16 25 true))
          (nd2 (lf 1 3175772 16 31 false) (lf 1 3176509 16 31 true))
          (nd2 (lf 1 3177492 16 29 false) (lf 1 3178476 16 31 true))
          (nd2 (lf 1 3179418 16 29 false) (lf 1 3180442 16 29 true)))
        (nd4
          (nd2 (lf 1 3181507 16 29 false) (lf 1 3182490 16 29 true))
          (nd2 (lf 1 3183575 16 29 false) (lf 1 3184701 16 29 true))
          (nd2 (lf 1 3185869 16 27 false) (lf 1 3187016 16 31 true))
          (nd2 (lf 1 3187978 16 31 false) (lf 1 3188838 16 33 true)))
        (nd4
          (nd2 (lf 1 3189514 16 33 false) (lf 1 3190723 16 27 true))
          (nd2 (lf 1 3191808 16 31 false) (lf 1 3192975 16 27 true))
          (nd2 (lf 1 3194266 16 29 false) (lf 1 3195290 16 31 true))
          (nd2 (lf 1 3196068 16 37 false) (lf 1 3197010 16 29 true)))
        (nd4
          (nd2 (lf 1 3198239 16 29 false) (lf 1 3199304 16 37 true))
          (nd2 (lf 1 3200020 16 31 false) (lf 1 3201004 16 29 true))
          (nd2 (lf 1 3202171 16 27 false) (lf 1 3203502 16 27 true))
          (nd2 (lf 1 3204731 16 35 false) (lf 1 3205509 16 31 true))))
      (nd3
        (nd2 (lf 1 3206513 16 31 false) (lf 1 3207455 16 31 true))
        (nd2 (lf 1 3208274 16 31 false) (lf 1 3209318 16 29 true))
        (lf 1 3210568 16 27 false)))

private theorem certTree3a_ok :
    checkCertTree certTree3a = some (3040113, false, 3210568, false, 164) := by
  decide

private def certTree3b : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 3211776 16 29 true) (lf 1 3212698 16 33 false))
          (nd2 (lf 1 3213701 16 29 true) (lf 1 3214889 16 29 false))
          (nd2 (lf 1 3215913 16 31 true) (lf 1 3216773 16 31 false))
          (nd2 (lf 1 3217777 16 29 true) (lf 1 3218719 16 33 false)))
        (nd4
          (nd2 (lf 1 3219579 16 29 true) (lf 1 3220910 16 27 false))
          (nd2 (lf 1 3222262 16 29 true) (lf 1 3223327 16 31 false))
          (nd2 (lf 1 3224187 16 35 true) (lf 1 3224965 16 31 false))
          (nd2 (lf 1 3225948 16 29 true) (lf 1 3227116 16 29 false)))
        (nd4
          (nd2 (lf 1 3228201 16 31 true) (lf 1 3229000 16 31 false))
          (nd2 (lf 1 3230208 16 27 true) (lf 1 3231478 16 29 false))
          (nd2 (lf 1 3232358 16 31 true) (lf 1 3233485 16 29 false))
          (nd2 (lf 1 3234693 16 33 true) (lf 1 3235369 16 35 false)))
        (nd4
          (nd2 (lf 1 3236311 16 31 true) (lf 1 3237110 16 35 false))
          (nd2 (lf 1 3238400 16 27 true) (lf 1 3239711 16 29 false))
          (nd2 (lf 1 3240817 16 29 true) (lf 1 3241800 16 33 false))
          (nd2 (lf 1 3242660 16 31 true) (lf 1 3243684 16 29 false))))
      (nd4
        (nd4
          (nd2 (lf 1 3244728 16 31 true) (lf 1 3245691 16 31 false))
          (nd2 (lf 1 3246756 16 29 true) (lf 1 3247718 16 33 false))
          (nd2 (lf 1 3248660 16 29 true) (lf 1 3250012 16 27 false))
          (nd2 (lf 1 3251323 16 31 true) (lf 1 3252183 16 31 false)))
        (nd4
          (nd2 (lf 1 3252941 16 35 true) (lf 1 3253944 16 29 false))
          (nd2 (lf 1 3254927 16 33 true) (lf 1 3255849 16 29 false))
          (nd2 (lf 1 3257037 16 27 true) (lf 1 3258327 16 27 false))
          (nd2 (lf 1 3259412 16 35 true) (lf 1 3260273 16 29 false)))
        (nd4
          (nd2 (lf 1 3261276 16 31 true) (lf 1 3262341 16 29 false))
          (nd2 (lf 1 3263488 16 31 true) (lf 1 3264348 16 37 false))
          (nd2 (lf 1 3265065 16 31 true) (lf 1 3266171 16 29 false))
          (nd2 (lf 1 3267502 16 27 true) (lf 1 3268751 16 29 false)))
        (nd4
          (nd2 (lf 1 3269734 16 31 true) (lf 1 3270758 16 31 false))
          (nd2 (lf 1 3271721 16 35 true) (lf 1 3272294 16 35 false))
          (nd2 (lf 1 3273503 16 29 true) (lf 1 3274711 16 31 false))
          (nd2 (lf 1 3275633 16 31 true) (lf 1 3276759 16 29 false))))
      (nd4
        (nd4
          (nd2 (lf 1 3277865 16 31 true) (lf 1 3278930 16 29 false))
          (nd2 (lf 1 3280056 16 31 true) (lf 1 3280978 16 31 false))
          (nd2 (lf 1 3281940 16 31 true) (lf 1 3282821 16 33 false))
          (nd2 (lf 1 3283763 16 31 true) (lf 1 3284705 16 29 false)))
        (nd4
          (nd2 (lf 1 3286118 16 27 true) (lf 1 3287552 16 37 false))
          (nd2 (lf 1 3288228 16 31 true) (lf 1 3289088 16 33 false))
          (nd2 (lf 1 3290112 16 29 true) (lf 1 3291238 16 31 false))
          (nd2 (lf 1 3292160 16 33 true) (lf 1 3293143 16 29 false)))
        (nd4
          (nd2 (lf 1 3294188 16 29 true) (lf 1 3295293 16 29 false))
          (nd2 (lf 1 3296420 16 29 true) (lf 1 3297587 16 29 false))
          (nd2 (lf 1 3298714 16 35 true) (lf 1 3299533 16 31 false))
          (nd2 (lf 1 3300454 16 35 true) (lf 1 3301233 16 31 false)))
        (nd4
          (nd2 (lf 1 3302277 16 29 true) (lf 1 3303567 16 27 false))
          (nd2 (lf 1 3304735 16 33 true) (lf 1 3305759 16 29 false))
          (nd2 (lf 1 3306926 16 31 true) (lf 1 3307684 16 37 false))
          (nd2 (lf 1 3308667 16 29 true) (lf 1 3309793 16 31 false))))
      (nd4
        (nd4
          (nd2 (lf 1 3310858 16 31 true) (lf 1 3311718 16 37 false))
          (nd2 (lf 1 3312456 16 31 true) (lf 1 3313848 16 27 false))
          (nd2 (lf 1 3315200 16 29 true) (lf 1 3316204 16 31 false))
          (nd2 (lf 1 3317146 16 33 true) (lf 1 3317965 16 33 false)))
        (nd4
          (nd2 (lf 1 3318907 16 31 true) (lf 1 3319910 16 31 false))
          (nd2 (lf 1 3320914 16 29 true) (lf 1 3322081 16 29 false))
          (nd2 (lf 1 3323290 16 29 true) (lf 1 3324334 16 31 false))
          (nd2 (lf 1 3325174 16 31 true) (lf 1 3326341 16 29 false)))
        (nd4
          (nd2 (lf 1 3327570 16 33 true) (lf 1 3328287 16 33 false))
          (nd2 (lf 1 3329126 16 31 true) (lf 1 3330191 16 29 false))
          (nd2 (lf 1 3331154 16 31 true) (lf 1 3332403 16 27 false))
          (nd2 (lf 1 3333755 16 29 true) (lf 1 3334779 16 33 false)))
        (nd4
          (nd2 (lf 1 3335578 16 31 true) (lf 1 3336479 16 31 false))
          (nd2 (lf 1 3337380 16 31 true) (lf 1 3338568 16 29 false))
          (nd2 (lf 1 3339633 16 35 true) (lf 1 3340513 16 29 false))
          (nd2 (lf 1 3341599 16 29 true) (lf 1 3342807 16 29 false)))))
    (nd2
      (nd4
        (nd4
          (nd2 (lf 1 3343995 16 31 true) (lf 1 3344876 16 33 false))
          (nd2 (lf 1 3345900 16 29 true) (lf 1 3346964 16 33 false))
          (nd2 (lf 1 3347681 16 35 true) (lf 1 3348460 16 31 false))
          (nd2 (lf 1 3349770 16 27 true) (lf 1 3351142 16 29 false)))
        (nd4
          (nd2 (lf 1 3352248 16 31 true) (lf 1 3353068 16 31 false))
          (nd2 (lf 1 3354092 16 31 true) (lf 1 3355054 16 33 false))
          (nd2 (lf 1 3356058 16 29 true) (lf 1 3357164 16 31 false))
          (nd2 (lf 1 3357962 16 33 true) (lf 1 3359027 16 29 false)))
        (nd4
          (nd2 (lf 1 3360113 16 31 true) (lf 1 3361280 16 27 false))
          (nd2 (lf 1 3362570 16 30 true) (lf 1 3363635 16 34 false))
          (nd2 (lf 1 3364311 16 36 true) (lf 1 3365151 16 32 false))
          (nd2 (lf 1 3366175 16 30 true) (lf 1 3367281 16 30 false)))
        (nd4
          (nd2 (lf 1 3368305 16 30 true) (lf 1 3369513 16 28 false))
          (nd2 (lf 1 3370742 16 32 true) (lf 1 3371561 16 32 false))
          (nd2 (lf 1 3372503 16 30 true) (lf 1 3373650 16 30 false))
          (nd2 (lf 1 3374715 16 32 true) (lf 1 3375575 16 32 false))))
      (nd3
        (nd2 (lf 1 3376497 16 32 true) (lf 1 3377275 16 32 false))
        (nd2 (lf 1 3378668 16 26 true) (lf 1 3380060 16 30 false))
        (nd2 (lf 1 3380941 16 32 true) (lf 1 3381903 16 30 false))))

private theorem certTree3b_ok :
    checkCertTree certTree3b = some (3211776, true, 3381903, false, 165) := by
  decide

private def certTree3c : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 3382845 16 34 true) (lf 1 3383767 16 30 false))
          (nd2 (lf 1 3384607 16 36 true) (lf 1 3385795 16 28 false))
          (nd2 (lf 1 3386982 16 30 true) (lf 1 3387863 16 30 false))
          (nd2 (lf 1 3388989 16 28 true) (lf 1 3390136 16 30 false)))
        (nd4
          (nd2 (lf 1 3391181 16 30 true) (lf 1 3392246 16 32 false))
          (nd2 (lf 1 3393044 16 34 true) (lf 1 3393987 16 30 false))
          (nd2 (lf 1 3394908 16 32 true) (lf 1 3395871 16 30 false))
          (nd2 (lf 1 3397181 16 28 true) (lf 1 3398492 16 30 false)))
        (nd4
          (nd2 (lf 1 3399516 16 32 true) (lf 1 3400376 16 38 false))
          (nd2 (lf 1 3401052 16 32 true) (lf 1 3402301 16 28 false))
          (nd2 (lf 1 3403448 16 36 true) (lf 1 3404247 16 32 false))
          (nd2 (lf 1 3405148 16 32 true) (lf 1 3406377 16 28 false)))
        (nd4
          (nd2 (lf 1 3407524 16 32 true) (lf 1 3408589 16 28 false))
          (nd2 (lf 1 3409756 16 32 true) (lf 1 3410678 16 32 false))
          (nd2 (lf 1 3411558 16 34 true) (lf 1 3412316 16 32 false))
          (nd2 (lf 1 3413320 16 30 true) (lf 1 3414487 16 28 false))))
      (nd4
        (nd4
          (nd2 (lf 1 3415757 16 28 true) (lf 1 3416883 16 34 false))
          (nd2 (lf 1 3417743 16 30 true) (lf 1 3418808 16 30 false))
          (nd2 (lf 1 3419832 16 32 true) (lf 1 3420733 16 32 false))
          (nd2 (lf 1 3421778 16 30 true) (lf 1 3422822 16 32 false)))
        (nd4
          (nd2 (lf 1 3423580 16 34 true) (lf 1 3424625 16 30 false))
          (nd2 (lf 1 3426017 16 28 true) (lf 1 3427410 16 34 false))
          (nd2 (lf 1 3428024 16 34 true) (lf 1 3428987 16 30 false))
          (nd2 (lf 1 3429970 16 34 true) (lf 1 3430810 16 32 false)))
        (nd4
          (nd2 (lf 1 3431936 16 30 true) (lf 1 3432960 16 32 false))
          (nd2 (lf 1 3434086 16 28 true) (lf 1 3435295 16 30 false))
          (nd2 (lf 1 3436216 16 34 true) (lf 1 3437158 16 30 false))
          (nd2 (lf 1 3438346 16 30 true) (lf 1 3439411 16 32 false)))
        (nd4
          (nd2 (lf 1 3440230 16 36 true) (lf 1 3440927 16 34 false))
          (nd2 (lf 1 3442012 16 30 true) (lf 1 3443261 16 28 false))
          (nd2 (lf 1 3444490 16 30 true) (lf 1 3445637 16 30 false))
          (nd2 (lf 1 3446620 16 34 true) (lf 1 3447398 16 32 false))))
      (nd4
        (nd4
          (nd2 (lf 1 3448259 16 32 true) (lf 1 3449364 16 30 false))
          (nd2 (lf 1 3450470 16 32 true) (lf 1 3451433 16 30 false))
          (nd2 (lf 1 3452396 16 30 true) (lf 1 3453522 16 30 false))
          (nd2 (lf 1 3454710 16 30 true) (lf 1 3455857 16 30 false)))
        (nd4
          (nd2 (lf 1 3456819 16 32 true) (lf 1 3457597 16 34 false))
          (nd2 (lf 1 3458601 16 30 true) (lf 1 3459604 16 34 false))
          (nd2 (lf 1 3460280 16 32 true) (lf 1 3461714 16 28 false))
          (nd2 (lf 1 3463086 16 32 true) (lf 1 3463967 16 32 false)))
        (nd4
          (nd2 (lf 1 3464827 16 34 true) (lf 1 3465810 16 30 false))
          (nd2 (lf 1 3466916 16 32 true) (lf 1 3467919 16 32 false))
          (nd2 (lf 1 3468800 16 34 true) (lf 1 3469804 16 30 false))
          (nd2 (lf 1 3470725 16 32 true) (lf 1 3471954 16 28 false)))
        (nd4
          (nd2 (lf 1 3473203 16 32 true) (lf 1 3474227 16 30 false))
          (nd2 (lf 1 3475333 16 36 true) (lf 1 3476050 16 34 false))
          (nd2 (lf 1 3476828 16 34 true) (lf 1 3477873 16 30 false))
          (nd2 (lf 1 3479081 16 30 true) (lf 1 3480125 16 32 false))))
      (nd4
        (nd4
          (nd2 (lf 1 3481190 16 28 true) (lf 1 3482399 16 30 false))
          (nd2 (lf 1 3483320 16 34 true) (lf 1 3484201 16 32 false))
          (nd2 (lf 1 3485327 16 30 true) (lf 1 3486413 16 32 false))
          (nd2 (lf 1 3487212 16 34 true) (lf 1 3488051 16 32 false)))
        (nd4
          (nd2 (lf 1 3489055 16 30 true) (lf 1 3490427 16 28 false))
          (nd2 (lf 1 3491779 16 32 true) (lf 1 3492659 16 32 false))
          (nd2 (lf 1 3493437 16 34 true) (lf 1 3494441 16 30 false))
          (nd2 (lf 1 3495383 16 34 true) (lf 1 3496366 16 30 false)))
        (nd4
          (nd2 (lf 1 3497390 16 32 true) (lf 1 3498516 16 30 false))
          (nd2 (lf 1 3499663 16 30 true) (lf 1 3500524 16 32 false))
          (nd2 (lf 1 3501691 16 28 true) (lf 1 3502961 16 32 false))
          (nd2 (lf 1 3503718 16 34 true) (lf 1 3504640 16 32 false)))
        (nd4
          (nd2 (lf 1 3505541 16 36 true) (lf 1 3506442 16 30 false))
          (nd2 (lf 1 3507548 16 30 true) (lf 1 3508818 16 28 false))
          (nd2 (lf 1 3510088 16 32 true) (lf 1 3510989 16 32 false))
          (nd2 (lf 1 3511890 16 32 true) (lf 1 3512730 16 36 false)))))
    (nd2
      (nd4
        (nd4
          (nd2 (lf 1 3513754 16 30 true) (lf 1 3514962 16 30 false))
          (nd2 (lf 1 3515924 16 36 true) (lf 1 3516580 16 34 false))
          (nd2 (lf 1 3517850 16 28 true) (lf 1 3519140 16 30 false))
          (nd2 (lf 1 3520184 16 30 true) (lf 1 3521167 16 32 false)))
        (nd4
          (nd2 (lf 1 3522171 16 32 true) (lf 1 3523092 16 36 false))
          (nd2 (lf 1 3523789 16 34 true) (lf 1 3524792 16 30 false))
          (nd2 (lf 1 3526021 16 28 true) (lf 1 3527270 16 30 false))
          (nd2 (lf 1 3528315 16 32 true) (lf 1 3529277 16 30 false)))
        (nd4
          (nd2 (lf 1 3530179 16 34 true) (lf 1 3531284 16 30 false))
          (nd2 (lf 2 3532345 16 49 true) (lf 1 3533107 16 32 false))
          (nd2 (lf 1 3534172 16 30 true) (lf 1 3535114 16 32 false))
          (nd2 (lf 1 3536077 16 30 true) (lf 1 3537428 16 28 false)))
        (nd4
          (nd2 (lf 1 3538760 16 32 true) (lf 1 3539620 16 34 false))
          (nd2 (lf 1 3540357 16 38 true) (lf 1 3541217 16 32 false))
          (nd2 (lf 1 3542364 16 30 true) (lf 1 3543306 16 34 false))
          (nd2 (lf 1 3544351 16 30 true) (lf 1 3545498 16 30 false))))
      (nd3
        (nd2 (lf 1 3546583 16 30 true) (lf 1 3547648 16 32 false))
        (nd2 (lf 1 3548590 16 32 true) (lf 1 3549676 16 30 false))
        (nd2 (lf 1 3550740 16 34 true) (lf 1 3551580 16 34 false))))

private theorem certTree3c_ok :
    checkCertTree certTree3c = some (3382845, true, 3551580, false, 165) := by
  decide

private def certTree3d : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 3552440 16 34 true) (lf 1 3553219 16 32 false))
          (nd2 (lf 1 3554611 16 28 true) (lf 1 3555983 16 30 false))
          (nd2 (lf 1 3556844 16 32 true) (lf 1 3557847 16 30 false))
          (nd2 (lf 1 3558871 16 36 true) (lf 1 3559588 16 34 false)))
        (nd4
          (nd2 (lf 1 3560632 16 30 true) (lf 1 3561800 16 30 false))
          (nd2 (lf 1 3562762 16 36 true) (lf 1 3563684 16 30 false))
          (nd2 (lf 1 3564790 16 30 true) (lf 1 3565978 16 30 false))
          (nd2 (lf 1 3567145 16 30 true) (lf 1 3568128 16 34 false)))
        (nd4
          (nd2 (lf 1 3568947 16 34 true) (lf 1 3569807 16 34 false))
          (nd2 (lf 1 3570770 16 32 true) (lf 1 3571753 16 32 false))
          (nd2 (lf 1 3572859 16 30 true) (lf 1 3574170 16 28 false))
          (nd2 (lf 2 3575460 16 49 true) (lf 1 3575972 16 36 false)))
        (nd4
          (nd2 (lf 1 3576996 16 30 true) (lf 1 3578122 16 30 false))
          (nd2 (lf 1 3579208 16 32 true) (lf 1 3580068 16 38 false))
          (nd2 (lf 1 3580887 16 32 true) (lf 1 3581972 16 30 false))
          (nd2 (lf 1 3583119 16 30 true) (lf 1 3584348 16 30 false))))
      (nd4
        (nd4
          (nd2 (lf 1 3585516 16 32 true) (lf 1 3586376 16 32 false))
          (nd2 (lf 1 3587277 16 34 true) (lf 1 3588198 16 34 false))
          (nd2 (lf 1 3588915 16 36 true) (lf 1 3590164 16 28 false))
          (nd2 (lf 1 3591373 16 32 true) (lf 1 3592356 16 30 false)))
        (nd4
          (nd2 (lf 1 3593421 16 32 true) (lf 1 3594465 16 30 false))
          (nd2 (lf 1 3595530 16 32 true) (lf 1 3596411 16 34 false))
          (nd2 (lf 1 3597455 16 30 true) (lf 1 3598459 16 36 false))
          (nd2 (lf 1 3599278 16 32 true) (lf 1 3600056 16 34 false)))
        (nd4
          (nd2 (lf 1 3601449 16 28 true) (lf 1 3602842 16 32 false))
          (nd2 (lf 1 3603784 16 32 true) (lf 1 3604664 16 34 false))
          (nd2 (lf 1 3605463 16 34 true) (lf 1 3606446 16 32 false))
          (nd2 (lf 1 3607532 16 30 true) (lf 1 3608494 16 34 false)))
        (nd4
          (nd2 (lf 1 3609457 16 30 true) (lf 1 3610644 16 30 false))
          (nd2 (lf 1 3611750 16 32 true) (lf 1 3612672 16 32 false))
          (nd2 (lf 1 3613819 16 30 true) (lf 1 3615027 16 34 false))
          (nd2 (lf 1 3615764 16 42 true) (lf 1 3616461 16 34 false))))
      (nd4
        (nd4
          (nd2 (lf 1 3617526 16 30 true) (lf 1 3618529 16 32 false))
          (nd2 (lf 1 3619758 16 28 true) (lf 1 3621028 16 32 false))
          (nd2 (lf 1 3622011 16 32 true) (lf 1 3622994 16 34 false))
          (nd2 (lf 1 3623752 16 34 true) (lf 1 3624776 16 30 false)))
        (nd4
          (nd2 (lf 1 3625882 16 32 true) (lf 1 3626844 16 32 false))
          (nd2 (lf 1 3627848 16 32 true) (lf 1 3628626 16 34 false))
          (nd2 (lf 1 3629916 16 28 true) (lf 1 3631268 16 30 false))
          (nd2 (lf 1 3632210 16 36 true) (lf 1 3633009 16 32 false)))
        (nd4
          (nd2 (lf 1 3634053 16 32 true) (lf 1 3634954 16 36 false))
          (nd2 (lf 1 3635732 16 34 true) (lf 1 3636797 16 30 false))
          (nd2 (lf 1 3638108 16 28 true) (lf 1 3639296 16 36 false))
          (nd2 (lf 1 3640177 16 30 true) (lf 1 3641139 16 34 false)))
        (nd4
          (nd2 (lf 1 3642143 16 30 true) (lf 1 3643249 16 32 false))
          (nd2 (lf 1 3644191 16 32 true) (lf 1 3645071 16 34 false))
          (nd2 (lf 1 3645891 16 32 true) (lf 1 3647017 16 30 false))
          (nd2 (lf 1 3648205 16 29 true) (lf 1 3649413 16 29 false))))
      (nd4
        (nd4
          (nd2 (lf 1 3650601 16 35 true) (lf 1 3651400 16 33 false))
          (nd2 (lf 1 3652198 16 35 true) (lf 1 3652997 16 33 false))
          (nd2 (lf 1 3654205 16 29 true) (lf 1 3655332 16 33 false))
          (nd2 (lf 1 3656151 16 33 true) (lf 1 3657359 16 29 false)))
        (nd4
          (nd2 (lf 1 3658527 16 33 true) (lf 1 3659387 16 31 false))
          (nd2 (lf 1 3660513 16 31 true) (lf 1 3661537 16 35 false))
          (nd2 (lf 1 3662418 16 31 true) (lf 1 3663421 16 35 false))
          (nd2 (lf 1 3664097 16 37 true) (lf 1 3665142 16 31 false)))
        (nd4
          (nd2 (lf 1 3666534 16 29 true) (lf 1 3667886 16 33 false))
          (nd2 (lf 1 3668644 16 35 true) (lf 1 3669484 16 33 false))
          (nd2 (lf 1 3670569 16 31 true) (lf 1 3671491 16 35 false))
          (nd2 (lf 1 3672412 16 31 true) (lf 1 3673498 16 31 false)))
        (nd4
          (nd2 (lf 1 3674522 16 31 true) (lf 1 3675464 16 31 false))
          (nd2 (lf 1 3676570 16 29 true) (lf 1 3677798 16 29 false))
          (nd2 (lf 1 3678925 16 33 true) (lf 1 3679805 16 33 false))
          (nd2 (lf 2 3680604 16 50 true) (lf 1 3681505 16 33 false)))))
    (nd2
      (nd4
        (nd4
          (nd2 (lf 1 3682427 16 33 true) (lf 1 3683533 16 29 false))
          (nd2 (lf 1 3684721 16 29 true) (lf 1 3685888 16 31 false))
          (nd2 (lf 1 3686994 16 33 true) (lf 1 3687875 16 35 false))
          (nd2 (lf 1 3688591 16 35 true) (lf 1 3689800 16 29 false)))
        (nd4
          (nd2 (lf 1 3690988 16 35 true) (lf 1 3691684 16 35 false))
          (nd2 (lf 1 3692524 16 33 true) (lf 1 3693609 16 31 false))
          (nd2 (lf 1 3694920 16 29 true) (lf 1 3696108 16 35 false))
          (nd2 (lf 1 3697029 16 31 true) (lf 1 3698115 16 35 false)))
        (nd4
          (nd2 (lf 1 3698811 16 39 true) (lf 1 3699732 16 33 false))
          (nd2 (lf 1 3700695 16 33 true) (lf 1 3701780 16 31 false))
          (nd2 (lf 1 3702989 16 31 true) (lf 1 3704095 16 31 false))
          (nd2 (lf 1 3704975 16 33 true) (lf 1 3706040 16 31 false)))
        (nd4
          (nd2 (lf 1 3707146 16 33 true) (lf 1 3708129 16 33 false))
          (nd2 (lf 1 3708969 16 41 true) (lf 1 3709911 16 31 false))
          (nd2 (lf 1 3710956 16 33 true) (lf 1 3711672 16 35 false))
          (nd2 (lf 1 3713065 16 27 true) (lf 1 3714478 16 31 false))))
      (nd3
        (nd2 (lf 1 3715338 16 35 true) (lf 1 3716116 16 35 false))
        (nd2 (lf 1 3717038 16 33 true) (lf 1 3718001 16 33 false))
        (nd2 (lf 1 3719066 16 31 true) (lf 1 3720131 16 33 false))))

private theorem certTree3d_ok :
    checkCertTree certTree3d = some (3552440, true, 3720131, false, 165) := by
  decide

/-- Block 3 yields 662 distinct critical-line zeros of `hardyZ` strictly inside
`(3040113 / 1024, 3720131 / 1024)`. -/
theorem zetaCert3_zeros :
    3040113 ≤ 3720131 ∧
      (if false then 0 < hardyZ (((3040113 : ℕ) : ℝ) / 1024)
        else hardyZ (((3040113 : ℕ) : ℝ) / 1024) < 0) ∧
      (if false then 0 < hardyZ (((3720131 : ℕ) : ℝ) / 1024)
        else hardyZ (((3720131 : ℕ) : ℝ) / 1024) < 0) ∧
      ∃ Z : Finset ℝ, Z.card = 662 ∧
        ∀ t ∈ Z, ((3040113 : ℕ) : ℝ) / 1024 < t ∧
          t < ((3720131 : ℕ) : ℝ) / 1024 ∧ hardyZ t = 0 := by
  have ha := certTree_zeros certTree3a certTree3a_ok
  have hb := certTree_zeros certTree3b certTree3b_ok
  have hc := certTree_zeros certTree3c certTree3c_ok
  have hd := certTree_zeros certTree3d certTree3d_ok
  have hab := stitch_cert_zeros (by omega) (by decide) ha hb
  have hcd := stitch_cert_zeros (by omega) (by decide) hc hd
  simpa only [Nat.reduceAdd] using stitch_cert_zeros (by omega) (by decide) hab hcd

end ExplicitPrimeAbundancy
