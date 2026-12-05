module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSignEngine

/-!
# Certified Critical-Line Zero Block 4

Pure-`Nat` kernel-verified sign-change certificate block 4 for `hardyZ` on
`[3720970/1024, 4330762/1024]`, yielding 610 distinct critical-line zeros.
-/

@[expose] public section

namespace ExplicitPrimeAbundancy

private def lf (m t a n : ℕ) (b : Bool) : CertTree := .leaf m t a n b

private def nd2 (x y : CertTree) : CertTree := .node x y

private def nd3 (x y z : CertTree) : CertTree := .node (.node x y) z

private def nd4 (w x y z : CertTree) : CertTree := .node (.node w x) (.node y z)

private def certTree4a : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 3720970 16 33 true) (lf 1 3722138 16 29 false))
          (nd2 (lf 1 3723305 16 33 true) (lf 1 3724268 16 31 false))
          (nd2 (lf 1 3725332 16 31 true) (lf 1 3726397 16 33 false))
          (nd2 (lf 1 3727360 16 35 true) (lf 1 3728077 16 35 false)))
        (nd4
          (nd2 (lf 1 3728814 16 35 true) (lf 1 3730104 16 29 false))
          (nd2 (lf 1 3731374 16 31 true) (lf 1 3732439 16 31 false))
          (nd2 (lf 1 3733504 16 33 true) (lf 1 3734385 16 33 false))
          (nd2 (lf 1 3735286 16 33 true) (lf 1 3736248 16 33 false)))
        (nd4
          (nd2 (lf 1 3737313 16 31 true) (lf 1 3738358 16 33 false))
          (nd2 (lf 1 3739177 16 35 true) (lf 1 3740180 16 31 false))
          (nd2 (lf 1 3741348 16 31 true) (lf 1 3742618 16 29 false))
          (nd2 (lf 1 3743846 16 39 true) (lf 1 3744399 16 37 false)))
        (nd4
          (nd2 (lf 1 3745341 16 33 true) (lf 1 3746345 16 33 false))
          (nd2 (lf 1 3747267 16 33 true) (lf 1 3748209 16 33 false))
          (nd2 (lf 1 3749437 16 29 true) (lf 1 3750728 16 31 false))
          (nd2 (lf 1 3751649 16 35 true) (lf 1 3752428 16 33 false))))
      (nd4
        (nd4
          (nd2 (lf 1 3753533 16 31 true) (lf 1 3754680 16 33 false))
          (nd2 (lf 1 3755540 16 37 true) (lf 1 3756442 16 33 false))
          (nd2 (lf 1 3757302 16 37 true) (lf 1 3758305 16 31 false))
          (nd2 (lf 1 3759616 16 29 true) (lf 1 3760865 16 33 false)))
        (nd4
          (nd2 (lf 1 3761766 16 33 true) (lf 1 3762790 16 33 false))
          (nd2 (lf 1 3763671 16 39 true) (lf 1 3764306 16 35 false))
          (nd2 (lf 1 3765473 16 31 true) (lf 1 3766641 16 31 false))
          (nd2 (lf 1 3767624 16 31 true) (lf 1 3768545 16 33 false)))
        (nd4
          (nd2 (lf 1 3769733 16 29 true) (lf 2 3770880 16 50 false))
          (nd2 (lf 1 3771740 16 31 true) (lf 1 3772826 16 33 false))
          (nd2 (lf 1 3773788 16 33 true) (lf 1 3774587 16 43 false))
          (nd2 (lf 1 3775488 16 33 true) (lf 1 3776389 16 33 false)))
        (nd4
          (nd2 (lf 1 3777741 16 29 true) (lf 1 3779113 16 33 false))
          (nd2 (lf 1 3779973 16 35 true) (lf 1 3780813 16 33 false))
          (nd2 (lf 1 3781673 16 35 true) (lf 1 3782758 16 31 false))
          (nd2 (lf 1 3783864 16 33 true) (lf 1 3784602 16 37 false))))
      (nd4
        (nd4
          (nd2 (lf 1 3785667 16 31 true) (lf 1 3786813 16 31 false))
          (nd2 (lf 1 3787776 16 31 true) (lf 1 3788923 16 31 false))
          (nd2 (lf 1 3790152 16 31 true) (lf 1 3791094 16 39 false))
          (nd2 (lf 1 3791811 16 35 true) (lf 1 3792691 16 33 false)))
        (nd4
          (nd2 (lf 1 3793633 16 33 true) (lf 1 3794698 16 31 false))
          (nd2 (lf 1 3795907 16 31 true) (lf 1 3797074 16 31 false))
          (nd2 (lf 1 3798098 16 33 true) (lf 1 3799020 16 33 false))
          (nd2 (lf 1 3799962 16 33 true) (lf 1 3800883 16 33 false)))
        (nd4
          (nd2 (lf 1 3801969 16 31 true) (lf 1 3803075 16 35 false))
          (nd2 (lf 1 3803730 16 41 true) (lf 1 3804611 16 31 false))
          (nd2 (lf 1 3805983 16 29 true) (lf 1 3807314 16 33 false))
          (nd2 (lf 1 3808215 16 33 true) (lf 1 3809096 16 35 false)))
        (nd4
          (nd2 (lf 1 3810038 16 33 true) (lf 1 3810980 16 35 false))
          (nd2 (lf 1 3811717 16 35 true) (lf 1 3812925 16 29 false))
          (nd2 (lf 1 3814031 16 35 true) (lf 1 3815096 16 31 false))
          (nd2 (lf 1 3816243 16 35 true) (lf 1 3817021 16 33 false))))
      (nd4
        (nd4
          (nd2 (lf 1 3818168 16 31 true) (lf 1 3819315 16 35 false))
          (nd2 (lf 1 3820155 16 35 true) (lf 1 3820933 16 37 false))
          (nd2 (lf 1 3821896 16 33 true) (lf 1 3822899 16 33 false))
          (nd2 (lf 1 3824026 16 29 true) (lf 1 3825295 16 29 false)))
        (nd4
          (nd2 (lf 1 3826524 16 33 true) (lf 1 3827323 16 39 false))
          (nd2 (lf 1 3827999 16 35 true) (lf 1 3829023 16 31 false))
          (nd2 (lf 1 3830108 16 33 true) (lf 1 3831153 16 33 false))
          (nd2 (lf 1 3832033 16 35 true) (lf 1 3833078 16 31 false)))
        (nd4
          (nd2 (lf 1 3834204 16 31 true) (lf 1 3835331 16 31 false))
          (nd2 (lf 1 3836396 16 33 true) (lf 1 3837338 16 33 false))
          (nd2 (lf 1 3838321 16 35 true) (lf 1 3839181 16 35 false))
          (nd2 (lf 1 3840000 16 35 true) (lf 1 3840840 16 33 false)))
        (nd4
          (nd2 (lf 1 3842232 16 29 true) (lf 1 3843584 16 33 false))
          (nd2 (lf 1 3844342 16 35 true) (lf 1 3845345 16 31 false))
          (nd2 (lf 1 3846369 16 35 true) (lf 1 3847209 16 33 false))
          (nd2 (lf 1 3848274 16 31 true) (lf 1 3849236 16 35 false)))))
    (nd3
      (nd4
        (nd2 (lf 1 3850220 16 33 true) (lf 1 3851100 16 35 false))
        (nd2 (lf 1 3852165 16 31 true) (lf 1 3853455 16 29 false))
        (nd2 (lf 1 3854643 16 35 true) (lf 1 3855524 16 33 false))
        (nd2 (lf 1 3856445 16 37 true) (lf 1 3857080 16 39 false)))
      (nd4
        (nd2 (lf 1 3858145 16 31 true) (lf 1 3859251 16 33 false))
        (nd2 (lf 1 3860193 16 33 true) (lf 1 3861402 16 29 false))
        (nd2 (lf 1 3862610 16 33 true) (lf 1 3863511 16 33 false))
        (nd2 (lf 1 3864289 16 37 true) (lf 1 3865436 16 31 false)))
      (nd4
        (nd2 (lf 1 3866604 16 37 true) (lf 1 3867361 16 35 false))
        (nd2 (lf 1 3868180 16 35 true) (lf 1 3869102 16 33 false))
        (nd2 (lf 1 3870290 16 29 true) (lf 1 3871601 16 31 false))
        (nd2 (lf 1 3872748 16 33 true) (lf 1 3873546 16 35 false))))

private theorem certTree4a_ok :
    checkCertTree certTree4a = some (3720970, true, 3873546, false, 151) := by
  decide

private def certTree4b : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 3874488 16 33 true) (lf 1 3875389 16 35 false))
          (nd2 (lf 1 3876229 16 33 true) (lf 1 3877294 16 31 false))
          (nd2 (lf 1 3878461 16 31 true) (lf 1 3879465 16 35 false))
          (nd2 (lf 1 3880407 16 31 true) (lf 1 3881513 16 31 false)))
        (nd4
          (nd2 (lf 1 3882660 16 31 true) (lf 1 3883725 16 41 false))
          (nd2 (lf 1 3884442 16 35 true) (lf 1 3885466 16 33 false))
          (nd2 (lf 1 3886469 16 35 true) (lf 1 3887084 16 39 false))
          (nd2 (lf 1 3888312 16 29 true) (lf 1 3889644 16 29 false)))
        (nd4
          (nd2 (lf 1 3890852 16 33 true) (lf 1 3891692 16 35 false))
          (nd2 (lf 1 3892490 16 35 true) (lf 1 3893412 16 33 false))
          (nd2 (lf 1 3894518 16 31 true) (lf 1 3895583 16 33 false))
          (nd2 (lf 1 3896443 16 35 true) (lf 1 3897262 16 33 false)))
        (nd4
          (nd2 (lf 1 3898532 16 29 true) (lf 1 3899679 16 37 false))
          (nd2 (lf 1 3900641 16 31 true) (lf 1 3901829 16 33 false))
          (nd2 (lf 2 3902771 16 51 true) (lf 1 3903508 16 35 false))
          (nd2 (lf 1 3904287 16 39 true) (lf 1 3905311 16 31 false))))
      (nd4
        (nd4
          (nd2 (lf 1 3906499 16 31 true) (lf 1 3907645 16 31 false))
          (nd2 (lf 1 3908751 16 31 true) (lf 1 3909755 16 35 false))
          (nd2 (lf 1 3910636 16 33 true) (lf 1 3911619 16 33 false))
          (nd2 (lf 1 3912622 16 33 true) (lf 1 3913626 16 33 false)))
        (nd4
          (nd2 (lf 1 3914527 16 35 true) (lf 1 3915489 16 33 false))
          (nd2 (lf 2 3916243 16 51 true) (lf 1 3917640 16 29 false))
          (nd2 (lf 1 3919073 16 35 true) (lf 1 3919811 16 35 false))
          (nd2 (lf 1 3920650 16 35 true) (lf 1 3921572 16 33 false)))
        (nd4
          (nd2 (lf 1 3922534 16 33 true) (lf 1 3923476 16 33 false))
          (nd2 (lf 1 3924460 16 33 true) (lf 1 3925647 16 31 false))
          (nd2 (lf 1 3926794 16 33 true) (lf 1 3927675 16 33 false))
          (nd2 (lf 1 3928719 16 31 true) (lf 1 3929764 16 33 false)))
        (nd4
          (nd2 (lf 1 3930808 16 33 true) (lf 1 3931832 16 37 false))
          (nd2 (lf 1 3932426 16 37 true) (lf 1 3933389 16 33 false))
          (nd2 (lf 1 3934454 16 31 true) (lf 1 3935724 16 29 false))
          (nd2 (lf 1 3936911 16 35 true) (lf 1 3937874 16 31 false))))
      (nd4
        (nd4
          (nd2 (lf 2 3938939 16 51 true) (lf 1 3939615 16 35 false))
          (nd2 (lf 1 3940454 16 35 true) (lf 1 3941642 16 31 false))
          (nd2 (lf 1 3942789 16 37 true) (lf 1 3943485 16 35 false))
          (nd2 (lf 1 3944571 16 31 true) (lf 1 3945738 16 32 false)))
        (nd4
          (nd2 (lf 1 3946865 16 32 true) (lf 1 3947909 16 32 false))
          (nd2 (lf 1 3948872 16 34 true) (lf 1 3949732 16 34 false))
          (nd2 (lf 1 3950633 16 34 true) (lf 1 3951514 16 34 false))
          (nd2 (lf 1 3952374 16 34 true) (lf 1 3953684 16 30 false)))
        (nd4
          (nd2 (lf 1 3955016 16 32 true) (lf 1 3955999 16 36 false))
          (nd2 (lf 1 3956654 16 38 true) (lf 1 3957699 16 32 false))
          (nd2 (lf 1 3958845 16 32 true) (lf 2 3959681 16 52 false))
          (nd2 (lf 1 3960627 16 32 true) (lf 1 3961631 16 34 false)))
        (nd4
          (nd2 (lf 1 3962552 16 32 true) (lf 1 3963638 16 32 false))
          (nd2 (lf 1 3964867 16 30 true) (lf 1 3966075 16 32 false))
          (nd2 (lf 1 3966976 16 40 true) (lf 1 3967693 16 36 false))
          (nd2 (lf 1 3968655 16 34 true) (lf 1 3969475 16 36 false))))
      (nd4
        (nd4
          (nd2 (lf 1 3970601 16 30 true) (lf 1 3971748 16 32 false))
          (nd2 (lf 1 3972731 16 32 true) (lf 1 3973878 16 32 false))
          (nd2 (lf 1 3974963 16 36 true) (lf 1 3975721 16 34 false))
          (nd2 (lf 1 3976765 16 32 true) (lf 1 3977871 16 34 false)))
        (nd4
          (nd2 (lf 1 3978834 16 34 true) (lf 2 3979612 16 52 false))
          (nd2 (lf 1 3980308 16 34 true) (lf 1 3981660 16 30 false))
          (nd2 (lf 1 3982991 16 32 true) (lf 1 3984036 16 34 false))
          (nd2 (lf 1 3984896 16 34 true) (lf 1 3985838 16 34 false)))
        (nd4
          (nd2 (lf 1 3986657 16 38 true) (lf 1 3987640 16 32 false))
          (nd2 (lf 1 3988664 16 34 true) (lf 1 3989647 16 32 false))
          (nd2 (lf 1 3990774 16 32 true) (lf 1 3991818 16 34 false))
          (nd2 (lf 1 3992740 16 32 true) (lf 1 3993887 16 32 false)))
        (nd4
          (nd2 (lf 1 3995054 16 34 true) (lf 1 3995894 16 42 false))
          (nd2 (lf 1 3996611 16 34 true) (lf 1 3997594 16 34 false))
          (nd2 (lf 1 3998597 16 34 true) (lf 1 3999519 16 34 false))
          (nd2 (lf 1 4000829 16 30 true) (lf 1 4002181 16 38 false)))))
    (nd4
      (nd4
        (nd2 (lf 1 4002877 16 34 true) (lf 1 4003840 16 34 false))
        (nd2 (lf 1 4004639 16 42 true) (lf 1 4005724 16 32 false))
        (nd2 (lf 1 4006851 16 36 true) (lf 1 4007690 16 34 false))
        (nd2 (lf 1 4008571 16 34 true) (lf 1 4009615 16 32 false)))
      (nd4
        (nd2 (lf 1 4010865 16 30 true) (lf 1 4012032 16 34 false))
        (nd2 (lf 1 4012892 16 34 true) (lf 1 4013896 16 32 false))
        (nd2 (lf 1 4014920 16 38 true) (lf 1 4015534 16 38 false))
        (nd2 (lf 1 4016394 16 34 true) (lf 1 4017644 16 30 false)))
      (nd4
        (nd2 (lf 1 4018872 16 32 true) (lf 1 4019896 16 32 false))
        (nd2 (lf 1 4020859 16 34 true) (lf 1 4021862 16 34 false))
        (nd2 (lf 1 4022804 16 34 true) (lf 1 4023788 16 32 false))
        (nd2 (lf 1 4024812 16 34 true) (lf 1 4025672 16 34 false)))
      (lf 1 4026593 16 34 true))

private theorem certTree4b_ok :
    checkCertTree certTree4b = some (3874488, true, 4026593, true, 152) := by
  decide

private def certTree4c : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 4027515 16 32 false) (lf 1 4028703 16 30 true))
          (nd2 (lf 1 4029993 16 30 false) (lf 1 4031160 16 36 true))
          (nd2 (lf 1 4031898 16 36 false) (lf 1 4032573 16 44 true))
          (nd2 (lf 1 4033638 16 32 false) (lf 1 4034662 16 34 true)))
        (nd4
          (nd2 (lf 1 4035645 16 32 false) (lf 1 4036608 16 34 true))
          (nd2 (lf 1 4037796 16 30 false) (lf 1 4038963 16 36 true))
          (nd2 (lf 1 4039700 16 34 false) (lf 1 4040806 16 32 true))
          (nd2 (lf 1 4041974 16 34 false) (lf 1 4042813 16 36 true)))
        (nd4
          (nd2 (lf 1 4043653 16 36 false) (lf 1 4044534 16 34 true))
          (nd2 (lf 1 4045353 16 34 false) (lf 1 4046725 16 30 true))
          (nd2 (lf 1 4048015 16 36 false) (lf 1 4048916 16 32 true))
          (nd2 (lf 1 4049900 16 38 false) (lf 1 4050760 16 34 true)))
        (nd4
          (nd2 (lf 1 4051681 16 36 false) (lf 1 4052521 16 34 true))
          (nd2 (lf 1 4053688 16 32 false) (lf 1 4054794 16 36 true))
          (nd2 (lf 1 4055511 16 34 false) (lf 1 4056617 16 32 true))
          (nd2 (lf 1 4057866 16 32 false) (lf 1 4058972 16 34 true))))
      (nd4
        (nd4
          (nd2 (lf 1 4059873 16 34 false) (lf 1 4060795 16 34 true))
          (nd2 (lf 1 4061655 16 36 false) (lf 1 4062536 16 34 true))
          (nd2 (lf 1 4063416 16 34 false) (lf 1 4064543 16 30 true))
          (nd2 (lf 1 4065833 16 30 false) (lf 1 4066980 16 34 true)))
        (nd4
          (nd2 (lf 1 4067860 16 34 false) (lf 1 4068598 16 38 true))
          (nd2 (lf 1 4069642 16 32 false) (lf 1 4070810 16 32 true))
          (nd2 (lf 1 4071793 16 36 false) (lf 1 4072387 16 40 true))
          (nd2 (lf 1 4073492 16 32 false) (lf 1 4074598 16 32 true)))
        (nd4
          (nd2 (lf 1 4075704 16 30 false) (lf 1 4076913 16 32 true))
          (nd2 (lf 1 4077957 16 36 false) (lf 1 4078817 16 36 true))
          (nd2 (lf 1 4079616 16 40 false) (lf 1 4080374 16 34 true))
          (nd2 (lf 1 4081521 16 32 false) (lf 1 4082565 16 34 true)))
        (nd4
          (nd2 (lf 1 4083671 16 32 false) (lf 1 4084756 16 34 true))
          (nd2 (lf 1 4085699 16 32 false) (lf 1 4086764 16 32 true))
          (nd2 (lf 1 4087747 16 34 false) (lf 1 4088648 16 34 true))
          (nd2 (lf 1 4089672 16 34 false) (lf 1 4090634 16 36 true))))
      (nd4
        (nd4
          (nd2 (lf 1 4091392 16 36 false) (lf 1 4092252 16 34 true))
          (nd2 (lf 1 4093645 16 30 false) (lf 1 4095078 16 36 true))
          (nd2 (lf 1 4095754 16 38 false) (lf 1 4096635 16 34 true))
          (nd2 (lf 1 4097638 16 34 false) (lf 1 4098478 16 36 true)))
        (nd4
          (nd2 (lf 1 4099482 16 32 false) (lf 1 4100526 16 34 true))
          (nd2 (lf 1 4101509 16 32 false) (lf 1 4102574 16 32 true))
          (nd2 (lf 1 4103660 16 32 false) (lf 1 4104622 16 36 true))
          (nd2 (lf 1 4105708 16 32 false) (lf 1 4106895 16 36 true)))
        (nd4
          (nd2 (lf 1 4107592 16 38 false) (lf 1 4108431 16 36 true))
          (nd2 (lf 1 4109251 16 36 false) (lf 1 4110377 16 32 true))
          (nd2 (lf 1 4111524 16 32 false) (lf 1 4112671 16 32 true))
          (nd2 (lf 1 4113838 16 34 false) (lf 1 4114780 16 36 true)))
        (nd4
          (nd2 (lf 1 4115415 16 42 false) (lf 1 4116439 16 32 true))
          (nd2 (lf 1 4117565 16 34 false) (lf 1 4118528 16 36 true))
          (nd2 (lf 1 4119450 16 34 false) (lf 1 4120248 16 36 true))
          (nd2 (lf 1 4121436 16 30 false) (lf 1 4122685 16 32 true))))
      (nd4
        (nd4
          (nd2 (lf 1 4123771 16 32 false) (lf 1 4124713 16 40 true))
          (nd2 (lf 1 4125471 16 36 false) (lf 1 4126474 16 34 true))
          (nd2 (lf 1 4127375 16 38 false) (lf 1 4128113 16 36 true))
          (nd2 (lf 1 4129382 16 30 false) (lf 1 4130673 16 32 true)))
        (nd4
          (nd2 (lf 1 4131635 16 36 false) (lf 1 4132475 16 34 true))
          (nd2 (lf 1 4133499 16 34 false) (lf 1 4134564 16 34 true))
          (nd2 (lf 1 4135526 16 36 false) (lf 1 4136366 16 34 true))
          (nd2 (lf 1 4137349 16 34 false) (lf 1 4138209 16 36 true)))
        (nd4
          (nd2 (lf 1 4139213 16 32 false) (lf 1 4140503 16 30 true))
          (nd2 (lf 1 4141732 16 34 false) (lf 1 4142653 16 34 true))
          (nd2 (lf 1 4143575 16 38 false) (lf 1 4144271 16 36 true))
          (nd2 (lf 1 4145152 16 34 false) (lf 1 4146340 16 32 true)))
        (nd4
          (nd2 (lf 1 4147405 16 38 false) (lf 1 4148204 16 34 true))
          (nd2 (lf 1 4149412 16 32 false) (lf 1 4150538 16 36 true))
          (nd2 (lf 1 4151439 16 34 false) (lf 1 4152402 16 34 true))
          (nd2 (lf 1 4153487 16 32 false) (lf 1 4154573 16 40 true)))))
    (nd4
      (nd4
        (nd2 (lf 1 4155126 16 38 false) (lf 1 4156047 16 34 true))
        (nd2 (lf 1 4157051 16 32 false) (lf 1 4158341 16 30 true))
        (nd2 (lf 1 4159652 16 34 false) (lf 1 4160512 16 42 true))
        (nd2 (lf 1 4161331 16 34 false) (lf 1 4162314 16 36 true)))
      (nd4
        (nd2 (lf 1 4163236 16 34 false) (lf 1 4164198 16 34 true))
        (nd2 (lf 1 4165202 16 34 false) (lf 1 4166185 16 34 true))
        (nd2 (lf 1 4167250 16 32 false) (lf 1 4168131 16 38 true))
        (nd2 (lf 1 4169339 16 30 false) (lf 1 4170650 16 38 true)))
      (nd4
        (nd2 (lf 1 4171387 16 36 false) (lf 1 4172247 16 36 true))
        (nd2 (lf 1 4173107 16 36 false) (lf 1 4174070 16 34 true))
        (nd2 (lf 1 4174950 16 34 false) (lf 1 4176118 16 30 true))
        (nd2 (lf 1 4177367 16 32 false) (lf 1 4178452 16 34 true)))
      (lf 1 4179333 16 36 false))

private theorem certTree4c_ok :
    checkCertTree certTree4c = some (4027515, false, 4179333, false, 152) := by
  decide

private def certTree4d : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 4180152 16 34 true) (lf 1 4181135 16 34 false))
          (nd2 (lf 1 4182241 16 32 true) (lf 1 4183265 16 38 false))
          (nd2 (lf 1 4184023 16 36 true) (lf 1 4184781 16 36 false))
          (nd2 (lf 1 4186071 16 30 true) (lf 1 4187341 16 32 false)))
        (nd4
          (nd2 (lf 1 4188303 16 34 true) (lf 1 4189348 16 34 false))
          (nd2 (lf 1 4190310 16 40 true) (lf 1 4191027 16 36 false))
          (nd2 (lf 1 4191846 16 36 true) (lf 1 4192891 16 32 false))
          (nd2 (lf 1 4194079 16 32 true) (lf 1 4195103 16 36 false)))
        (nd4
          (nd2 (lf 1 4196127 16 32 true) (lf 1 4197212 16 34 false))
          (nd2 (lf 1 4198093 16 34 true) (lf 1 4199178 16 32 false))
          (nd2 (lf 1 4200243 16 38 true) (lf 1 4200940 16 36 false))
          (nd2 (lf 1 4201964 16 34 true) (lf 1 4202885 16 38 false)))
        (nd4
          (nd2 (lf 1 4203684 16 34 true) (lf 1 4205015 16 30 false))
          (nd2 (lf 1 4206367 16 32 true) (lf 2 4207350 16 53 false))
          (nd2 (lf 1 4207964 16 36 true) (lf 1 4208865 16 34 false))
          (nd2 (lf 1 4209930 16 34 true) (lf 1 4210954 16 34 false))))
      (nd4
        (nd4
          (nd2 (lf 1 4211814 16 34 true) (lf 1 4212859 16 32 false))
          (nd2 (lf 1 4213924 16 34 true) (lf 1 4214989 16 32 false))
          (nd2 (lf 1 4216013 16 34 true) (lf 1 4217078 16 32 false))
          (nd2 (lf 1 4218122 16 36 true) (lf 1 4218982 16 36 false)))
        (nd4
          (nd2 (lf 1 4219863 16 38 true) (lf 1 4220518 16 40 false))
          (nd2 (lf 1 4221624 16 32 true) (lf 1 4222894 16 32 false))
          (nd2 (lf 1 4224061 16 34 true) (lf 1 4225004 16 34 false))
          (nd2 (lf 1 4225987 16 34 true) (lf 1 4226990 16 36 false)))
        (nd4
          (nd2 (lf 1 4227645 16 38 true) (lf 1 4228772 16 32 false))
          (nd2 (lf 1 4229919 16 36 true) (lf 1 4230697 16 36 false))
          (nd2 (lf 1 4231557 16 34 true) (lf 1 4232663 16 32 false))
          (nd2 (lf 1 4233912 16 32 true) (lf 1 4235100 16 34 false)))
        (nd4
          (nd2 (lf 1 4235960 16 38 true) (lf 1 4236780 16 36 false))
          (nd2 (lf 1 4237722 16 36 true) (lf 1 4238520 16 36 false))
          (nd2 (lf 1 4239585 16 32 true) (lf 1 4240527 16 36 false))
          (nd2 (lf 1 4241756 16 30 true) (lf 1 4243026 16 36 false))))
      (nd4
        (nd4
          (nd2 (lf 1 4243722 16 36 true) (lf 1 4244623 16 34 false))
          (nd2 (lf 1 4245770 16 32 true) (lf 1 4246856 16 38 false))
          (nd2 (lf 1 4247654 16 36 true) (lf 1 4248453 16 40 false))
          (nd2 (lf 1 4249436 16 32 true) (lf 1 4250440 16 34 false)))
        (nd4
          (nd2 (lf 1 4251628 16 30 true) (lf 1 4252897 16 34 false))
          (nd2 (lf 1 4253901 16 36 true) (lf 1 4254700 16 37 false))
          (nd2 (lf 1 4255560 16 35 true) (lf 1 4256379 16 37 false))
          (nd2 (lf 1 4257382 16 33 true) (lf 1 4258550 16 33 false)))
        (nd4
          (nd2 (lf 1 4259533 16 37 true) (lf 1 4260434 16 33 false))
          (nd2 (lf 1 4261601 16 33 true) (lf 1 4262707 16 35 false))
          (nd2 (lf 1 4263629 16 35 true) (lf 1 4264571 16 35 false))
          (nd2 (lf 1 4265554 16 35 true) (lf 1 4266496 16 35 false)))
        (nd4
          (nd2 (lf 1 4267274 16 39 true) (lf 1 4268032 16 35 false))
          (nd2 (lf 1 4269425 16 29 true) (lf 1 4270756 16 37 false))
          (nd2 (lf 1 4271596 16 33 true) (lf 1 4272599 16 37 false))
          (nd2 (lf 1 4273316 16 39 true) (lf 1 4274360 16 33 false))))
      (nd4
        (nd4
          (nd2 (lf 1 4275384 16 37 true) (lf 1 4276306 16 35 false))
          (nd2 (lf 1 4277248 16 35 true) (lf 1 4278252 16 33 false))
          (nd2 (lf 1 4279337 16 33 true) (lf 1 4280361 16 33 false))
          (nd2 (lf 1 4281508 16 33 true) (lf 1 4282675 16 35 false)))
        (nd4
          (nd2 (lf 1 4283494 16 41 true) (lf 1 4284047 16 41 false))
          (nd2 (lf 1 4285112 16 33 true) (lf 1 4286095 16 35 false))
          (nd2 (lf 1 4287119 16 33 true) (lf 1 4288307 16 33 false))
          (nd2 (lf 1 4289475 16 33 true) (lf 1 4290458 16 37 false)))
        (nd4
          (nd2 (lf 1 4291215 16 37 true) (lf 1 4292178 16 33 false))
          (nd2 (lf 1 4293243 16 33 true) (lf 1 4294246 16 35 false))
          (nd2 (lf 1 4295148 16 37 true) (lf 1 4295926 16 37 false))
          (nd2 (lf 1 4296868 16 33 true) (lf 1 4298199 16 31 false)))
        (nd4
          (nd2 (lf 1 4299551 16 35 true) (lf 1 4300268 16 43 false))
          (nd2 (lf 1 4301169 16 35 true) (lf 1 4302213 16 37 false))
          (nd2 (lf 1 4302991 16 39 true) (lf 1 4303790 16 35 false))
          (nd2 (lf 1 4304957 16 33 true) (lf 1 4306084 16 33 false)))))
    (nd4
      (nd4
        (nd2 (lf 1 4307149 16 33 true) (lf 1 4308091 16 37 false))
        (nd2 (lf 1 4309074 16 33 true) (lf 1 4310180 16 35 false))
        (nd2 (lf 1 4311122 16 35 true) (lf 1 4312064 16 35 false))
        (nd2 (lf 1 4312924 16 37 true) (lf 1 4313723 16 35 false)))
      (nd4
        (nd2 (lf 1 4314747 16 33 true) (lf 1 4315832 16 33 false))
        (nd2 (lf 1 4317082 16 31 true) (lf 1 4318331 16 37 false))
        (nd2 (lf 1 4319089 16 37 true) (lf 1 4319908 16 37 false))
        (nd2 (lf 1 4320666 16 37 true) (lf 1 4321812 16 33 false)))
      (nd4
        (nd2 (lf 1 4322980 16 35 true) (lf 1 4323656 16 39 false))
        (nd2 (lf 1 4324680 16 33 true) (lf 1 4325908 16 33 false))
        (nd2 (lf 1 4326912 16 37 true) (lf 1 4327916 16 33 false))
        (nd2 (lf 1 4329021 16 35 true) (lf 1 4329923 16 35 false)))
      (lf 1 4330762 16 39 true))

private theorem certTree4d_ok :
    checkCertTree certTree4d = some (4180152, true, 4330762, true, 152) := by
  decide

/-- Block 4 yields 610 distinct critical-line zeros of `hardyZ` strictly inside
`(3720970 / 1024, 4330762 / 1024)`. -/
theorem zetaCert4_zeros :
    3720970 ≤ 4330762 ∧
      (if true then 0 < hardyZ (((3720970 : ℕ) : ℝ) / 1024)
        else hardyZ (((3720970 : ℕ) : ℝ) / 1024) < 0) ∧
      (if true then 0 < hardyZ (((4330762 : ℕ) : ℝ) / 1024)
        else hardyZ (((4330762 : ℕ) : ℝ) / 1024) < 0) ∧
      ∃ Z : Finset ℝ, Z.card = 610 ∧
        ∀ t ∈ Z, ((3720970 : ℕ) : ℝ) / 1024 < t ∧
          t < ((4330762 : ℕ) : ℝ) / 1024 ∧ hardyZ t = 0 := by
  have ha := certTree_zeros certTree4a certTree4a_ok
  have hb := certTree_zeros certTree4b certTree4b_ok
  have hc := certTree_zeros certTree4c certTree4c_ok
  have hd := certTree_zeros certTree4d certTree4d_ok
  have hab := stitch_cert_zeros (by omega) (by decide) ha hb
  have hcd := stitch_cert_zeros (by omega) (by decide) hc hd
  simpa only [Nat.reduceAdd] using stitch_cert_zeros (by omega) (by decide) hab hcd

end ExplicitPrimeAbundancy
