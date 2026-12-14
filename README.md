# The Algebra of Code, Volume 1

F# companion code for *The Algebra of Code, Volume 1: From Functional Programming to Category Theory*.

Open a chapter in [walkthroughs](walkthroughs/) and send one definition or example at a time to F# Interactive. Later examples sometimes redefine an earlier name.

The scripts in the repository root contain the shared definitions. To load the categorical interpreter, start F# Interactive in this directory:

```console
dotnet fsi
```

```fsharp
#load "Interpreter.fsx";;
open CCC;;
```
